;;;; Making instance.cpk from the Cranelift functions in clif/.
;;;;
;;;; clif/BENCHMARK/MODULE/NAME.clif is one function of the Sightglass benchmark
;;;; BENCHMARK, in Cranelift's text format, as Cranelift has it just before its
;;;; egraph pass when wasmtime 209d6c4d2963eed81edc839878cddb0a9dc15880 compiles
;;;; the benchmark's module MODULE (-O opt-level=2). They are the 100 largest
;;;; distinct functions, by CLIF instructions, of spidermonkey and sqlite3.
;;;;
;;;; READ-CLIF turns a .clif file into a term, and EMBED-CFG puts in the
;;;; control-flow facts the rules use. Both need problem.lisp loaded. With the
;;;; system loaded, instance.cpk was written by (write-problems "instance.cpk").

(in-package #:ggs-benchmark/cranelift)

;;;; Reading functions in Cranelift's text format (.clif).
;;;;
;;;; READ-CLIF turns one function, as Cranelift prints it (Function::display),
;;;; into a term in the encoding the rules expect (see the package
;;;; documentation), plus the control-flow facts EMBED-CFG builds into it:
;;;;
;;;;   (:name NAME :block-calls ((BC . BLOCK) ...) :trap-blocks ((BLOCK . CODE) ...)
;;;;    :jump-tables ((JT DEFAULT-BC ENTRY-BC ...) ...) :term TERM)
;;;;
;;;; TERM is (func BLOCK ...), each BLOCK (block NAME (params P ...) ENTRY ...):
;;;;
;;;; - Pure instructions (Cranelift's is_pure_for_egraph) are not entries; each
;;;;   is a term where its result is used, operands in the order of the
;;;;   opcode's ISLE extractor (clif_opt.isle), which is the order CLIF prints
;;;;   them in. The result type is the first argument only for the opcodes in
;;;;   +TYPED-TERM-OPS+ (where Cranelift's InstBuilder takes a type), and
;;;;   MemFlags are one leaf joining the flags with dots (NONE if there are
;;;;   none).
;;;; - Every other instruction is an entry, in order. A result is the
;;;;   instruction itself for the opcodes in +SHARED-RESULT-OPS+, which the rules
;;;;   simplify as values; otherwise it is an opaque (param TYPE vN) leaf and the
;;;;   entry is (results INST (param TYPE vN) ...).
;;;; - Each block call of a branch is a fresh leaf bcN (in order of appearance)
;;;;   and each jump table a fresh leaf jtN; after the block's instructions comes
;;;;   (args BC A ...) for each of its block calls that passes arguments.
;;;; - A call is (call ARG ... FN), an indirect call (call_indirect CALLEE ARG
;;;;   ... SIG): the fields in the order of Cranelift's InstructionData.
;;;; - Block parameters are (param TYPE vN). A value is one Lisp object however
;;;;   often it is used.

(defparameter +shared-result-ops+ '(udiv sdiv urem srem uadd_overflow_trap)
  "Side-effecting opcodes whose single result is the instruction's own term.")

(defparameter +memflags-ops+
  '(load uload8 sload8 uload16 sload16 uload32 sload32 store istore8 istore16 istore32
    bitcast atomic_load atomic_store atomic_rmw atomic_cas)
  "Opcodes whose operands start with MemFlags.")

(defparameter +offset-ops+
  '(load uload8 sload8 uload16 sload16 uload32 sload32 store istore8 istore16 istore32)
  "Opcodes whose address operand carries an Offset32: vN+OFFSET.")

;;; Lexing

(defun clif-intern (string)
  (intern (string-upcase string) '#:ggs-benchmark/cranelift))

(defun strip-clif-line (line)
  "LINE without its source location (@xxxx) and comment."
  (let* ((line (string-trim '(#\Space #\Tab #\Return) line))
         (line (if (and (plusp (length line)) (char= (char line 0) #\@))
                   (string-left-trim '(#\Space #\Tab)
                                     (subseq line (or (position #\Space line) (length line))))
                   line))
         (comment (position #\; line)))
    (string-trim '(#\Space #\Tab) (if comment (subseq line 0 comment) line))))

(defun clif-tokens (string)
  "Words of STRING and its punctuation , ( ) [ ] as one-character strings."
  (let ((tokens '()) (i 0) (n (length string)))
    (flet ((punct-p (c) (find c ",()[]"))
           (space-p (c) (member c '(#\Space #\Tab))))
      (loop while (< i n)
            do (let ((c (char string i)))
                 (cond ((space-p c) (incf i))
                       ((punct-p c) (push (string c) tokens) (incf i))
                       (t (let ((j (or (position-if (lambda (c) (or (space-p c) (punct-p c)))
                                                    string :start i)
                                       n)))
                            (push (subseq string i j) tokens)
                            (setf i j)))))))
    (nreverse tokens)))

(defun clif-items (tokens)
  "Parse TOKENS into operand items: a word, (:apply WORD ITEM ...) for
WORD(ITEM, ...), or (:list ITEM ...) for [ITEM, ...]. Commas are dropped."
  (labels ((items (closer)
             (loop until (or (null tokens) (equal (first tokens) closer))
                   for tok = (pop tokens)
                   unless (equal tok ",")
                     collect (cond ((equal tok "[")
                                    (prog1 (cons :list (items "]")) (pop tokens)))
                                   ((equal (first tokens) "(")
                                    (pop tokens)
                                    (prog1 (list* :apply tok (items ")")) (pop tokens)))
                                   (t tok)))))
    (items nil)))

(defun value-name-p (string)
  (and (stringp string) (> (length string) 1) (char= (char string 0) #\v)
       (every #'digit-char-p (subseq string 1))))

(defun parse-clif-integer (string)
  "An integer as CLIF prints it: decimal or 0x hex, with _ separators."
  (let* ((s (remove #\_ string))
         (neg (and (plusp (length s)) (char= (char s 0) #\-)))
         (s (string-left-trim "+-" s))
         (n (if (and (> (length s) 2) (string-equal (subseq s 0 2) "0x"))
                (parse-integer s :start 2 :radix 16)
                (parse-integer s))))
    (if neg (- n) n)))

(defun parse-clif-float (string exponent-bits mantissa-bits)
  "The bits of an IEEE float as CLIF prints it (cranelift/codegen/src/ir/
immediates.rs, format_float): 0.0, +Inf, +NaN, +NaN:0xPAYLOAD, +sNaN:0xPAYLOAD,
0x1.HEXp-E (normal), 0x0.HEXp-E (subnormal), each optionally signed."
  (let* ((sign (if (char= (char string 0) #\-) 1 0))
         (s (string-left-trim "+-" string))
         (max-exp (1- (ash 1 exponent-bits)))
         (bias (1- (ash 1 (1- exponent-bits))))
         (t-bits mantissa-bits))
    (flet ((bits (exp mantissa)
             (logior (ash sign (+ exponent-bits mantissa-bits))
                     (ash exp mantissa-bits)
                     mantissa)))
      (cond ((string= s "0.0") (bits 0 0))
            ((string= s "Inf") (bits max-exp 0))
            ((string= s "NaN") (bits max-exp (ash 1 (1- t-bits))))
            ((uiop:string-prefix-p "NaN:" s)
             (bits max-exp (logior (ash 1 (1- t-bits)) (parse-clif-integer (subseq s 4)))))
            ((uiop:string-prefix-p "sNaN:" s)
             (bits max-exp (parse-clif-integer (subseq s 5))))
            (t
             (let* ((dot (position #\. s))
                    (p (position #\p s))
                    (lead (parse-integer s :start 2 :end dot))
                    (digits (subseq s (1+ dot) p))
                    (frac (parse-integer digits :radix 16))
                    ;; The fraction is printed in whole hex digits, padded on the right.
                    (mantissa (ash frac (- mantissa-bits (* 4 (length digits)))))
                    (exp (parse-integer s :start (1+ p))))
               (if (= lead 1)
                   (bits (+ exp bias) mantissa)
                   (bits 0 mantissa))))))))

(defun clif-type-bits (type)
  "Width in bits of the scalar CLIF type named TYPE (a string)."
  (parse-integer type :start 1))

;;; Reading a function

(defun read-clif (path)
  "The function in the .clif file PATH as a plist (described above)."
  (let ((lines (mapcar #'strip-clif-line (uiop:read-file-lines path)))
        (name nil)
        (sig-returns (make-hash-table :test 'equal)) ; sigN -> result types
        (fn-sigs (make-hash-table :test 'equal))     ; fnN -> sigN
        (aliases (make-hash-table :test 'equal))
        (defs (make-hash-table :test 'equal))        ; vN -> (:param TYPE) | (:inst INST I)
        (terms (make-hash-table :test 'equal))       ; vN -> term
        (blocks '())                                 ; (NAME PARAMS INSTS), reversed
        (block-calls '()) (jump-tables '()) (call-args (make-hash-table))
        (inst-terms (make-hash-table :test 'eq))     ; instruction -> its term
        (n-block-calls 0) (block-calls-here '()))
    ;; Parse: header, preamble declarations, then blocks of instructions.
    (dolist (line lines)
      (cond ((zerop (length line)))
            ((uiop:string-prefix-p "function " line)
             (setf name (subseq line 9 (position #\( line))))
            ((string= line "}"))
            ((and (null blocks) (search " = " line))
             ;; Preamble: sigN = (PARAMS) -> RETURNS CALLCONV, fnN = ... sigN
             (let ((lhs (subseq line 0 (search " = " line)))
                   (rhs (subseq line (+ 3 (search " = " line)))))
               (cond ((uiop:string-prefix-p "sig" lhs)
                      (let ((arrow (search "->" rhs)))
                        (setf (gethash lhs sig-returns)
                              (when arrow
                                (mapcar (lambda (ret)
                                          (first (uiop:split-string
                                                  (string-trim " " ret) :separator " ")))
                                        (uiop:split-string
                                         (subseq rhs (+ 2 arrow)) :separator ","))))))
                     ((uiop:string-prefix-p "fn" lhs)
                      (setf (gethash lhs fn-sigs)
                            (car (last (uiop:split-string rhs :separator " "))))))))
            ((and (uiop:string-prefix-p "block" line)
                  (char= (char line (1- (length line))) #\:))
             ;; blockN(vA: TYPE, ...) [cold]:
             (let* ((open (position #\( line))
                    (bname (subseq line 0 (or open (position-if (lambda (c) (find c " :")) line))))
                    (params (when open
                              (loop for param in (uiop:split-string
                                                  (subseq line (1+ open) (position #\) line))
                                                  :separator ",")
                                    for (v ty) = (mapcar (lambda (s) (string-trim " " s))
                                                         (uiop:split-string param :separator ":"))
                                    when (plusp (length v))
                                      collect v
                                      and do (setf (gethash v defs) (list :param ty))))))
               (push (list bname params '()) blocks)))
            ((search " -> " line)
             ;; vA -> vB: an alias
             (let ((p (search " -> " line)))
               (setf (gethash (subseq line 0 p) aliases) (subseq line (+ 4 p)))))
            (t
             (let* ((eq (search " = " line))
                    (results (when eq
                               (mapcar (lambda (s) (string-trim " " s))
                                       (uiop:split-string (subseq line 0 eq) :separator ","))))
                    (body (if eq (subseq line (+ 3 eq)) line))
                    (space (position #\Space body))
                    (opword (subseq body 0 space))
                    (dot (position #\. opword))
                    (inst (list :op (clif-intern (subseq opword 0 dot))
                                :type (when dot (subseq opword (1+ dot)))
                                :results results
                                :items (clif-items (clif-tokens (if space (subseq body space) ""))))))
               (loop for r in results for i from 0
                     do (setf (gethash r defs) (list :inst inst i)))
               (push inst (third (first blocks)))))))
    (setf blocks (nreverse (mapcar (lambda (b) (list (first b) (second b) (reverse (third b))))
                                   blocks)))
    (labels ((resolve (v)
               (let ((to (gethash v aliases))) (if to (resolve to) v)))
             (flags-of (inst)
               (let ((words (loop for item in (getf inst :items)
                                  until (or (not (stringp item)) (value-name-p item)
                                            (value-name-p (offset-base item)))
                                  collect item)))
                 (values (if words (clif-intern (format nil "~{~a~^.~}" words)) (clif-intern "none"))
                         (nthcdr (length words) (getf inst :items)))))
             (offset-base (item)
               (let ((p (position-if (lambda (c) (find c "+-")) item :start 1)))
                 (if p (subseq item 0 p) item)))
             (offset (item)
               (let ((p (position-if (lambda (c) (find c "+-")) item :start 1)))
                 (if p (parse-clif-integer (subseq item p)) 0)))
             (pure-p (inst)
               (let ((op (getf inst :op)))
                 (and (= (length (getf inst :results)) 1)
                      (or (and (eq op 'load) (pure-load-flags-p (flags-of inst)))
                          (pure-for-egraph-p op)))))
             (shares-result-p (inst)
               (and (member (getf inst :op) +shared-result-ops+)
                    (= (length (getf inst :results)) 1)))
             (result-type (inst i)
               (let ((op (getf inst :op)))
                 (cond ((member op '(call call_indirect))
                        (let* ((callee (if (eq op 'call)
                                           (second (first (getf inst :items)))
                                           (first (getf inst :items))))
                               (sig (if (eq op 'call) (gethash callee fn-sigs) callee)))
                          (nth i (or (gethash sig sig-returns)
                                     (error "No signature for ~a in ~a" callee name)))))
                       ((and (= i 0) (getf inst :type)))
                       ;; A fixed result type is not printed (uload32 is always i64).
                       ((and (= i 0) (fixed-clif-type op)) (string-downcase (fixed-clif-type op)))
                       (t (error "Result type of ~a in ~a unknown" op name)))))
             (value (v)
               (let ((v (resolve v)))
                 (or (gethash v terms)
                     (setf (gethash v terms)
                           (destructuring-bind (kind a &optional b) (gethash v defs)
                             (ecase kind
                               (:param (list 'param (clif-intern a) (clif-intern v)))
                               (:inst (if (or (pure-p a) (shares-result-p a))
                                          (inst-term a)
                                          (list 'param (clif-intern (result-type a b))
                                                (clif-intern v))))))))))
             (block-call (item)
               (destructuring-bind (block &rest args)
                   (if (stringp item) (list item) (rest item))
                 (let ((bc (clif-intern (format nil "bc~d" n-block-calls))))
                   (incf n-block-calls)
                   (push (cons bc (clif-intern block)) block-calls)
                   (setf (gethash bc call-args) (mapcar #'value args))
                   (push bc block-calls-here)
                   bc)))
             (leaf (item)
               (cond ((value-name-p item) (value item))
                     ((or (digit-char-p (char item 0)) (find (char item 0) "+-"))
                      (parse-clif-integer item))
                     (t (clif-intern item))))
             (inst-term (inst)
               (or (gethash inst inst-terms)
                   (setf (gethash inst inst-terms)
                         (let* ((op (getf inst :op))
                                (type (getf inst :type))
                                (items (getf inst :items))
                                (args
                                  (case op
                                    (iconst
                                     (list (ldb (byte (clif-type-bits type) 0)
                                                (parse-clif-integer (first items)))))
                                    (f32const (list (parse-clif-float (first items) 8 23)))
                                    (f64const (list (parse-clif-float (first items) 11 52)))
                                    ((jump) (list (block-call (first items))))
                                    (brif (list (value (first items))
                                                (block-call (second items))
                                                (block-call (third items))))
                                    (br_table
                                     (let* ((v (value (first items)))
                                            (default (block-call (second items)))
                                            (entries (mapcar #'block-call (rest (third items))))
                                            (jt (clif-intern (format nil "jt~d" (length jump-tables)))))
                                       (push (list* jt default entries) jump-tables)
                                       (list v jt)))
                                    ;; call FN(ARG, ...): Call { args, func_ref }
                                    (call (destructuring-bind (fn &rest args) (rest (first items))
                                            (append (mapcar #'value args) (list (clif-intern fn)))))
                                    ;; call_indirect SIG, CALLEE(ARG, ...): CallIndirect { args, sig_ref }
                                    (call_indirect
                                     (destructuring-bind (sig (apply callee &rest args)) items
                                       (declare (ignore apply))
                                       (append (mapcar #'value (cons callee args))
                                               (list (clif-intern sig)))))
                                    (t
                                     (if (member op +memflags-ops+)
                                         (multiple-value-bind (flags rest) (flags-of inst)
                                           (cons flags
                                                 (if (member op +offset-ops+)
                                                     (append (mapcar #'leaf (butlast rest))
                                                             (list (value (offset-base (car (last rest))))
                                                                   (offset (car (last rest)))))
                                                     (mapcar #'leaf rest))))
                                         (mapcar (lambda (item)
                                                   (if (stringp item)
                                                       (leaf item)
                                                       (error "Unexpected operand ~s of ~a in ~a"
                                                              item op name)))
                                                 items))))))
                           (when (member op +typed-term-ops+)
                             (unless type (error "~a has no type in ~a" op name))
                             (push (clif-intern type) args))
                           (cons op args))))))
      (let* ((trap-blocks
               (loop for (bname nil insts) in blocks
                     for last = (car (last insts))
                     when (and last (eq (getf last :op) 'trap)
                               (every #'pure-p (butlast insts)))
                       collect (cons (clif-intern bname) (clif-intern (first (getf last :items))))))
             (block-terms
               (loop for (bname params insts) in blocks
                     collect (progn
                               (setf block-calls-here '())
                               (let ((entries
                                       (loop for inst in insts
                                             unless (pure-p inst)
                                               collect (let ((term (inst-term inst)))
                                                         (if (and (getf inst :results)
                                                                  (not (shares-result-p inst)))
                                                             (list* 'results term
                                                                    (mapcar #'value (getf inst :results)))
                                                             term)))))
                                 (list* 'block (clif-intern bname)
                                        (cons 'params (mapcar #'value params))
                                        (append entries
                                                (loop for bc in (reverse block-calls-here)
                                                      for args = (gethash bc call-args)
                                                      when args
                                                        collect (list* 'args bc args)))))))))
        (list :name name
              :block-calls (reverse block-calls)
              :trap-blocks trap-blocks
              :jump-tables (reverse jump-tables)
              :term (cons 'func block-terms)))))))

(defun embed-cfg (fn)
  "FN's :TERM in the encoding the rules expect (see Control flow in
prelude.lisp). Sharing is kept.

- The facts of :BLOCK-CALLS, :TRAP-BLOCKS and :JUMP-TABLES are built in:
  every block call BC whose block only traps becomes (trap-block BC TRAPCODE),
  every jump table JT becomes (jump-table DEFAULT ENTRIES).
- Every list of terms is a chain (seq X1 (seq X2 ... (seq Xn end))), so that
  no node has more arguments than its opcode's operands: the blocks of FUNC,
  the skeleton entries of BLOCK, the values of PARAMS, RESULTS and ARGS, the
  entries of a jump table, and the value list of a varargs instruction. A
  varargs instruction's value list is the run of its arguments that are
  values (conses, where everything else is a leaf), or END first if it has
  none."
  (let* ((blocks (getf fn :block-calls))
         (traps (getf fn :trap-blocks))
         (leaves (make-hash-table :test 'eq))
         (memo (make-hash-table :test 'eq)))
    (labels ((block-call (bc)
               (let* ((block (or (cdr (assoc bc blocks)) bc))
                      (code (cdr (assoc block traps))))
                 (if code (list 'trap-block bc code) bc)))
             (chain (items)
               (reduce (lambda (x rest) (list 'seq x rest)) items
                       :from-end t :initial-value 'end))
             (varargs (args)
               (let* ((start (position-if #'consp args))
                      (end (if start (position-if #'atom args :start start) 0)))
                 (append (mapcar #'walk (subseq args 0 (or start 0)))
                         (list (chain (mapcar #'walk (subseq args (or start 0) end))))
                         (mapcar #'walk (subseq args (or end (length args)))))))
             (node (x)
               (destructuring-bind (head &rest args) x
                 (cons head
                       (case head
                         ((func params) (list (chain (mapcar #'walk args))))
                         (block (list (first args) (walk (second args))
                                      (chain (mapcar #'walk (cddr args)))))
                         ((results args) (list (walk (first args))
                                               (chain (mapcar #'walk (rest args)))))
                         ((call call_indirect return return_call return_call_indirect
                           try_call try_call_indirect)
                          (varargs args))
                         (t (mapcar #'walk args))))))
             (walk (x)
               (cond ((symbolp x) (gethash x leaves x))
                     ((atom x) x)
                     (t (or (gethash x memo)
                            (setf (gethash x memo) (node x)))))))
      (loop for (bc) in blocks
            do (setf (gethash bc leaves) (block-call bc)))
      (loop for (jt default . entries) in (getf fn :jump-tables)
            do (setf (gethash jt leaves)
                     (list 'jump-table (block-call default)
                           (chain (map 'list #'block-call entries)))))
      (walk (getf fn :term)))))

(defun write-problems (file)
  "Write an instance BENCHMARK/MODULE/NAME for every clif/BENCHMARK/MODULE/NAME.clif."
  (let ((clif (truename (asdf:system-relative-pathname "ggs-benchmark" "cranelift/clif/"))))
    (write-instance-file
     file (loop for path in (sort (directory (merge-pathnames "**/*.clif" clif))
                                  #'string< :key #'namestring)
                collect (list :name (enough-namestring (make-pathname :type nil :defaults path)
                                                       clif)
                              :lhs (embed-cfg (read-clif path)))))))
