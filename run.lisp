(uiop:define-package :ggs-benchmark
    (:use #:cl #:ggs #:alexandria)
  (:import-from #:metabang-bind #:bind)
  (:import-from #:serapeum #:eval-always #:lret #:plist-keys #:plist-values)
  (:export #:defbenchmark #:run-problems #:write-instance-file))

(in-package :ggs-benchmark)

(defun getf-required (plist indicator)
  (lret ((result (getf plist indicator '%unbound)))
    (when (eq result '%unbound)
      (error "Missing ~S from ~S" indicator plist))))

(defun get-required (symbol indicator)
  (lret ((result (get symbol indicator '%unbound)))
    (when (eq result '%unbound)
      (error "Missing ~S from ~S" indicator symbol))))

(defun default-instance-file (benchmark-name)
  (merge-pathnames "instance.cpk"
                   (asdf:component-pathname
                    (asdf:find-component "ggs-benchmark" benchmark-name))))

(defun write-instance-file (file instances)
  "Write the list INSTANCES to FILE with conspack. Shared subterms stay shared."
  (conspack:tracking-refs ()
    (conspack:encode-to-file instances file)))

(defun read-instance-file (file)
  (first (conspack:decode-file file)))

(defmacro defbenchmark (name ruleset cost-analysis
                        &rest args &key analyses (instances nil instances-p)
                                     target-cost backends eqsat-pulse
                                     soft-stall soft-walk hard-walk max-stall)
  (declare (ignore target-cost backends eqsat-pulse
                   soft-stall soft-walk hard-walk max-stall))
  `(progn
     (precompile-eqsat-rule-set ,ruleset)
     (precompile-stochastic-rule-set ,ruleset ,cost-analysis
                                     :analyses ,(ensure-list analyses))
     (setf (get ',name 'benchmark)
           (list* :ruleset ',ruleset
                  :cost-analysis ',cost-analysis
                  :analyses ',(remove-duplicates (cons cost-analysis (ensure-list analyses)))
                  ;; The default instance file is read at load time
                  :instances ,(if instances-p `',instances `(read-instance-file (default-instance-file ,name)))
                  ',(remove-from-plist args :analyses :instances)))))

;;; FIXME: remove this polyfill once term backend is implemented
(defun analysis-value (term analysis)
  (let* ((*egraph* (make-egraph :analyses analysis))
         (node (term-enode term)))
    (egraph-rebuild)
    (enode-analysis-data analysis node)))

(defun problem-target-cost (benchmark problem)
  (or (getf problem :target-cost)
      (let ((rhs (getf problem :rhs '%unbound)))
        (unless (eq rhs '%unbound)
          (analysis-value rhs (getf-required (get-required benchmark 'benchmark) :cost-analysis))))
      (getf (get-required benchmark 'benchmark) :target-cost)))

(defgeneric run-backend (backend benchmark problem &key nproc workers max-time early-stop)
  (:documentation "Return the best term, its cost, and a plist of statistics that
includes :COST-HISTORY, a list of (TIME COST) for each improvement of the cost,
TIME in internal time units since the start."))

(defun make-cost-recorder (start-time initial-cost)
  "Return a function that records a cost if it improves on the costs so far, and
that returns the cost history when called without argument."
  (let ((history '()) (best initial-cost))
    (lambda (&optional cost)
      (cond ((not cost) (reverse history))
            ((< cost best)
             (setq best cost)
             (push (list (- (get-internal-real-time) start-time) cost) history))))))

(defmethod run-backend ((backend (eql :eqsat-backoff)) benchmark problem
                        &key max-time early-stop &allow-other-keys)
  (bind (((:plist ruleset cost-analysis analyses) (get-required benchmark 'benchmark))
         (*egraph* (make-egraph :analyses analyses))
         (root (term-enode (getf-required problem :lhs)))
         (target-cost (and early-stop (problem-target-cost benchmark problem)))
         (start-time (get-internal-real-time))
         (record (progn
                   (egraph-rebuild)
                   (make-cost-recorder start-time (enode-analysis-data cost-analysis root)))))
    (loop with backoff-state = (make-backoff-state)
          until (prog1 (run-rewrites ruleset :prune-constant #'numberp :backoff-state backoff-state)
                  (funcall record (enode-analysis-data cost-analysis root)))
          until (and target-cost
                     (<= (enode-analysis-data cost-analysis root)
                         target-cost))
          until (>= (get-internal-real-time)
                    (+ start-time (* max-time internal-time-units-per-second))))
    (multiple-value-bind (best-term best-cost) (greedy-extract root cost-analysis)
      (values best-term best-cost (list :cost-history (funcall record))))))

(defmethod run-backend ((backend (eql :eqsat)) benchmark problem
                        &key max-time early-stop &allow-other-keys)
  (bind (((:plist ruleset cost-analysis analyses) (get-required benchmark 'benchmark))
         (*egraph* (make-egraph :analyses analyses))
         (root (term-enode (getf-required problem :lhs)))
         (target-cost (and early-stop (problem-target-cost benchmark problem)))
         (start-time (get-internal-real-time))
         (record (progn
                   (egraph-rebuild)
                   (make-cost-recorder start-time (enode-analysis-data cost-analysis root)))))
    (loop until (prog1 (run-rewrites ruleset :prune-constant #'numberp)
                  (funcall record (enode-analysis-data cost-analysis root)))
          until (and target-cost
                     (<= (enode-analysis-data cost-analysis root)
                         target-cost))
          until (>= (get-internal-real-time)
                    (+ start-time (* max-time internal-time-units-per-second))))
    (multiple-value-bind (best-term best-cost) (greedy-extract root cost-analysis)
      (values best-term best-cost (list :cost-history (funcall record))))))

(defmethod run-backend ((backend (eql :eqsat-pulsing)) benchmark problem
                        &key max-time early-stop &allow-other-keys)
  (bind (((:plist ruleset cost-analysis analyses (eqsat-pulse _ 10))
          (get-required benchmark 'benchmark))
         (*egraph* (make-egraph :analyses analyses))
         (root (term-enode (getf-required problem :lhs)))
         (target-cost (and early-stop (problem-target-cost benchmark problem)))
         (start-time (get-internal-real-time))
         (record (progn
                   (egraph-rebuild)
                   (make-cost-recorder start-time (enode-analysis-data cost-analysis root)))))
    (loop with backoff-state = (make-backoff-state)
          for i from 0
          do (when (and (plusp i) (zerop (mod i eqsat-pulse)))
               (let ((best (greedy-extract root cost-analysis)))
                 (setq *egraph* (make-egraph :analyses analyses)
                       backoff-state (make-backoff-state)
                       root (term-enode best))
                 (egraph-rebuild)))
          until (prog1 (run-rewrites ruleset :prune-constant #'numberp :backoff-state backoff-state)
                  (funcall record (enode-analysis-data cost-analysis root)))
          until (and target-cost
                     (<= (enode-analysis-data cost-analysis root)
                         target-cost))
          until (>= (get-internal-real-time)
                    (+ start-time (* max-time internal-time-units-per-second))))
    (multiple-value-bind (best-term best-cost) (greedy-extract root cost-analysis)
      (values best-term best-cost (list :cost-history (funcall record))))))

(defmethod run-backend ((backend (eql :storw)) benchmark problem
                        &key max-time nproc workers early-stop)
  (bind (((:plist ruleset cost-analysis analyses
                  (soft-stall _ 100) (soft-walk _ 0)
                  (hard-walk _ soft-walk) (max-stall _ 16000))
          (get-required benchmark 'benchmark)))
    (stochastic-search (getf-required problem :lhs) ruleset cost-analysis
                       :max-time max-time
                       :nproc nproc
                       :workers workers
                       :analyses analyses
                       :soft-stall soft-stall :soft-walk soft-walk :hard-walk hard-walk :max-stall max-stall
                       :save-cost-history t
                       :target-cost (or (and early-stop (problem-target-cost benchmark problem))
                                        0))))

(defmethod run-backend ((backend (eql :storw-serial)) benchmark problem &rest args)
  (apply #'run-backend :storw benchmark problem :nproc 1 args))

(defun subset-instances (instances subset-spec)
  (cond ((null subset-spec) instances)
        ((numberp subset-spec) (subseq instances 0 subset-spec))
        (t (error "unknown subset spec: ~s" subset-spec))))

(defun make-numa-workers (n &key (heap 20000))
  "Launch N worker processes, each bound to its own NUMA node. HEAP is in MB."
  (loop for i below n
        collect (uiop:launch-program
                 `("numactl"
                   ,(format nil "--cpunodebind=~a" i)
                   ,(format nil "--membind=~a" i)
                   ,(uiop:native-namestring sb-ext:*runtime-pathname*)
                   "--core" ,(uiop:native-namestring sb-ext:*core-pathname*)
                   "--noinform" "--dynamic-space-size" ,(format nil "~a" heap)
                   "--non-interactive"
                   "--eval" "(ql:quickload \"ggs-benchmark\" :silent t)"
                   "--eval" "(ggs/stochastic::worker-loop)")
                 :input :stream
                 :output :stream
                 :error-output *error-output*)))

(defun stop-workers (workers)
  (dolist (proc workers)
    (write '(uiop:quit) :stream (uiop:process-info-input proc))
    (terpri (uiop:process-info-input proc))
    (finish-output (uiop:process-info-input proc))
    (handler-case
        (sb-sys:with-deadline (:seconds 1)
          (uiop:wait-process proc))
      (sb-ext:timeout ()
        (uiop:terminate-process proc)
        (uiop:wait-process proc)))))

(defun run-problems (benchmark &key (max-time 5) (nproc 1) (numa 1) (early-stop t) subset
                                 (prefix (string-downcase (symbol-name benchmark)))
                                 (backends (getf (get-required benchmark 'benchmark) :backends
                                                 '(:eqsat-backoff :eqsat-pulsing :storw))))
  (let ((streams (mapcar (lambda (backend)
                           (open (format nil "~A-~(~A~).csv" prefix backend)
                                 :direction :output :external-format :latin-1 :if-exists :supersede))
                         backends))
        (workers (and (> numa 1)
                      (make-numa-workers numa :heap (* (ceiling nproc numa) 1000))))
        (problems (subset-instances (getf-required (get-required benchmark 'benchmark) :instances)
                                    subset))
        ;; Terms may be DAGs
        (*print-circle* t))
    (unwind-protect
         (dolist (p problems)
           (format t "TARGET-COST: ~a " (problem-target-cost benchmark p))
           ;; CSV row: term, cost, target cost, other statistics, then the
           ;; cost history as seconds:cost;seconds:cost;...
           (mapcar (lambda (backend stream)
                     (multiple-value-bind (best-term best-cost plist)
                         (float-features:with-float-traps-masked t
                           (run-backend backend benchmark p :max-time max-time :nproc nproc :workers workers
                                                              :early-stop early-stop))
                       (format stream "~a,~a~{,~a~},~{~,3f:~a~^;~}~%" best-cost
                               (problem-target-cost benchmark p)
                               (plist-values (remove-from-plist plist :cost-history))
                               (loop for (time cost) in (getf plist :cost-history)
                                     collect (/ time internal-time-units-per-second)
                                     collect cost))
                       (format t "~a: ~a " backend best-cost)))
                   backends streams)
           (terpri))
      (mapc #'close streams)
      (stop-workers workers))))
