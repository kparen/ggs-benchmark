;;;; Cranelift's mid-end optimizations as a ggs rewrite system.
;;;;
;;;; The rules of Cranelift's egraph pass (cranelift/codegen/src/opts/*.isle at
;;;; wasmtime 209d6c4d2963eed81edc839878cddb0a9dc15880) translated to ggs, the
;;;; Rust helpers they call ported to Lisp, and Cranelift's cost model as the
;;;; CLIF-COST analysis. Each rule is preceded by the ISLE rule it comes from.
;;;; An instance is one function of a Sightglass benchmark as Cranelift has it
;;;; just before the egraph pass (see gen.lisp); the term encoding is described
;;;; in the package documentation below.

(uiop:define-package #:ggs-benchmark/cranelift
  (:use #:cl #:ggs #:ggs-benchmark)
  (:import-from #:alexandria #:when-let*)
  (:documentation "Cranelift's `cranelift/codegen/src/opts/*.isle` rewrite rules
as ggs rulesets, plus Lisp ports of the Rust helpers they call.

Term encoding (single-sorted, first order):

- Every CLIF value is a term whose head is the CLIF opcode, e.g. (iadd x y).
  An opcode takes its result type as the first argument only where Cranelift's
  InstBuilder takes an explicit type: (iconst i32 7), (uextend i64 x),
  (load i64 flags p 0). Every other value's type is computed by the CLIF-TYPE
  analysis as Cranelift computes it, from the controlling operand's type
  ((icmp eq x y) is as_truthy of x's) or fixed by the opcode ((f32const k)).
- Leaves (0-arity terms) carry immediates: types are symbols (i32, f64, i32x4),
  condition codes are symbols (eq, slt, ...), Imm64 is the immediate's bits as
  an unsigned integer masked to the type's width, Ieee16/32/64/128 and Constant
  are raw bit patterns as unsigned integers.
- Values defined outside the rewritten expression (function and block
  parameters) are written (param TYPE NAME), e.g. (param i32 x).
- Lists of terms are chains (seq X1 (seq X2 ... (seq Xn end))): a function's
  blocks, a block's skeleton entries, a call's arguments, a jump table's
  entries, ... So no node has more arguments than an opcode's operands.
- Guards only ever inspect leaf-bound values, never engine data structures, so
  the rules run under any ggs backend. The one exception is the CLIF-TYPE
  analysis, used where a rule needs the type of a value that has no type
  leaf."))

(in-package #:ggs-benchmark/cranelift)


;;;; Lisp port of Cranelift's generated ISLE numerics (`numerics.isle`).
;;;;
;;;; Cranelift generates these from a schema in
;;;; `cranelift/codegen/meta/src/gen_isle.rs` (`gen_numerics_isle`); this file
;;;; reproduces that schema so every `{ty}_{op}` helper has the same semantics:
;;;;
;;;; - `checked_*` are partial: NIL when Rust returns None.
;;;; - `wrapping_*` wrap to the type's width.
;;;; - The plain variants (`add`, `sub`, `shl`, ...) signal an error where Rust
;;;;   panics.
;;;;
;;;; ISLE name `u64_wrapping_add` becomes the Lisp function `u64-wrapping-add`.
;;;;
;;;; There is no hand-written Rust for these: gen_isle.rs emits each Rust
;;;; function from the `body` string of a `NumericOp` schema entry. Each group
;;;; below is preceded by the schema entries it ports, with file, line numbers
;;;; and a GitHub link, all from wasmtime commit
;;;; 209d6c4d2963eed81edc839878cddb0a9dc15880. The generator itself:
;;;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/meta/src/gen_isle.rs#L909

(eval-when (:compile-toplevel :load-toplevel :execute)

  ;; Rust: cranelift/codegen/meta/src/gen_isle.rs, line 545-561
  ;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/meta/src/gen_isle.rs#L545-L561
  ;;
  ;;     fn all() -> impl Iterator<Item = NumericType> {
  ;;         [1, 2, 4, 8, 16].into_iter().flat_map(|byte_width| {
  ;;             [true, false]
  ;;                 .into_iter()
  ;;                 .map(move |signed| NumericType { signed, byte_width })
  ;;         })
  ;;     }
  ;;
  ;;     fn name(&self) -> &'static str {
  ;;         let idx = self.byte_width.ilog2();
  ;;         let idx = usize::try_from(idx).unwrap();
  ;;         if self.signed {
  ;;             ["i8", "i16", "i32", "i64", "i128"][idx]
  ;;         } else {
  ;;             ["u8", "u16", "u32", "u64", "u128"][idx]
  ;;         }
  ;;     }
  (defparameter +numeric-types+
    '((i8 t 8) (u8 nil 8) (i16 t 16) (u16 nil 16) (i32 t 32) (u32 nil 32)
      (i64 t 64) (u64 nil 64) (i128 t 128) (u128 nil 128))
    "(NAME SIGNEDP BITS) for each ISLE numeric type.")

  (defun numeric-type-info (name)
    (or (assoc name +numeric-types+ :test #'string=)
        (error "Unknown numeric type ~a" name)))

  (defun numeric-fn-name (&rest parts)
    (intern (string-upcase (format nil "~{~a~^-~}" parts)) '#:ggs-benchmark/cranelift)))

;;; Range helpers

(declaim (inline wrap-to fits-p))
(defun wrap-to (x signedp bits)
  "Wrap integer X into the range of a SIGNEDP integer of BITS bits."
  (let ((u (ldb (byte bits 0) x)))
    (if (and signedp (logbitp (1- bits) u))
        (- u (ash 1 bits))
        u)))

(defun fits-p (x signedp bits)
  (if signedp
      (<= (- (ash 1 (1- bits))) x (1- (ash 1 (1- bits))))
      (<= 0 x (1- (ash 1 bits)))))

(defun checked (x signedp bits)
  "X if it is representable, else NIL (Rust's None)."
  (and (fits-p x signedp bits) x))

(defun unwrap-or-panic (x what &rest args)
  (or x (apply #'error what args)))

;;; Bit-counting helpers on the two's-complement bits of X in BITS.

(defun trailing-zeros (x bits)
  (let ((u (ldb (byte bits 0) x)))
    (if (zerop u) bits (1- (integer-length (logand u (- u)))))))

(defun leading-zeros (x bits)
  (- bits (integer-length (ldb (byte bits 0) x))))

(defun trailing-ones (x bits)
  (trailing-zeros (lognot x) bits))

(defun leading-ones (x bits)
  (leading-zeros (lognot x) bits))

(defun rotate-left (x n bits signedp)
  (let* ((u (ldb (byte bits 0) x))
         (n (mod n bits)))
    (wrap-to (logior (ash u n) (ash u (- n bits))) signedp bits)))

;;; Rust integer division truncates toward zero and so does CL:TRUNCATE.

(defun checked-div (a b signedp bits)
  (unless (zerop b)
    (checked (truncate a b) signedp bits)))

(defun checked-rem (a b signedp bits)
  ;; Rust's checked_rem is None for MIN % -1, since MIN / -1 overflows.
  (unless (or (zerop b) (null (checked (truncate a b) signedp bits)))
    (rem a b)))

(defun checked-shift (a b signedp bits leftp)
  ;; Rust's checked_shl/shr only fail when the shift amount is >= BITS.
  (when (< b bits)
    (wrap-to (ash a (if leftp b (- b))) signedp bits)))

(defun wrapping-shift (a b signedp bits leftp)
  (wrap-to (ash a (if leftp (mod b bits) (- (mod b bits)))) signedp bits))

(defmacro define-numeric-ops (ty)
  (destructuring-bind (ty signedp bits) (numeric-type-info ty)
    (flet ((fn (op) (numeric-fn-name ty op)))
      `(progn
         ;; Comparisons
         ;;
         ;; Rust: cranelift/codegen/meta/src/gen_isle.rs, line 640-670
         ;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/meta/src/gen_isle.rs#L640-L670
         ;;
         ;;     // Comparisons.
         ;;     ops.push(NumericOp {
         ;;         name: "eq",
         ;;         body: "a == b",
         ;;         ..comparison.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "ne",
         ;;         body: "a != b",
         ;;         ..comparison.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "lt",
         ;;         body: "a < b",
         ;;         ..comparison.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "lt_eq",
         ;;         body: "a <= b",
         ;;         ..comparison.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "gt",
         ;;         body: "a > b",
         ;;         ..comparison.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "gt_eq",
         ;;         body: "a >= b",
         ;;         ..comparison.clone()
         ;;     });
         (defun ,(fn "eq") (a b) (= a b))
         (defun ,(fn "ne") (a b) (/= a b))
         (defun ,(fn "lt") (a b) (< a b))
         (defun ,(fn "lt-eq") (a b) (<= a b))
         (defun ,(fn "gt") (a b) (> a b))
         (defun ,(fn "gt-eq") (a b) (>= a b))
         ;; Arithmetic: checked (partial), wrapping, and panicking variants
         ;;
         ;; Rust: cranelift/codegen/meta/src/gen_isle.rs, line 672-750
         ;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/meta/src/gen_isle.rs#L672-L750
         ;;
         ;;     // Arithmetic operations.
         ;;     //
         ;;     // For each operation (e.g. addition) we have three variants:
         ;;     //
         ;;     // * partial ctor `checked_add`: no return value on overflow
         ;;     // * ctor `wrapping_add`: wraps on overflow
         ;;     // * ctor `add`: non-partial but panics at runtime on overflow
         ;;     ops.push(NumericOp {
         ;;         name: "checked_add",
         ;;         body: "a.checked_add(b)",
         ;;         ..partial_binop.clone()
         ;;     });
         ;;
         ;;     ops.push(NumericOp {
         ;;         name: "wrapping_add",
         ;;         body: "a.wrapping_add(b)",
         ;;         ..binop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "add",
         ;;         body: r#"a.checked_add(b).unwrap_or_else(|| panic!("addition overflow: {a} + {b}"))"#,
         ;;         ..binop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "checked_sub",
         ;;         body: "a.checked_sub(b)",
         ;;         ..partial_binop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "wrapping_sub",
         ;;         body: "a.wrapping_sub(b)",
         ;;         ..binop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;             name: "sub",
         ;;             body: r#"a.checked_sub(b).unwrap_or_else(|| panic!("subtraction overflow: {a} - {b}"))"#,
         ;;             ..binop.clone()
         ;;         });
         ;;     ops.push(NumericOp {
         ;;         name: "checked_mul",
         ;;         body: "a.checked_mul(b)",
         ;;         ..partial_binop.clone()
         ;;     });
         ;;
         ;;     ops.push(NumericOp {
         ;;         name: "wrapping_mul",
         ;;         body: "a.wrapping_mul(b)",
         ;;         ..binop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;             name: "mul",
         ;;             body: r#"a.checked_mul(b).unwrap_or_else(|| panic!("multiplication overflow: {a} * {b}"))"#,
         ;;             ..binop.clone()
         ;;         });
         ;;     ops.push(NumericOp {
         ;;         name: "checked_div",
         ;;         body: "a.checked_div(b)",
         ;;         ..partial_binop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "wrapping_div",
         ;;         body: "a.wrapping_div(b)",
         ;;         ..binop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "div",
         ;;         body: r#"a.checked_div(b).unwrap_or_else(|| panic!("div failure: {a} / {b}"))"#,
         ;;         ..binop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "checked_rem",
         ;;         body: "a.checked_rem(b)",
         ;;         ..partial_binop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "rem",
         ;;         body: r#"a.checked_rem(b).unwrap_or_else(|| panic!("rem failure: {a} % {b}"))"#,
         ;;         ..binop.clone()
         ;;     });
         ,@(loop for (op lisp-op) in '(("add" +) ("sub" -) ("mul" *))
                 append
                 `((defun ,(fn (format nil "checked-~a" op)) (a b)
                     (checked (,lisp-op a b) ,signedp ,bits))
                   (defun ,(fn (format nil "wrapping-~a" op)) (a b)
                     (wrap-to (,lisp-op a b) ,signedp ,bits))
                   (defun ,(fn op) (a b)
                     (unwrap-or-panic (checked (,lisp-op a b) ,signedp ,bits)
                                      ,(format nil "~a ~a overflow: ~~a, ~~a" ty op) a b))))
         (defun ,(fn "checked-div") (a b) (checked-div a b ,signedp ,bits))
         (defun ,(fn "wrapping-div") (a b)
           (when (zerop b) (error ,(format nil "~a division by zero" ty)))
           (wrap-to (truncate a b) ,signedp ,bits))
         (defun ,(fn "div") (a b)
           (unwrap-or-panic (checked-div a b ,signedp ,bits)
                            ,(format nil "~a div failure: ~~a / ~~a" ty) a b))
         (defun ,(fn "checked-rem") (a b) (checked-rem a b ,signedp ,bits))
         (defun ,(fn "rem") (a b)
           (unwrap-or-panic (checked-rem a b ,signedp ,bits)
                            ,(format nil "~a rem failure: ~~a % ~~a" ty) a b))
         ;; Bitwise
         ;;
         ;; Rust: cranelift/codegen/meta/src/gen_isle.rs, line 751-814
         ;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/meta/src/gen_isle.rs#L751-L814
         ;;
         ;;     // Bitwise operations.
         ;;     //
         ;;     // When applicable (e.g. shifts) we have checked, wrapping, and
         ;;     // unwrapping variants, similar to arithmetic operations.
         ;;     ops.push(NumericOp {
         ;;         name: "and",
         ;;         body: "a & b",
         ;;         ..binop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "or",
         ;;         body: "a | b",
         ;;         ..binop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "xor",
         ;;         body: "a ^ b",
         ;;         ..binop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "not",
         ;;         body: "!a",
         ;;         ..unop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "checked_shl",
         ;;         body: "a.checked_shl(b)",
         ;;         ..partial_shift.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "wrapping_shl",
         ;;         body: "a.wrapping_shl(b)",
         ;;         ..shift.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "shl",
         ;;         body: r#"a.checked_shl(b).unwrap_or_else(|| panic!("shl overflow: {a} << {b}"))"#,
         ;;         ..shift.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "checked_shr",
         ;;         body: "a.checked_shr(b)",
         ;;         ..partial_shift.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "wrapping_shr",
         ;;         body: "a.wrapping_shr(b)",
         ;;         ..shift.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "shr",
         ;;         body: r#"a.checked_shr(b).unwrap_or_else(|| panic!("shr overflow: {a} >> {b}"))"#,
         ;;         ..shift.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "rotl",
         ;;         body: "a.rotate_left(b)",
         ;;         ..shift.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "rotr",
         ;;         body: "a.rotate_right(b)",
         ;;         ..shift.clone()
         ;;     });
         (defun ,(fn "and") (a b) (logand a b))
         (defun ,(fn "or") (a b) (logior a b))
         (defun ,(fn "xor") (a b) (logxor a b))
         (defun ,(fn "not") (a) (wrap-to (lognot a) ,signedp ,bits))
         ,@(loop for (dir leftp) in '(("shl" t) ("shr" nil))
                 append
                 `((defun ,(fn (format nil "checked-~a" dir)) (a b)
                     (checked-shift a b ,signedp ,bits ,leftp))
                   (defun ,(fn (format nil "wrapping-~a" dir)) (a b)
                     (wrapping-shift a b ,signedp ,bits ,leftp))
                   (defun ,(fn dir) (a b)
                     (unwrap-or-panic (checked-shift a b ,signedp ,bits ,leftp)
                                      ,(format nil "~a ~a overflow: ~~a, ~~a" ty dir) a b))))
         (defun ,(fn "rotl") (a b) (rotate-left a b ,bits ,signedp))
         (defun ,(fn "rotr") (a b) (rotate-left a (- b) ,bits ,signedp))
         ;; Predicates, each with the extractors gen_isle.rs derives from it:
         ;; {ty}_matches_{p} (bool <- ty), {ty}_extract_{p} and {ty}_when_{p}
         ;; are internal ISLE extractors expanded by the translator.
         ;;
         ;; Rust: cranelift/codegen/meta/src/gen_isle.rs, line 816-840
         ;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/meta/src/gen_isle.rs#L816-L840
         ;;
         ;;     // Predicates.
         ;;     //
         ;;     // We generate both pure constructors and a variety of extractors
         ;;     // for these. See the relevant comments in `gen_numerics_isle` about
         ;;     // the extractors.
         ;;     ops.push(NumericOp {
         ;;         name: "is_zero",
         ;;         body: "a == 0",
         ;;         ..predicate.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "is_non_zero",
         ;;         body: "a != 0",
         ;;         ..predicate.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "is_odd",
         ;;         body: "a & 1 == 1",
         ;;         ..predicate.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "is_even",
         ;;         body: "a & 1 == 0",
         ;;         ..predicate.clone()
         ;;     });
         ;;
         ;; Rust: cranelift/codegen/meta/src/gen_isle.rs, line 897-903
         ;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/meta/src/gen_isle.rs#L897-L903
         ;;
         ;;         // Operations that apply only to unsigned numbers.
         ;;         ops.push(NumericOp {
         ;;             name: "is_power_of_two",
         ;;             body: "a.is_power_of_two()",
         ;;             ..predicate.clone()
         ;;         });
         ;;     }
         ;;
         ;; Rust: cranelift/codegen/meta/src/gen_isle.rs, line 952-1005
         ;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/meta/src/gen_isle.rs#L952-L1005
         ;;
         ;;     // When generating extractors for a `{ty}_is_foo` predicate,
         ;;     // we generate the following:
         ;;     //
         ;;     // * bool <- ty etor: `{ty}_matches_foo`
         ;;     // * ty <- ty etor: `{ty}_extract_foo`
         ;;     // * () <- ty etor: `{ty}_when_foo`
         ;;     // * () <- ty etor: `{ty}_when_not_foo`
         ;;     //
         ;;     // The last three are defined as local extractors that are
         ;;     // implemented in terms of the first. This gives the ISLE compiler
         ;;     // visibility into the extractors' overlapping-ness.
         ;;     if op.etors {
         ;;         debug_assert_eq!(op.args.len(), 1);
         ;;         debug_assert_eq!(op.args[0].1, ty);
         ;;         debug_assert_eq!(op.ret, "bool");
         ;;         debug_assert!(op.name.starts_with("is_"));
         ;;
         ;;         // Cut of the `is_` prefix.
         ;;         let base_name = &op.name[3..];
         ;;         debug_assert!(base_name.len() > 0);
         ;;
         ;;         fmtln!(isle, "(decl pure {ty}_matches_{base_name} (bool) {ty})");
         ;;         fmtln!(
         ;;             isle,
         ;;             "(extern extractor {ty}_matches_{base_name} {ty}_matches_{base_name})"
         ;;         );
         ;;         fmtln!(rust, "#[inline]");
         ;;         fmtln!(
         ;;             rust,
         ;;             "fn {ty}_matches_{base_name}(&mut self, a: {ty}) -> Option<bool> {{"
         ;;         );
         ;;         rust.indent(|rust| {
         ;;             fmtln!(rust, "Some({body})");
         ;;         });
         ;;         fmtln!(rust, "}}");
         ;;
         ;;         fmtln!(isle, "(decl pure {ty}_extract_{base_name} ({ty}) {ty})");
         ;;         fmtln!(
         ;;             isle,
         ;;             "(extractor ({ty}_extract_{base_name} x) (and ({ty}_matches_{base_name} true) x))"
         ;;         );
         ;;
         ;;         fmtln!(isle, "(decl pure {ty}_when_{base_name} () {ty})");
         ;;         fmtln!(
         ;;             isle,
         ;;             "(extractor ({ty}_when_{base_name}) ({ty}_matches_{base_name} true))"
         ;;         );
         ;;
         ;;         fmtln!(isle, "(decl pure {ty}_when_not_{base_name} () {ty})");
         ;;         fmtln!(
         ;;             isle,
         ;;             "(extractor ({ty}_when_not_{base_name}) ({ty}_matches_{base_name} false))"
         ;;         );
         ;;     }
         ,@(loop for (p body) in `(("zero" (zerop a))
                                   ("non-zero" (not (zerop a)))
                                   ("odd" (oddp a))
                                   ("even" (evenp a))
                                   ,@(unless signedp
                                       '(("power-of-two" (and (plusp a) (zerop (logand a (1- a))))))))
                 append
                 `((defun ,(fn (format nil "is-~a" p)) (a) ,body)
                   (defun ,(numeric-fn-name "match" ty "matches" p) (a) ,body)))
         ;; Miscellaneous unary operations
         ;;
         ;; Rust: cranelift/codegen/meta/src/gen_isle.rs, line 841-877
         ;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/meta/src/gen_isle.rs#L841-L877
         ;;
         ;;     // Miscellaneous unary operations.
         ;;     ops.push(NumericOp {
         ;;         name: "checked_ilog2",
         ;;         body: "a.checked_ilog2()",
         ;;         ret: "u32",
         ;;         ..partial_unop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "ilog2",
         ;;         body: r#"a.checked_ilog2().unwrap_or_else(|| panic!("ilog2 overflow: {a}"))"#,
         ;;         ret: "u32",
         ;;         ..unop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "trailing_zeros",
         ;;         body: "a.trailing_zeros()",
         ;;         ret: "u32",
         ;;         ..unop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "trailing_ones",
         ;;         body: "a.trailing_ones()",
         ;;         ret: "u32",
         ;;         ..unop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "leading_zeros",
         ;;         body: "a.leading_zeros()",
         ;;         ret: "u32",
         ;;         ..unop.clone()
         ;;     });
         ;;     ops.push(NumericOp {
         ;;         name: "leading_ones",
         ;;         body: "a.leading_ones()",
         ;;         ret: "u32",
         ;;         ..unop.clone()
         ;;     });
         (defun ,(fn "checked-ilog2") (a) (when (plusp a) (1- (integer-length a))))
         (defun ,(fn "ilog2") (a)
           (if (plusp a)
               (1- (integer-length a))
               (error ,(format nil "~a ilog2 overflow: ~~a" ty) a)))
         (defun ,(fn "trailing-zeros") (a) (trailing-zeros a ,bits))
         (defun ,(fn "trailing-ones") (a) (trailing-ones a ,bits))
         (defun ,(fn "leading-zeros") (a) (leading-zeros a ,bits))
         (defun ,(fn "leading-ones") (a) (leading-ones a ,bits))

         ;; Rust: cranelift/codegen/meta/src/gen_isle.rs, line 879-895
         ;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/meta/src/gen_isle.rs#L879-L895
         ;;
         ;;     if ty.signed {
         ;;         // Operations that apply only to signed numbers.
         ;;         ops.push(NumericOp {
         ;;             name: "checked_neg",
         ;;             body: "a.checked_neg()",
         ;;             ..partial_unop.clone()
         ;;         });
         ;;         ops.push(NumericOp {
         ;;             name: "wrapping_neg",
         ;;             body: "a.wrapping_neg()",
         ;;             ..unop.clone()
         ;;         });
         ;;         ops.push(NumericOp {
         ;;             name: "neg",
         ;;             body: r#"a.checked_neg().unwrap_or_else(|| panic!("negation overflow: {a}"))"#,
         ;;             ..unop.clone()
         ;;         });
         ,@(when signedp
             `((defun ,(fn "checked-neg") (a) (checked (- a) t ,bits))
               (defun ,(fn "wrapping-neg") (a) (wrap-to (- a) t ,bits))
               (defun ,(fn "neg") (a)
                 (unwrap-or-panic (checked (- a) t ,bits)
                                  ,(format nil "~a negation overflow: ~~a" ty) a))))))))

;; Rust: cranelift/codegen/meta/src/gen_isle.rs, line 1012-1193
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/meta/src/gen_isle.rs#L1012-L1193
;;
;;     // Numeric type conversions.
;;     //
;;     // Naming and conventions:
;;     //
;;     // * Constructors:
;;     //   * "<from>_into_<to>" for lossless, infallible conversion
;;     //   * "<from>_try_into_<to>" for lossless, fallible conversions (exposed as
;;     //     partial constructors)
;;     //   * "<from>_unwrap_into_<to>" for lossless, fallible conversions that will
;;     //     panic at runtime if the conversion would be lossy
;;     //   * "<from>_truncate_into_<to>" for lossy, infallible conversions that
;;     //     ignore upper bits
;;     //   * "<from>_cast_[un]signed" for signed-to-unsigned (and vice versa)
;;     //     reinterpretation
;;     // * Extractors:
;;     //   * "<to>_from_<from>" for both fallible and infallible extractors
;;     //   * No unwrapping extractors
;;     //   * No truncating extractors
;;     //   * No signed-to-unsigned reinterpreting extractors
;;     for from in NumericType::all() {
;;         for to in NumericType::all() {
;;             if from == to {
;;                 continue;
;;             }
;;
;;             let from_name = from.name();
;;             let to_name = to.name();
;;
;;             let lossy = match (from.byte_width.cmp(&to.byte_width), from.signed, to.signed) {
;;                 // Widening with the same signedness is lossless.
;;                 (Ordering::Less, true, true) | (Ordering::Less, false, false) => false,
;;                 // Widening from unsigned to signed is lossless.
;;                 (Ordering::Less, false, true) => false,
;;                 // Widening from signed to unsigned is lossy.
;;                 (Ordering::Less, true, false) => true,
;;                 // Same width means we must be changing sign, since we skip
;;                 // `from == to`, and this is lossy.
;;                 (Ordering::Equal, _, _) => {
;;                     debug_assert_ne!(from.signed, to.signed);
;;                     true
;;                 }
;;                 // Narrowing is always lossy.
;;                 (Ordering::Greater, _, _) => true,
;;             };
;;
;;             let (ctor, partial, rust_ret) = if lossy {
;;                 (
;;                     "try_into",
;;                     " partial",
;;                     Cow::from(format!("Option<{to_name}>")),
;;                 )
;;             } else {
;;                 ("into", "", Cow::from(to_name))
;;             };
;;
;;             // Constructor.
;;             fmtln!(
;;                 isle,
;;                 "(decl pure{partial} {from_name}_{ctor}_{to_name} ({from_name}) {to_name})"
;;             );
;;             fmtln!(
;;                 isle,
;;                 "(extern constructor {from_name}_{ctor}_{to_name} {from_name}_{ctor}_{to_name})"
;;             );
;;             if !lossy {
;;                 fmtln!(
;;                     isle,
;;                     "(convert {from_name} {to_name} {from_name}_{ctor}_{to_name})"
;;                 );
;;             }
;;             fmtln!(rust, "#[inline]");
;;             fmtln!(
;;                 rust,
;;                 "fn {from_name}_{ctor}_{to_name}(&mut self, x: {from_name}) -> {rust_ret} {{"
;;             );
;;             rust.indent(|rust| {
;;                 if lossy {
;;                     fmtln!(rust, "{to_name}::try_from(x).ok()");
;;                 } else {
;;                     fmtln!(rust, "{to_name}::from(x)");
;;                 }
;;             });
;;             fmtln!(rust, "}}");
;;
;;             // Unwrapping constructor.
;;             if lossy {
;;                 fmtln!(
;;                     isle,
;;                     "(decl pure {from_name}_unwrap_into_{to_name} ({from_name}) {to_name})"
;;                 );
;;                 fmtln!(
;;                     isle,
;;                     "(extern constructor {from_name}_unwrap_into_{to_name} {from_name}_unwrap_into_{to_name})"
;;                 );
;;                 fmtln!(rust, "#[inline]");
;;                 fmtln!(
;;                     rust,
;;                     "fn {from_name}_unwrap_into_{to_name}(&mut self, x: {from_name}) -> {to_name} {{"
;;                 );
;;                 rust.indent(|rust| {
;;                     fmtln!(rust, "{to_name}::try_from(x).unwrap()");
;;                 });
;;                 fmtln!(rust, "}}");
;;             }
;;
;;             // Truncating constructor.
;;             if lossy && from.signed == to.signed {
;;                 fmtln!(
;;                     isle,
;;                     "(decl pure {from_name}_truncate_into_{to_name} ({from_name}) {to_name})"
;;                 );
;;                 fmtln!(
;;                     isle,
;;                     "(extern constructor {from_name}_truncate_into_{to_name} {from_name}_truncate_into_{to_name})"
;;                 );
;;                 fmtln!(rust, "#[inline]");
;;                 fmtln!(
;;                     rust,
;;                     "fn {from_name}_truncate_into_{to_name}(&mut self, x: {from_name}) -> {to_name} {{"
;;                 );
;;                 rust.indent(|rust| {
;;                     fmtln!(rust, "x as {to_name}");
;;                 });
;;                 fmtln!(rust, "}}");
;;             }
;;
;;             // Signed-to-unsigned reinterpreting constructor.
;;             if from.byte_width == to.byte_width {
;;                 debug_assert_ne!(from.signed, to.signed);
;;                 let cast_name = if to.signed {
;;                     "cast_signed"
;;                 } else {
;;                     "cast_unsigned"
;;                 };
;;                 fmtln!(
;;                     isle,
;;                     "(decl pure {from_name}_{cast_name} ({from_name}) {to_name})"
;;                 );
;;                 fmtln!(
;;                     isle,
;;                     "(extern constructor {from_name}_{cast_name} {from_name}_{cast_name})"
;;                 );
;;                 fmtln!(rust, "#[inline]");
;;                 fmtln!(
;;                     rust,
;;                     "fn {from_name}_{cast_name}(&mut self, x: {from_name}) -> {to_name} {{"
;;                 );
;;                 rust.indent(|rust| {
;;                     // TODO: Once our MSRV is >= 1.87, we should use
;;                     // `x.cast_[un]signed()` here.
;;                     fmtln!(rust, "x as {to_name}");
;;                 });
;;                 fmtln!(rust, "}}");
;;             }
;;
;;             // Extractor.
;;             fmtln!(
;;                 isle,
;;                 "(decl pure {to_name}_from_{from_name} ({to_name}) {from_name})"
;;             );
;;             fmtln!(
;;                 isle,
;;                 "(extern extractor {to_name}_from_{from_name} {from_name}_from_{to_name})"
;;             );
;;             fmtln!(rust, "#[inline]");
;;             fmtln!(
;;                 rust,
;;                 "fn {from_name}_from_{to_name}(&mut self, x: {from_name}) -> Option<{to_name}> {{"
;;             );
;;             rust.indent(|rust| {
;;                 if lossy {
;;                     fmtln!(rust, "x.try_into().ok()");
;;                 } else {
;;                     fmtln!(rust, "Some(x.into())");
;;                 }
;;             });
;;             fmtln!(rust, "}}");
;;
;;             isle.empty_line();
;;             rust.empty_line();
;;         }
;;     }
(defmacro define-numeric-conversions ()
  "Conversions between every pair of numeric types, named as in gen_isle.rs."
  (let (forms)
    (loop for (from fsigned fbits) in +numeric-types+ do
      (loop for (to tsigned tbits) in +numeric-types+
            unless (eq from to) do
              (let ((lossy (cond ((< fbits tbits) (and fsigned (not tsigned)))
                                 (t t))))
                (if lossy
                    (progn
                      (push `(defun ,(numeric-fn-name from "try-into" to) (x)
                               (checked x ,tsigned ,tbits))
                            forms)
                      (push `(defun ,(numeric-fn-name from "unwrap-into" to) (x)
                               (unwrap-or-panic (checked x ,tsigned ,tbits)
                                                ,(format nil "~a -> ~a conversion failed: ~~a" from to) x))
                            forms)
                      (when (eq fsigned tsigned)
                        (push `(defun ,(numeric-fn-name from "truncate-into" to) (x)
                                 (wrap-to x ,tsigned ,tbits))
                              forms)))
                    (push `(defun ,(numeric-fn-name from "into" to) (x) x) forms))
                (when (= fbits tbits)
                  (push `(defun ,(numeric-fn-name from (if tsigned "cast-signed" "cast-unsigned")) (x)
                           (wrap-to x ,tsigned ,tbits))
                        forms))
                ;; Extractor `{to}_from_{from}`: matches a FROM value that is
                ;; representable as TO, yielding it.
                (push `(defun ,(numeric-fn-name "match" to "from" from) (x)
                         (checked x ,tsigned ,tbits))
                      forms))))
    `(progn ,@(nreverse forms))))

(define-numeric-ops i8)
(define-numeric-ops u8)
(define-numeric-ops i16)
(define-numeric-ops u16)
(define-numeric-ops i32)
(define-numeric-ops u32)
(define-numeric-ops i64)
(define-numeric-ops u64)
(define-numeric-ops i128)
(define-numeric-ops u128)
(define-numeric-conversions)


;;;; Lisp ports of the hand-written Rust externs used by the opts rules.
;;;;
;;;; Sources: cranelift/codegen/src/isle_prelude.rs, cranelift/codegen/src/opts.rs,
;;;; cranelift/codegen/src/ir/{types,immediates,condcodes}.rs and
;;;; cranelift/codegen/src/opts/div_const.rs.
;;;;
;;;; Each definition ported from Rust is preceded by the Rust code it ports,
;;;; with its file, line numbers and a GitHub link, all from wasmtime commit
;;;; 209d6c4d2963eed81edc839878cddb0a9dc15880. Definitions without such a
;;;; comment (PARSE-TYPE, IMM-SIGNED, ...) are Lisp-side plumbing for the
;;;; representation and have no Rust counterpart.
;;;;
;;;; Naming: an ISLE constructor `foo_bar` is the function FOO-BAR. An ISLE
;;;; extractor `foo_bar` is MATCH-FOO-BAR; it returns its outputs as multiple
;;;; values, with a NIL primary value meaning the extractor does not match.
;;;; Partial constructors return NIL for Rust's None.

;;; CLIF types
;;;
;;; Types are symbols named as in CLIF text: i8 ... i128, f16 ... f128, and
;;; vectors <lane>x<count> such as i32x4. Dynamic vector types are not modeled.

(defun parse-type (ty)
  "Return (values lane-kind lane-bits lane-count) for type symbol TY."
  (let* ((name (string-downcase (symbol-name ty)))
         (x (position #\x name))
         (lane (subseq name 0 x))
         (count (if x (parse-integer name :start (1+ x)) 1))
         (kind (char lane 0))
         (bits (parse-integer lane :start 1)))
    (unless (and (member kind '(#\i #\f))
                 (member bits (if (char= kind #\i) '(8 16 32 64 128) '(16 32 64 128))))
      (error "Not a CLIF type: ~a" ty))
    (values (if (char= kind #\i) :int :float) bits count)))

(defun make-type (kind lane-bits count)
  (intern (string-upcase (format nil "~a~d~@[x~d~]" (if (eq kind :int) "i" "f")
                                 lane-bits (and (> count 1) count)))
          '#:ggs-benchmark/cranelift))

;; Intern every CLIF type name now. Terms read from conspack files (the
;; ggs-benchmark instances) only get interned symbols for names that already
;; exist; any other name is a fresh uninterned symbol, which would never be EQ
;; to the type MAKE-TYPE computes.
(loop for (kind lanes) in '((:int (8 16 32 64 128)) (:float (16 32 64 128)))
      do (dolist (bits lanes)
           (loop for count = 1 then (* 2 count)
                 while (<= (* bits count) 2048)
                 do (make-type kind bits count))))

;; Rust: cranelift/codegen/src/ir/types.rs, line 68-77
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/types.rs#L68-L77
;;
;;     pub fn lane_bits(self) -> u32 {
;;         match self.lane_type() {
;;             I8 => 8,
;;             I16 | F16 => 16,
;;             I32 | F32 => 32,
;;             I64 | F64 => 64,
;;             I128 | F128 => 128,
;;             _ => 0,
;;         }
;;     }
(defun ty-lane-bits (ty) (nth-value 1 (parse-type ty)))

;; Rust: cranelift/codegen/src/ir/types.rs, line 275-281
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/types.rs#L275-L281
;;
;;     pub fn lane_count(self) -> u32 {
;;         if self.is_dynamic_vector() {
;;             0
;;         } else {
;;             1 << self.log2_lane_count()
;;         }
;;     }
(defun ty-lane-count (ty) (nth-value 2 (parse-type ty)))

;; Rust: cranelift/codegen/src/ir/types.rs, line 284-290
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/types.rs#L284-L290
;;
;;     pub fn bits(self) -> u32 {
;;         if self.is_dynamic_vector() {
;;             0
;;         } else {
;;             self.lane_bits() * self.lane_count()
;;         }
;;     }
(defun ty-bits* (ty)
  (multiple-value-bind (kind bits count) (parse-type ty)
    (declare (ignore kind))
    (* bits count)))

;; Rust: cranelift/codegen/src/ir/types.rs, line 221-223
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/types.rs#L221-L223
;;
;;     pub fn is_vector(self) -> bool {
;;         self.0 >= constants::VECTOR_BASE && !self.is_dynamic_vector()
;;     }
(defun ty-vector-p (ty) (> (ty-lane-count ty) 1))

;; Rust: cranelift/codegen/src/ir/types.rs, line 231-236
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/types.rs#L231-L236
;;
;;     pub fn is_int(self) -> bool {
;;         match self {
;;             I8 | I16 | I32 | I64 | I128 => true,
;;             _ => false,
;;         }
;;     }
(defun ty-is-int (ty) (and (eq (parse-type ty) :int) (not (ty-vector-p ty))))

;; Rust: cranelift/codegen/src/ir/types.rs, line 239-244
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/types.rs#L239-L244
;;
;;     pub fn is_float(self) -> bool {
;;         match self {
;;             F16 | F32 | F64 | F128 => true,
;;             _ => false,
;;         }
;;     }
(defun ty-is-float (ty) (and (eq (parse-type ty) :float) (not (ty-vector-p ty))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 788-790
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L788-L790
;;
;;     fn lane_type(&mut self, ty: Type) -> Type {
;;         ty.lane_type()
;;     }
;;
;; Rust: cranelift/codegen/src/ir/types.rs, line 40-46
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/types.rs#L40-L46
;;
;;     pub fn lane_type(self) -> Self {
;;         if self.0 < constants::VECTOR_BASE {
;;             self
;;         } else {
;;             Self(constants::LANE_BASE | (self.0 & 0x0f))
;;         }
;;     }
(defun lane-type (ty)
  (multiple-value-bind (kind bits) (parse-type ty)
    (make-type kind bits 1)))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 345-348
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L345-L348
;;
;;     fn ty_bits(&mut self, ty: Type) -> u8 {
;;         use core::convert::TryInto;
;;         ty.bits().try_into().unwrap()
;;     }
(defun ty-bits (ty)
  "ISLE `ty_bits` returns a u8, so it panics on wider types."
  (let ((bits (ty-bits* ty)))
    (if (< bits 256) bits (error "ty_bits: ~a does not fit in u8" ty))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 356-358
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L356-L358
;;
;;     fn ty_bits_u64(&mut self, ty: Type) -> u64 {
;;         ty.bits() as u64
;;     }
(defun ty-bits-u64 (ty) (ty-bits* ty))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 366-373
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L366-L373
;;
;;     fn ty_mask(&mut self, ty: Type) -> u64 {
;;         let ty_bits = ty.bits();
;;         debug_assert_ne!(ty_bits, 0);
;;         let shift = 64_u64
;;             .checked_sub(ty_bits.into())
;;             .expect("unimplemented for > 64 bits");
;;         u64::MAX >> shift
;;     }
(defun ty-shift (ty)
  (let ((bits (ty-bits* ty)))
    (when (> bits 64) (error "unimplemented for > 64 bits: ~a" ty))
    (- 64 bits)))
(defun ty-mask (ty) (ash (1- (ash 1 64)) (- (ty-shift ty))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 396-398
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L396-L398
;;
;;     fn ty_umax(&mut self, ty: Type) -> u64 {
;;         self.ty_mask(ty)
;;     }
(defun ty-umax (ty) (ty-mask ty))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 411-418
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L411-L418
;;
;;     fn ty_smax(&mut self, ty: Type) -> u64 {
;;         let ty_bits = ty.bits();
;;         debug_assert_ne!(ty_bits, 0);
;;         let shift = 64_u64
;;             .checked_sub(ty_bits.into())
;;             .expect("unimplemented for > 64 bits");
;;         (i64::MAX as u64) >> shift
;;     }
(defun ty-smax (ty) (ash (1- (ash 1 63)) (- (ty-shift ty))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 401-408
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L401-L408
;;
;;     fn ty_smin(&mut self, ty: Type) -> u64 {
;;         let ty_bits = ty.bits();
;;         debug_assert_ne!(ty_bits, 0);
;;         let shift = 64_u64
;;             .checked_sub(ty_bits.into())
;;             .expect("unimplemented for > 64 bits");
;;         (i64::MIN as u64) >> shift
;;     }
(defun ty-smin (ty) (ash (ash 1 63) (- (ty-shift ty))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 807-809
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L807-L809
;;
;;     fn ty_equal(&mut self, lhs: Type, rhs: Type) -> bool {
;;         lhs == rhs
;;     }
(defun ty-equal (a b) (eq a b))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 802-804
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L802-L804
;;
;;     fn ty_half_width(&mut self, ty: Type) -> Option<Type> {
;;         ty.half_width()
;;     }
;;
;; Rust: cranelift/codegen/src/ir/types.rs, line 173-184
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/types.rs#L173-L184
;;
;;     pub fn half_width(self) -> Option<Self> {
;;         Some(self.replace_lanes(match self.lane_type() {
;;             I16 => I8,
;;             I32 => I16,
;;             I64 => I32,
;;             I128 => I64,
;;             F32 => F16,
;;             F64 => F32,
;;             F128 => F64,
;;             _ => return None,
;;         }))
;;     }
(defun ty-half-width (ty)
  (multiple-value-bind (kind bits count) (parse-type ty)
    (when (if (eq kind :int) (> bits 8) (> bits 16))
      (make-type kind (/ bits 2) count))))

;;; Result types that Cranelift derives from an instruction's controlling type
;;; variable (the result operand constraints in opcodes.rs). The CLIF-TYPE analysis applies them.

;; Rust: cranelift/codegen/src/ir/types.rs, line 135-158
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/types.rs#L135-L158
;;
;;     pub fn as_truthy_pedantic(self) -> Self {
;;         // Replace the low 4 bits with the boolean version, preserve the high 4 bits.
;;         self.replace_lanes(match self.lane_type() {
;;             I8 => I8,
;;             I16 | F16 => I16,
;;             I32 | F32 => I32,
;;             I64 | F64 => I64,
;;             I128 | F128 => I128,
;;             _ => I8,
;;         })
;;     }
;;
;;     pub fn as_truthy(self) -> Self {
;;         if !self.is_vector() {
;;             I8
;;         } else {
;;             self.as_truthy_pedantic()
;;         }
;;     }
(defun ty-as-truthy (ty)
  (multiple-value-bind (kind bits count) (parse-type ty)
    (declare (ignore kind))
    (if (> count 1) (make-type :int bits count) 'i8)))

;; Rust: cranelift/codegen/src/ir/types.rs, line 188-200
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/types.rs#L188-L200
;;
;;     pub fn double_width(self) -> Option<Self> {
;;         Some(self.replace_lanes(match self.lane_type() {
;;             I8 => I16,
;;             I16 => I32,
;;             I32 => I64,
;;             I64 => I128,
;;             F16 => F32,
;;             F32 => F64,
;;             F64 => F128,
;;             _ => return None,
;;         }))
;;     }
(defun ty-double-width (ty)
  (multiple-value-bind (kind bits count) (parse-type ty)
    (when (< bits 128)
      (make-type kind (* bits 2) count))))

;; Rust: cranelift/codegen/src/ir/types.rs, line 358-366
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/types.rs#L358-L366
;;
;;     pub fn split_lanes(self) -> Option<Self> {
;;         match self.half_width() {
;;             Some(half_width) => half_width.by(2),
;;             None => None,
;;         }
;;     }
(defun ty-split-lanes (ty)
  (let ((half (ty-half-width ty)))
    (when half
      (multiple-value-bind (kind bits count) (parse-type half)
        (when (<= (* count 2) 256)
          (make-type kind bits (* count 2)))))))

;; Rust: cranelift/codegen/src/ir/types.rs, line 368-383
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/types.rs#L368-L383
;;
;;     pub fn merge_lanes(self) -> Option<Self> {
;;         match self.double_width() {
;;             Some(double_width) => {
;;                 if double_width.is_vector() && !double_width.is_dynamic_vector() {
;;                     Some(Self(double_width.0 - 0x10))
;;                 } else {
;;                     None
;;                 }
;;             }
;;             None => None,
;;         }
;;     }
(defun ty-merge-lanes (ty)
  (let ((double (ty-double-width ty)))
    (when double
      (multiple-value-bind (kind bits count) (parse-type double)
        (when (> count 1)
          (make-type kind bits (/ count 2)))))))

;; Rust: cranelift/codegen/src/ir/types.rs `dynamic_to_vector`. Dynamic vector
;; types are not represented here (no Wasm function produces them), so there
;; is no type to derive.
(defun ty-dynamic-to-vector (ty)
  (declare (ignore ty))
  nil)

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 584-590
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L584-L590
;;
;;     fn ty_vector_not_float(&mut self, ty: Type) -> Option<Type> {
;;         if ty.is_vector() && !ty.lane_type().is_float() {
;;             Some(ty)
;;         } else {
;;             None
;;         }
;;     }
(defun ty-vector-not-float (ty)
  (and (ty-vector-p ty) (not (eq (parse-type ty) :float)) ty))

;;; Type extractors

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 420-426
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L420-L426
;;
;;     fn fits_in_16(&mut self, ty: Type) -> Option<Type> {
;;         if ty.bits() <= 16 && !ty.is_dynamic_vector() {
;;             Some(ty)
;;         } else {
;;             None
;;         }
;;     }
(defun match-fits-in-16 (ty) (and (<= (ty-bits* ty) 16) ty))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 449-455
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L449-L455
;;
;;     fn fits_in_64(&mut self, ty: Type) -> Option<Type> {
;;         if ty.bits() <= 64 && !ty.is_dynamic_vector() {
;;             Some(ty)
;;         } else {
;;             None
;;         }
;;     }
(defun match-fits-in-64 (ty) (and (<= (ty-bits* ty) 64) ty))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 543-545
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L543-L545
;;
;;     fn ty_int(&mut self, ty: Type) -> Option<Type> {
;;         ty.is_int().then(|| ty)
;;     }
(defun match-ty-int (ty) (and (ty-is-int ty) ty))

;; Rust: cranelift/codegen/src/opts.rs, line 213-215
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L213-L215
;;
;;     fn ty_vector(&mut self, ty: Type) -> Option<Type> {
;;         ty.is_vector().then_some(ty)
;;     }
(defun match-ty-vector (ty) (and (ty-vector-p ty) ty))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 611-617
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L611-L617
;;
;;     fn ty_vec128(&mut self, ty: Type) -> Option<Type> {
;;         if ty.is_vector() && ty.bits() == 128 {
;;             Some(ty)
;;         } else {
;;             None
;;         }
;;     }
(defun match-ty-vec128 (ty) (and (ty-vector-p ty) (= (ty-bits* ty) 128) ty))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 647-653
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L647-L653
;;
;;     fn ty_vec128_int(&mut self, ty: Type) -> Option<Type> {
;;         if ty.is_vector() && ty.bits() == 128 && ty.lane_type().is_int() {
;;             Some(ty)
;;         } else {
;;             None
;;         }
;;     }
(defun match-ty-vec128-int (ty)
  (and (match-ty-vec128 ty) (eq (parse-type ty) :int) ty))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 548-554
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L548-L554
;;
;;     fn ty_int_vec128(&mut self, ty: Type) -> Option<Type> {
;;         if ty.is_int() || (ty.is_vector() && ty.bits() == 128 && ty.lane_type().is_int()) {
;;             Some(ty)
;;         } else {
;;             None
;;         }
;;     }
(defun match-ty-int-vec128 (ty)
  (and (or (ty-is-int ty) (match-ty-vec128-int ty)) ty))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 467-469
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L467-L469
;;
;;     fn ty_int_ref_scalar_64_extract(&mut self, ty: Type) -> Option<Type> {
;;         self.ty_int_ref_scalar_64(ty)
;;     }
(defun match-ty-int-ref-scalar-64-extract (ty)
  ;; Reference types no longer exist in CLIF, so this is "scalar int <= 64".
  (and (<= (ty-bits* ty) 64) (not (ty-is-float ty)) (not (ty-vector-p ty)) ty))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 685-691
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L685-L691
;;
;;     fn multi_lane(&mut self, ty: Type) -> Option<(u32, u32)> {
;;         if ty.lane_count() > 1 {
;;             Some((ty.lane_bits(), ty.lane_count()))
;;         } else {
;;             None
;;         }
;;     }
(defun match-multi-lane (ty)
  (when (> (ty-lane-count ty) 1)
    (values (ty-lane-bits ty) (ty-lane-count ty))))

;;; Integer condition codes, as CLIF text names.

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 899-901
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L899-L901
;;
;;     fn intcc_complement(&mut self, cc: &IntCC) -> IntCC {
;;         cc.complement()
;;     }
;;
;; Rust: cranelift/codegen/src/ir/condcodes.rs, line 61-75
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/condcodes.rs#L61-L75
;;
;;     fn complement(self) -> Self {
;;         use self::IntCC::*;
;;         match self {
;;             Equal => NotEqual,
;;             NotEqual => Equal,
;;             SignedLessThan => SignedGreaterThanOrEqual,
;;             SignedGreaterThanOrEqual => SignedLessThan,
;;             SignedGreaterThan => SignedLessThanOrEqual,
;;             SignedLessThanOrEqual => SignedGreaterThan,
;;             UnsignedLessThan => UnsignedGreaterThanOrEqual,
;;             UnsignedGreaterThanOrEqual => UnsignedLessThan,
;;             UnsignedGreaterThan => UnsignedLessThanOrEqual,
;;             UnsignedLessThanOrEqual => UnsignedGreaterThan,
;;         }
;;     }
(defun intcc-complement (cc)
  (ecase cc
    (eq 'ne) (ne 'eq) (slt 'sge) (sge 'slt) (sgt 'sle) (sle 'sgt)
    (ult 'uge) (uge 'ult) (ugt 'ule) (ule 'ugt)))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 894-896
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L894-L896
;;
;;     fn intcc_swap_args(&mut self, cc: &IntCC) -> IntCC {
;;         cc.swap_args()
;;     }
;;
;; Rust: cranelift/codegen/src/ir/condcodes.rs, line 77-91
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/condcodes.rs#L77-L91
;;
;;     fn swap_args(self) -> Self {
;;         use self::IntCC::*;
;;         match self {
;;             Equal => Equal,
;;             NotEqual => NotEqual,
;;             SignedGreaterThan => SignedLessThan,
;;             SignedGreaterThanOrEqual => SignedLessThanOrEqual,
;;             SignedLessThan => SignedGreaterThan,
;;             SignedLessThanOrEqual => SignedGreaterThanOrEqual,
;;             UnsignedGreaterThan => UnsignedLessThan,
;;             UnsignedGreaterThanOrEqual => UnsignedLessThanOrEqual,
;;             UnsignedLessThan => UnsignedGreaterThan,
;;             UnsignedLessThanOrEqual => UnsignedGreaterThanOrEqual,
;;         }
;;     }
(defun intcc-swap-args (cc)
  (ecase cc
    (eq 'eq) (ne 'ne) (slt 'sgt) (sgt 'slt) (sge 'sle) (sle 'sge)
    (ult 'ugt) (ugt 'ult) (uge 'ule) (ule 'uge)))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 862-875
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L862-L875
;;
;;     fn signed_cond_code(&mut self, cc: &IntCC) -> Option<IntCC> {
;;         match cc {
;;             IntCC::Equal
;;             | IntCC::UnsignedGreaterThanOrEqual
;;             | IntCC::UnsignedGreaterThan
;;             | IntCC::UnsignedLessThanOrEqual
;;             | IntCC::UnsignedLessThan
;;             | IntCC::NotEqual => None,
;;             IntCC::SignedGreaterThanOrEqual
;;             | IntCC::SignedGreaterThan
;;             | IntCC::SignedLessThanOrEqual
;;             | IntCC::SignedLessThan => Some(*cc),
;;         }
;;     }
(defun signed-cond-code (cc)
  (and (member cc '(sge sgt sle slt)) cc))

;;; Imm64
;;;
;;; An Imm64 leaf is the immediate's bits as an unsigned 64-bit integer. CLIF's
;;; verifier requires iconst immediates to be zero-extended to the type width,
;;; so for iconst this is also the value masked to the type.

(defun imm-signed (x) (wrap-to x t 64))
(defun imm-unsigned (x) (wrap-to x nil 64))

;; Rust: cranelift/codegen/src/ir/immediates.rs, line 95-109
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/immediates.rs#L95-L109
;;
;;     pub fn sign_extend_from_width(&self, bit_width: u32) -> Self {
;;         debug_assert!(
;;             bit_width.is_power_of_two(),
;;             "{bit_width} is not a power of two"
;;         );
;;
;;         if bit_width >= 64 {
;;             return *self;
;;         }
;;
;;         let bit_width = i64::from(bit_width);
;;         let delta = 64 - bit_width;
;;         let sign_extended = (self.0 << delta) >> delta;
;;         Imm64(sign_extended)
;;     }
(defun sign-extend-from-width (x width)
  (if (>= width 64) (imm-unsigned x) (imm-unsigned (wrap-to x t width))))

;; Rust: cranelift/codegen/src/ir/immediates.rs, line 79-90
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/immediates.rs#L79-L90
;;
;;     pub(crate) fn mask_to_width(&self, bit_width: u32) -> Self {
;;         debug_assert!(bit_width.is_power_of_two());
;;
;;         if bit_width >= 64 {
;;             return *self;
;;         }
;;
;;         let bit_width = i64::from(bit_width);
;;         let mask = (1 << bit_width) - 1;
;;         let masked = self.0 & mask;
;;         Imm64(masked)
;;     }
(defun mask-to-width (x width)
  (if (>= width 64) (imm-unsigned x) (ldb (byte width 0) x)))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 773-775
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L773-L775
;;
;;     fn imm64(&mut self, x: u64) -> Imm64 {
;;         Imm64::new(x as i64)
;;     }
(defun imm64 (x) (imm-unsigned x))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 664-666
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L664-L666
;;
;;     fn u64_from_imm64(&mut self, imm: Imm64) -> u64 {
;;         imm.bits() as u64
;;     }
(defun match-u64-from-imm64 (imm) imm)

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 778-780
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L778-L780
;;
;;     fn imm64_masked(&mut self, ty: Type, x: u64) -> Imm64 {
;;         Imm64::new((x & self.ty_mask(ty)) as i64)
;;     }
(defun imm64-masked (ty x) (logand x (ty-mask ty)))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 319-321
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L319-L321
;;
;;     fn u64_uextend_imm64(&mut self, ty: Type, x: Imm64) -> u64 {
;;         (x.bits() as u64) & self.ty_mask(ty)
;;     }
(defun u64-uextend-imm64 (ty x) (logand x (ty-mask ty)))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 314-316
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L314-L316
;;
;;     fn i64_sextend_imm64(&mut self, ty: Type, x: Imm64) -> i64 {
;;         x.sign_extend_from_width(ty.bits()).bits()
;;     }
(defun i64-sextend-imm64 (ty x) (imm-signed (sign-extend-from-width x (ty-bits* ty))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 308-311
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L308-L311
;;
;;     fn i64_sextend_u64(&mut self, ty: Type, x: u64) -> i64 {
;;         let shift_amt = core::cmp::max(0, 64 - ty.bits());
;;         ((x as i64) << shift_amt) >> shift_amt
;;     }
(defun i64-sextend-u64 (ty x)
  (let ((shift (max 0 (- 64 (ty-bits* ty)))))
    (ash (wrap-to (ash x shift) t 64) (- shift))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 115-118
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L115-L118
;;
;;     fn imm64_add(&mut self, ty: Type, x: Imm64, y: Imm64) -> Imm64 {
;;         let ty_mask = self.ty_mask(ty) as i64;
;;         Imm64::new(x.bits().wrapping_add(y.bits()) & ty_mask)
;;     }
;;
;; Rust: cranelift/codegen/src/isle_prelude.rs, line 121-124
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L121-L124
;;
;;     fn imm64_sub(&mut self, ty: Type, x: Imm64, y: Imm64) -> Imm64 {
;;         let ty_mask = self.ty_mask(ty) as i64;
;;         Imm64::new(x.bits().wrapping_sub(y.bits()) & ty_mask)
;;     }
;;
;; Rust: cranelift/codegen/src/isle_prelude.rs, line 127-130
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L127-L130
;;
;;     fn imm64_mul(&mut self, ty: Type, x: Imm64, y: Imm64) -> Imm64 {
;;         let ty_mask = self.ty_mask(ty) as i64;
;;         Imm64::new(x.bits().wrapping_mul(y.bits()) & ty_mask)
;;     }
;;
;; Rust: cranelift/codegen/src/isle_prelude.rs, line 133-136
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L133-L136
;;
;;     fn imm64_and(&mut self, ty: Type, x: Imm64, y: Imm64) -> Imm64 {
;;         let ty_mask = self.ty_mask(ty) as i64;
;;         Imm64::new((x.bits() & y.bits()) & ty_mask)
;;     }
;;
;; Rust: cranelift/codegen/src/isle_prelude.rs, line 139-142
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L139-L142
;;
;;     fn imm64_or(&mut self, ty: Type, x: Imm64, y: Imm64) -> Imm64 {
;;         let ty_mask = self.ty_mask(ty) as i64;
;;         Imm64::new((x.bits() | y.bits()) & ty_mask)
;;     }
;;
;; Rust: cranelift/codegen/src/isle_prelude.rs, line 145-148
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L145-L148
;;
;;     fn imm64_xor(&mut self, ty: Type, x: Imm64, y: Imm64) -> Imm64 {
;;         let ty_mask = self.ty_mask(ty) as i64;
;;         Imm64::new((x.bits() ^ y.bits()) & ty_mask)
;;     }
(macrolet ((define-masked-binop (name op)
             `(defun ,name (ty x y) (logand (,op x y) (ty-mask ty)))))
  (define-masked-binop imm64-add +)
  (define-masked-binop imm64-sub -)
  (define-masked-binop imm64-mul *)
  (define-masked-binop imm64-and logand)
  (define-masked-binop imm64-or logior)
  (define-masked-binop imm64-xor logxor))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 157-160
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L157-L160
;;
;;     fn imm64_neg(&mut self, ty: Type, x: Imm64) -> Imm64 {
;;         let ty_mask = self.ty_mask(ty) as i64;
;;         Imm64::new(x.bits().wrapping_neg() & ty_mask)
;;     }
(defun imm64-neg (ty x) (logand (- x) (ty-mask ty)))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 151-154
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L151-L154
;;
;;     fn imm64_not(&mut self, ty: Type, x: Imm64) -> Imm64 {
;;         let ty_mask = self.ty_mask(ty) as i64;
;;         Imm64::new((!x.bits()) & ty_mask)
;;     }
(defun imm64-not (ty x) (logand (lognot x) (ty-mask ty)))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 223-231
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L223-L231
;;
;;     fn imm64_shl(&mut self, ty: Type, x: Imm64, y: Imm64) -> Imm64 {
;;         // Mask off any excess shift bits.
;;         let shift_mask = (ty.bits() - 1) as u64;
;;         let y = (y.bits() as u64) & shift_mask;
;;
;;         // Mask the result to `ty` bits.
;;         let ty_mask = self.ty_mask(ty) as i64;
;;         Imm64::new((x.bits() << y) & ty_mask)
;;     }
(defun imm64-shl (ty x y)
  (let ((y (logand y (1- (ty-bits* ty)))))
    (logand (ash x y) (ty-mask ty))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 234-244
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L234-L244
;;
;;     fn imm64_ushr(&mut self, ty: Type, x: Imm64, y: Imm64) -> Imm64 {
;;         let ty_mask = self.ty_mask(ty);
;;         let x = (x.bits() as u64) & ty_mask;
;;
;;         // Mask off any excess shift bits.
;;         let shift_mask = (ty.bits() - 1) as u64;
;;         let y = (y.bits() as u64) & shift_mask;
;;
;;         // NB: No need to mask off high bits because they are already zero.
;;         Imm64::new((x >> y) as i64)
;;     }
(defun imm64-ushr (ty x y)
  (let ((y (logand y (1- (ty-bits* ty)))))
    (ash (logand x (ty-mask ty)) (- y))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 247-259
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L247-L259
;;
;;     fn imm64_sshr(&mut self, ty: Type, x: Imm64, y: Imm64) -> Imm64 {
;;         // Sign extend `x` from `ty.bits()`-width to the full 64 bits.
;;         let shift = u32::checked_sub(64, ty.bits()).unwrap_or(0);
;;         let x = (x.bits() << shift) >> shift;
;;
;;         // Mask off any excess shift bits.
;;         let shift_mask = (ty.bits() - 1) as i64;
;;         let y = y.bits() & shift_mask;
;;
;;         // Mask off sign bits that aren't part of `ty`.
;;         let ty_mask = self.ty_mask(ty) as i64;
;;         Imm64::new((x >> y) & ty_mask)
;;     }
(defun imm64-sshr (ty x y)
  (let* ((bits (ty-bits* ty))
         (sx (wrap-to x t (min bits 64)))
         (y (logand y (1- bits))))
    (logand (ash sx (- y)) (ty-mask ty))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 262-283
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L262-L283
;;
;;     fn imm64_rotl(&mut self, ty: Type, x: Imm64, y: Imm64) -> Imm64 {
;;         let bits = ty.bits();
;;         assert!(bits <= 64);
;;         // This holds for all Cranelift types ({u/i}{8,16,32,64})
;;         debug_assert!(bits.is_power_of_two());
;;
;;         let ty_mask = self.ty_mask(ty);
;;         let x = (x.bits() as u64) & ty_mask;
;;
;;         // Mask off any excess rotate bits so the rotate stays within `ty`.
;;         let shift_mask = bits - 1;
;;         let y = ((y.bits() as u64) & u64::from(shift_mask)) as u32;
;;
;;         // In Rust, x >> 64 or x << 64 panics.
;;         let result = if y == 0 {
;;             x
;;         } else {
;;             (x << y) | (x >> (u32::from(bits) - y))
;;         };
;;
;;         Imm64::new((result & ty_mask) as i64)
;;     }
;;
;; Rust: cranelift/codegen/src/isle_prelude.rs, line 286-305
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L286-L305
;;
;;     fn imm64_rotr(&mut self, ty: Type, x: Imm64, y: Imm64) -> Imm64 {
;;         let bits = ty.bits();
;;         assert!(bits <= 64);
;;         debug_assert!(bits.is_power_of_two());
;;
;;         let ty_mask = self.ty_mask(ty);
;;         let x = (x.bits() as u64) & ty_mask;
;;
;;         // Mask off any excess rotate bits so the rotate stays within `ty`.
;;         let shift_mask = bits - 1;
;;         let y = ((y.bits() as u64) & u64::from(shift_mask)) as u32;
;;
;;         let result = if y == 0 {
;;             x
;;         } else {
;;             (x >> y) | (x << (u32::from(bits) - y))
;;         };
;;
;;         Imm64::new((result & ty_mask) as i64)
;;     }
(defun imm64-rotate (ty x y leftp)
  (let* ((bits (ty-bits* ty))
         (mask (ty-mask ty))
         (x (logand x mask))
         (y (logand y (1- bits))))
    (if (zerop y)
        x
        (logand (if leftp
                    (logior (ash x y) (ash x (- y bits)))
                    (logior (ash x (- y)) (ash x (- bits y))))
                mask))))
(defun imm64-rotl (ty x y) (imm64-rotate ty x y t))
(defun imm64-rotr (ty x y) (imm64-rotate ty x y nil))

(defun imm64-signed-pair (ty x y)
  (let ((width (ty-bits* ty)))
    (assert (<= width 64))
    (values (imm-signed (sign-extend-from-width x width))
            (imm-signed (sign-extend-from-width y width))
            width)))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 55-75
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L55-L75
;;
;;     fn imm64_sdiv(&mut self, ty: Type, x: Imm64, y: Imm64) -> Option<Imm64> {
;;         // Sign extend `x` and `y`.
;;         let type_width = ty.bits();
;;         assert!(type_width <= 64);
;;         let x = x.sign_extend_from_width(type_width).bits();
;;         let y = y.sign_extend_from_width(type_width).bits();
;;         let shift = 64 - type_width;
;;
;;         // NB: We can't rely on `checked_div` to detect `ty::MIN / -1`
;;         // (which overflows and should trap) because we are working with
;;         // `i64` values here, and `i32::MIN != i64::MIN`, for
;;         // example. Therefore, we have to explicitly check for this case
;;         // ourselves.
;;         let min = ((self.ty_smin(ty) as i64) << shift) >> shift;
;;         if x == min && y == -1 {
;;             return None;
;;         }
;;
;;         let result = x.checked_div(y)?;
;;         Some(Imm64::new(result).mask_to_width(type_width))
;;     }
(defun imm64-sdiv (ty x y)
  (multiple-value-bind (x y width) (imm64-signed-pair ty x y)
    (let ((min (wrap-to (ty-smin ty) t width)))
      (unless (or (and (= x min) (= y -1)) (zerop y))
        (mask-to-width (imm-unsigned (truncate x y)) width)))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 89-101
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L89-L101
;;
;;     fn imm64_srem(&mut self, ty: Type, x: Imm64, y: Imm64) -> Option<Imm64> {
;;         // Sign extend `x` and `y`.
;;         let type_width = ty.bits();
;;         assert!(type_width <= 64);
;;         let x = x.sign_extend_from_width(type_width).bits();
;;         let y = y.sign_extend_from_width(type_width).bits();
;;
;;         // iN::min % -1 is defined as 0 in wasm so no need
;;         // to check for it
;;
;;         let result = x.checked_rem(y)?;
;;         Some(Imm64::new(result).mask_to_width(type_width))
;;     }
(defun imm64-srem (ty x y)
  (multiple-value-bind (x y width) (imm64-signed-pair ty x y)
    (let ((r (i64-checked-rem x y)))
      (and r (mask-to-width (imm-unsigned r) width)))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 78-86
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L78-L86
;;
;;     fn imm64_udiv(&mut self, ty: Type, x: Imm64, y: Imm64) -> Option<Imm64> {
;;         let type_width = ty.bits();
;;         assert!(type_width <= 64);
;;         let mask = self.ty_mask(ty);
;;         let x = (x.bits() as u64) & mask;
;;         let y = (y.bits() as u64) & mask;
;;         let result = x.checked_div(y)?;
;;         Some(Imm64::new(result as i64).mask_to_width(type_width))
;;     }
(defun imm64-udiv (ty x y)
  (let ((mask (ty-mask ty)))
    (unless (zerop (logand y mask))
      (values (truncate (logand x mask) (logand y mask))))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 104-112
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L104-L112
;;
;;     fn imm64_urem(&mut self, ty: Type, x: Imm64, y: Imm64) -> Option<Imm64> {
;;         let type_width = ty.bits();
;;         assert!(type_width <= 64);
;;         let mask = self.ty_mask(ty);
;;         let x = (x.bits() as u64) & mask;
;;         let y = (y.bits() as u64) & mask;
;;         let result = x.checked_rem(y)?;
;;         Some(Imm64::new(result as i64).mask_to_width(type_width))
;;     }
(defun imm64-urem (ty x y)
  (let ((mask (ty-mask ty)))
    (unless (zerop (logand y mask))
      (rem (logand x mask) (logand y mask)))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 203-210
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L203-L210
;;
;;     fn imm64_smin(&mut self, ty: Type, x: Imm64, y: Imm64) -> Imm64 {
;;         let type_width = ty.bits();
;;         assert!(type_width <= 64);
;;         let x_s = x.sign_extend_from_width(type_width).bits();
;;         let y_s = y.sign_extend_from_width(type_width).bits();
;;         let selected = if x_s <= y_s { x_s } else { y_s };
;;         Imm64::new(selected).mask_to_width(type_width)
;;     }
(defun imm64-smin (ty x y)
  (multiple-value-bind (x y width) (imm64-signed-pair ty x y)
    (mask-to-width (imm-unsigned (min x y)) width)))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 213-220
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L213-L220
;;
;;     fn imm64_smax(&mut self, ty: Type, x: Imm64, y: Imm64) -> Imm64 {
;;         let type_width = ty.bits();
;;         assert!(type_width <= 64);
;;         let x_s = x.sign_extend_from_width(type_width).bits();
;;         let y_s = y.sign_extend_from_width(type_width).bits();
;;         let selected = if x_s >= y_s { x_s } else { y_s };
;;         Imm64::new(selected).mask_to_width(type_width)
;;     }
(defun imm64-smax (ty x y)
  (multiple-value-bind (x y width) (imm64-signed-pair ty x y)
    (mask-to-width (imm-unsigned (max x y)) width)))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 187-192
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L187-L192
;;
;;     fn imm64_umin(&mut self, ty: Type, x: Imm64, y: Imm64) -> Imm64 {
;;         let ty_mask = self.ty_mask(ty);
;;         let x_u = (x.bits() as u64) & ty_mask;
;;         let y_u = (y.bits() as u64) & ty_mask;
;;         Imm64::new((if x_u <= y_u { x_u } else { y_u }) as i64)
;;     }
(defun imm64-umin (ty x y) (min (logand x (ty-mask ty)) (logand y (ty-mask ty))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 195-200
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L195-L200
;;
;;     fn imm64_umax(&mut self, ty: Type, x: Imm64, y: Imm64) -> Imm64 {
;;         let ty_mask = self.ty_mask(ty);
;;         let x_u = (x.bits() as u64) & ty_mask;
;;         let y_u = (y.bits() as u64) & ty_mask;
;;         Imm64::new((if x_u >= y_u { x_u } else { y_u }) as i64)
;;     }
(defun imm64-umax (ty x y) (max (logand x (ty-mask ty)) (logand y (ty-mask ty))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 31-38
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L31-L38
;;
;;     fn imm64_clz(&mut self, ty: Type, a: Imm64) -> Imm64 {
;;         let bits = ty.bits();
;;         assert!(bits <= 64);
;;         let clz_offset = 64 - bits;
;;         let a_v: u64 = a.bits().cast_unsigned();
;;         let lz = a_v.leading_zeros() - clz_offset;
;;         Imm64::new(i64::from(lz))
;;     }
(defun imm64-clz (ty a)
  (let ((bits (ty-bits* ty)))
    (assert (<= bits 64))
    (- (leading-zeros a 64) (- 64 bits))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 41-52
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L41-L52
;;
;;     fn imm64_ctz(&mut self, ty: Type, a: Imm64) -> Imm64 {
;;         let bits = ty.bits();
;;         assert!(bits <= 64);
;;         let a_v: u64 = a.bits().cast_unsigned();
;;         if a_v == 0 {
;;             // ctz(0) is defined to be the number of bits in the type.
;;             Imm64::new(i64::from(bits))
;;         } else {
;;             let lz = a_v.trailing_zeros();
;;             Imm64::new(i64::from(lz))
;;         }
;;     }
(defun imm64-ctz (ty a)
  (let ((bits (ty-bits* ty)))
    (assert (<= bits 64))
    (if (zerop a) bits (trailing-zeros a 64))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 324-342
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L324-L342
;;
;;     fn imm64_icmp(&mut self, ty: Type, cc: &IntCC, x: Imm64, y: Imm64) -> Imm64 {
;;         let ux = self.u64_uextend_imm64(ty, x);
;;         let uy = self.u64_uextend_imm64(ty, y);
;;         let sx = self.i64_sextend_imm64(ty, x);
;;         let sy = self.i64_sextend_imm64(ty, y);
;;         let result = match cc {
;;             IntCC::Equal => ux == uy,
;;             IntCC::NotEqual => ux != uy,
;;             IntCC::UnsignedGreaterThanOrEqual => ux >= uy,
;;             IntCC::UnsignedGreaterThan => ux > uy,
;;             IntCC::UnsignedLessThanOrEqual => ux <= uy,
;;             IntCC::UnsignedLessThan => ux < uy,
;;             IntCC::SignedGreaterThanOrEqual => sx >= sy,
;;             IntCC::SignedGreaterThan => sx > sy,
;;             IntCC::SignedLessThanOrEqual => sx <= sy,
;;             IntCC::SignedLessThan => sx < sy,
;;         };
;;         Imm64::new(result.into())
;;     }
(defun imm64-icmp (ty cc x y)
  (let ((ux (u64-uextend-imm64 ty x)) (uy (u64-uextend-imm64 ty y))
        (sx (i64-sextend-imm64 ty x)) (sy (i64-sextend-imm64 ty y)))
    (if (ecase cc
          (eq (= ux uy)) (ne (/= ux uy))
          (uge (>= ux uy)) (ugt (> ux uy)) (ule (<= ux uy)) (ult (< ux uy))
          (sge (>= sx sy)) (sgt (> sx sy)) (sle (<= sx sy)) (slt (< sx sy)))
        1 0)))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 669-677
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L669-L677
;;
;;     fn imm64_power_of_two(&mut self, x: Imm64) -> Option<u64> {
;;         let x = i64::from(x);
;;         let x = u64::try_from(x).ok()?;
;;         if x.is_power_of_two() {
;;             Some(x.trailing_zeros().into())
;;         } else {
;;             None
;;         }
;;     }
(defun match-imm64-power-of-two (x)
  (let ((x (imm-signed x)))
    (when (and (plusp x) (zerop (logand x (1- x))))
      (trailing-zeros x 64))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 19-23
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L19-L23
;;
;;     fn checked_add_with_type(&mut self, ty: Type, a: u64, b: u64) -> Option<u64> {
;;         let c = a.checked_add(b)?;
;;         let ty_mask = self.ty_mask(ty);
;;         if (c & !ty_mask) == 0 { Some(c) } else { None }
;;     }
(defun checked-add-with-type (ty a b)
  (let ((c (u64-checked-add a b)))
    (and c (zerop (logand c (lognot (ty-mask ty)))) c)))

;; Rust: cranelift/codegen/src/opts.rs, line 390-392
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L390-L392
;;
;;     fn u64_bswap16(&mut self, n: u64) -> u64 {
;;         (n as u16).swap_bytes() as u64
;;     }
;;
;; Rust: cranelift/codegen/src/opts.rs, line 394-396
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L394-L396
;;
;;     fn u64_bswap32(&mut self, n: u64) -> u64 {
;;         (n as u32).swap_bytes() as u64
;;     }
;;
;; Rust: cranelift/codegen/src/opts.rs, line 398-400
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L398-L400
;;
;;     fn u64_bswap64(&mut self, n: u64) -> u64 {
;;         n.swap_bytes()
;;     }
(defun u64-bswap (n bytes)
  (loop with r = 0
        for i below bytes
        do (setf r (logior (ash r 8) (ldb (byte 8 (* 8 i)) n)))
        finally (return r)))
(defun u64-bswap16 (n) (u64-bswap n 2))
(defun u64-bswap32 (n) (u64-bswap n 4))
(defun u64-bswap64 (n) (u64-bswap n 8))

;;; Constants
;;;
;;; A Constant leaf (vconst, f128const) is the constant's bytes read as a
;;; little-endian unsigned integer; its length is implied by the type.

;; Rust: cranelift/codegen/src/opts.rs, line 204-207
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L204-L207
;;
;;     fn zero_constant(&mut self, ty: Type) -> Constant {
;;         let data = vec![0; ty.bytes() as usize];
;;         self.ctx.func.dfg.constants.insert(data.into())
;;     }
(defun zero-constant (ty) (declare (ignore ty)) 0)

;; Rust: cranelift/codegen/src/opts.rs, line 349-354
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L349-L354
;;
;;     fn splat64(&mut self, val: u64) -> Constant {
;;         let val = u128::from(val);
;;         let val = val | (val << 64);
;;         let imm = V128Imm(val.to_le_bytes());
;;         self.ctx.func.dfg.constants.insert(imm.into())
;;     }
(defun splat64 (val) (logior val (ash val 64)))

;; Rust: cranelift/codegen/src/opts.rs, line 356-359
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L356-L359
;;
;;     fn scalar_to_vector_const64(&mut self, val: u64) -> Constant {
;;         let imm = V128Imm(u128::from(val).to_le_bytes());
;;         self.ctx.func.dfg.constants.insert(imm.into())
;;     }
(defun scalar-to-vector-const64 (val) val)

;; Rust: cranelift/codegen/src/opts.rs, line 406-408
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L406-L408
;;
;;     fn ieee128_constant(&mut self, n: Ieee128) -> Constant {
;;         self.ctx.func.dfg.constants.insert(n.into())
;;     }
(defun ieee128-constant (n) n)

;; Rust: cranelift/codegen/src/opts.rs, line 402-404
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L402-L404
;;
;;     fn ieee128_constant_extractor(&mut self, n: Constant) -> Option<Ieee128> {
;;         self.ctx.func.dfg.constants.get(n).try_into().ok()
;;     }
(defun match-ieee128-constant (c) c)

;;; Floats
;;;
;;; Ieee16/32/64/128 leaves are raw bit patterns. f32 and f64 arithmetic uses
;;; the host's IEEE operations with traps masked; f16 and f128 only need bit-
;;; level operations and comparisons, done exactly on rationals.

(defun float-sign-mask (width) (ash 1 (1- width)))

;; Rust: cranelift/codegen/src/ir/immediates.rs, line 765-771
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/immediates.rs#L765-L771
;;
;;     impl Neg for $name {
;;         type Output = Self;
;;
;;         fn neg(self) -> Self {
;;             Self::with_bits(self.bits() ^ Self::SIGN_MASK)
;;         }
;;     }
(defun float-neg (bits width) (logxor bits (float-sign-mask width)))

;; Rust: cranelift/codegen/src/ir/immediates.rs, line 584-586
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/immediates.rs#L584-L586
;;
;;     pub fn abs(self) -> Self {
;;         Self::with_bits(self.bits() & !Self::SIGN_MASK)
;;     }
(defun float-abs (bits width) (logandc2 bits (float-sign-mask width)))

;; Rust: cranelift/codegen/src/ir/immediates.rs, line 589-591
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/immediates.rs#L589-L591
;;
;;     pub fn copysign(self, sign: Self) -> Self {
;;         Self::with_bits((self.bits() & !Self::SIGN_MASK) | (sign.bits() & Self::SIGN_MASK))
;;     }
(defun float-copysign (a b width)
  (logior (float-abs a width) (logand b (float-sign-mask width))))

(defun float-format (width)
  "(values exponent-bits mantissa-bits) of the IEEE binary format of WIDTH."
  (ecase width (16 (values 5 10)) (32 (values 8 23)) (64 (values 11 52)) (128 (values 15 112))))

(defun decode-float-bits (bits width)
  "Return :NAN, or (values sign magnitude) where magnitude is a rational or :INF."
  (multiple-value-bind (ebits mbits) (float-format width)
    (let* ((sign (if (logbitp (1- width) bits) -1 1))
           (exp (ldb (byte ebits mbits) bits))
           (mant (ldb (byte mbits 0) bits))
           (emax (1- (ash 1 ebits)))
           (bias (1- (ash 1 (1- ebits)))))
      (cond ((and (= exp emax) (plusp mant)) :nan)
            ((= exp emax) (values sign :inf))
            ((zerop exp) (values sign (* mant (expt 2 (- 1 bias mbits)))))
            (t (values sign (* (+ mant (ash 1 mbits)) (expt 2 (- exp bias mbits)))))))))

(defun float-nan-bits-p (bits width) (eq (decode-float-bits bits width) :nan))

(defun float-compare (a b width)
  "-1, 0 or 1 comparing non-NaN floats A and B by value (so -0 = +0)."
  (flet ((key (bits)
           (multiple-value-bind (sign mag) (decode-float-bits bits width)
             (if (eq mag :inf) (* sign (expt 2 20000)) (* sign mag)))))
    (let ((ka (key a)) (kb (key b)))
      (cond ((< ka kb) -1) ((> ka kb) 1) (t 0)))))

(defun float-zero-p (bits width) (zerop (float-abs bits width)))

;; Rust: cranelift/codegen/src/ir/immediates.rs, line 594-609
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/immediates.rs#L594-L609
;;
;;     pub fn minimum(self, other: Self) -> Self {
;;         // FIXME: Replace with Rust float method once it is stabilised.
;;         if self.is_nan() || other.is_nan() {
;;             Self::NAN
;;         } else if self.is_zero() && other.is_zero() {
;;             if self.is_negative() {
;;                 self
;;             } else {
;;                 other
;;             }
;;         } else if self <= other {
;;             self
;;         } else {
;;             other
;;         }
;;     }
;;
;; Rust: cranelift/codegen/src/ir/immediates.rs, line 678-680
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/immediates.rs#L678-L680
;;
;;     pub fn non_nan(self) -> Option<Self> {
;;         Some(self).filter(|f| !f.is_nan())
;;     }
(defun float-minimum (a b width)
  "IEEE 754-2019 minimum, then `non_nan`: NIL if either input is NaN."
  (cond ((or (float-nan-bits-p a width) (float-nan-bits-p b width)) nil)
        ((and (float-zero-p a width) (float-zero-p b width))
         (if (logbitp (1- width) a) a b))
        ((<= (float-compare a b width) 0) a)
        (t b)))

;; Rust: cranelift/codegen/src/ir/immediates.rs, line 612-627
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/immediates.rs#L612-L627
;;
;;     pub fn maximum(self, other: Self) -> Self {
;;         // FIXME: Replace with Rust float method once it is stabilised.
;;         if self.is_nan() || other.is_nan() {
;;             Self::NAN
;;         } else if self.is_zero() && other.is_zero() {
;;             if self.is_positive() {
;;                 self
;;             } else {
;;                 other
;;             }
;;         } else if self >= other {
;;             self
;;         } else {
;;             other
;;         }
;;     }
(defun float-maximum (a b width)
  (cond ((or (float-nan-bits-p a width) (float-nan-bits-p b width)) nil)
        ((and (float-zero-p a width) (float-zero-p b width))
         (if (logbitp (1- width) a) b a))
        ((>= (float-compare a b width) 0) a)
        (t b)))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 1007-1025
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L1007-L1025
;;
;;     fn f16_min(&mut self, a: Ieee16, b: Ieee16) -> Option<Ieee16> {
;;         a.minimum(b).non_nan()
;;     }
;;
;;     fn f16_max(&mut self, a: Ieee16, b: Ieee16) -> Option<Ieee16> {
;;         a.maximum(b).non_nan()
;;     }
;;
;;     fn f16_neg(&mut self, n: Ieee16) -> Ieee16 {
;;         -n
;;     }
;;
;;     fn f16_abs(&mut self, n: Ieee16) -> Ieee16 {
;;         n.abs()
;;     }
;;
;;     fn f16_copysign(&mut self, a: Ieee16, b: Ieee16) -> Ieee16 {
;;         a.copysign(b)
;;     }
;;
;; Rust: cranelift/codegen/src/isle_prelude.rs, line 1063-1081
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L1063-L1081
;;
;; Rust: cranelift/codegen/src/isle_prelude.rs, line 1119-1137
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L1119-L1137
;;
;; Rust: cranelift/codegen/src/isle_prelude.rs, line 1139-1157
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L1139-L1157
(macrolet ((define-bit-float-ops (prefix width)
             (flet ((name (op) (intern (format nil "~a-~a" prefix op) '#:ggs-benchmark/cranelift)))
               `(progn
                  (defun ,(name "NEG") (n) (float-neg n ,width))
                  (defun ,(name "ABS") (n) (float-abs n ,width))
                  (defun ,(name "COPYSIGN") (a b) (float-copysign a b ,width))
                  (defun ,(name "MIN") (a b) (float-minimum a b ,width))
                  (defun ,(name "MAX") (a b) (float-maximum a b ,width))))))
  (define-bit-float-ops "F16" 16)
  (define-bit-float-ops "F32" 32)
  (define-bit-float-ops "F64" 64)
  (define-bit-float-ops "F128" 128))

;; Rust: cranelift/codegen/src/opts.rs, line 209-211
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L209-L211
;;
;;     fn f16_zero(&mut self) -> Ieee16 {
;;         Ieee16::with_bits(0)
;;     }
(defun f16-zero () 0)

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 720-722
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L720-L722
;;
;;     fn u16_from_ieee16(&mut self, val: Ieee16) -> u16 {
;;         val.bits()
;;     }
(defun match-u16-from-ieee16 (bits) bits)

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 724-726
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L724-L726
;;
;;     fn u32_from_ieee32(&mut self, val: Ieee32) -> u32 {
;;         val.bits()
;;     }
(defun match-u32-from-ieee32 (bits) bits)

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 728-730
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L728-L730
;;
;;     fn u64_from_ieee64(&mut self, val: Ieee64) -> u64 {
;;         val.bits()
;;     }
(defun match-u64-from-ieee64 (bits) bits)

(defun bits->float (bits width)
  (ecase width
    (32 (float-features:bits-single-float bits))
    (64 (float-features:bits-double-float bits))))

(defun float->bits (x width)
  (ldb (byte width 0)
       (ecase width
         (32 (float-features:single-float-bits x))
         (64 (float-features:double-float-bits x)))))

;; Rust: cranelift/codegen/src/ir/immediates.rs, line 782-812
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/immediates.rs#L782-L812
;;
;;     impl Add for $name {
;;         type Output = Self;
;;
;;         fn add(self, rhs: Self) -> Self {
;;             Self::with_float(self.$as_float() + rhs.$as_float())
;;         }
;;     }
;;
;;     impl Sub for $name {
;;         type Output = Self;
;;
;;         fn sub(self, rhs: Self) -> Self {
;;             Self::with_float(self.$as_float() - rhs.$as_float())
;;         }
;;     }
;;
;;     impl Mul for $name {
;;         type Output = Self;
;;
;;         fn mul(self, rhs: Self) -> Self {
;;             Self::with_float(self.$as_float() * rhs.$as_float())
;;         }
;;     }
;;
;;     impl Div for $name {
;;         type Output = Self;
;;
;;         fn div(self, rhs: Self) -> Self::Output {
;;             Self::with_float(self.$as_float() / rhs.$as_float())
;;         }
;;     }
(defun host-float-op (fn width &rest bit-args)
  "Apply FN to the floats BIT-ARGS denote; the result's bits, or NIL if it is NaN."
  (float-features:with-float-traps-masked t
    (let ((r (apply fn (mapcar (lambda (b) (bits->float b width)) bit-args))))
      (unless (float-features:float-nan-p r)
        (float->bits r width)))))

(defun float-integral-p (x)
  (or (float-features:float-infinity-p x)
      (float-features:float-nan-p x)
      (>= (abs x) (expt 2 (float-digits x)))))

;; Rust: cranelift/codegen/src/ir/immediates.rs, line 689-707
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/immediates.rs#L689-L707
;;
;;     pub fn ceil(self) -> Self {
;;         Self::with_float(Libm::<$float_ty>::ceil(self.$as_float()))
;;     }
;;
;;     /// Returns the largest integer less than or equal to `self`.
;;     pub fn floor(self) -> Self {
;;         Self::with_float(Libm::<$float_ty>::floor(self.$as_float()))
;;     }
;;
;;     /// Returns the integer part of `self`. This means that non-integer numbers are always truncated towards zero.
;;     pub fn trunc(self) -> Self {
;;         Self::with_float(Libm::<$float_ty>::trunc(self.$as_float()))
;;     }
;;
;;     /// Returns the nearest integer to `self`. Rounds half-way cases to the number
;;     /// with an even least significant digit.
;;     pub fn round_ties_even(self) -> Self {
;;         Self::with_float(Libm::<$float_ty>::roundeven(self.$as_float()))
;;     }
(defun float-round (rounder)
  "A function rounding a float to an integral float with ROUNDER, keeping the
sign of zero results like libm's floor/ceil/trunc/roundeven."
  (lambda (x)
    (if (float-integral-p x)
        x
        (float-sign x (abs (float (funcall rounder x) x))))))

;; Rust: cranelift/codegen/src/ir/immediates.rs, line 684-686
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/ir/immediates.rs#L684-L686
;;
;;     pub fn sqrt(self) -> Self {
;;         Self::with_float(Libm::<$float_ty>::sqrt(self.$as_float()))
;;     }
(defun float-sqrt (x)
  (cond ((float-features:float-nan-p x) x)
        ((zerop x) x)
        ((minusp x) float-features:double-float-nan)
        (t (sqrt x))))

;; Rust: cranelift/codegen/src/isle_prelude.rs, line 1027-1061
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L1027-L1061
;;
;;     fn f32_add(&mut self, lhs: Ieee32, rhs: Ieee32) -> Option<Ieee32> {
;;         (lhs + rhs).non_nan()
;;     }
;;
;;     fn f32_sub(&mut self, lhs: Ieee32, rhs: Ieee32) -> Option<Ieee32> {
;;         (lhs - rhs).non_nan()
;;     }
;;
;;     fn f32_mul(&mut self, lhs: Ieee32, rhs: Ieee32) -> Option<Ieee32> {
;;         (lhs * rhs).non_nan()
;;     }
;;
;;     fn f32_div(&mut self, lhs: Ieee32, rhs: Ieee32) -> Option<Ieee32> {
;;         (lhs / rhs).non_nan()
;;     }
;;
;;     fn f32_sqrt(&mut self, n: Ieee32) -> Option<Ieee32> {
;;         n.sqrt().non_nan()
;;     }
;;
;;     fn f32_ceil(&mut self, n: Ieee32) -> Option<Ieee32> {
;;         n.ceil().non_nan()
;;     }
;;
;;     fn f32_floor(&mut self, n: Ieee32) -> Option<Ieee32> {
;;         n.floor().non_nan()
;;     }
;;
;;     fn f32_trunc(&mut self, n: Ieee32) -> Option<Ieee32> {
;;         n.trunc().non_nan()
;;     }
;;
;;     fn f32_nearest(&mut self, n: Ieee32) -> Option<Ieee32> {
;;         n.round_ties_even().non_nan()
;;     }
;;
;; Rust: cranelift/codegen/src/isle_prelude.rs, line 1083-1117
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/isle_prelude.rs#L1083-L1117
(macrolet ((define-host-float-ops (prefix width)
             (flet ((name (op) (intern (format nil "~a-~a" prefix op) '#:ggs-benchmark/cranelift)))
               `(progn
                  (defun ,(name "ADD") (a b) (host-float-op #'+ ,width a b))
                  (defun ,(name "SUB") (a b) (host-float-op #'- ,width a b))
                  (defun ,(name "MUL") (a b) (host-float-op #'* ,width a b))
                  (defun ,(name "DIV") (a b) (host-float-op #'/ ,width a b))
                  (defun ,(name "SQRT") (n) (host-float-op #'float-sqrt ,width n))
                  (defun ,(name "CEIL") (n) (host-float-op (float-round #'ceiling) ,width n))
                  (defun ,(name "FLOOR") (n) (host-float-op (float-round #'floor) ,width n))
                  (defun ,(name "TRUNC") (n) (host-float-op (float-round #'truncate) ,width n))
                  (defun ,(name "NEAREST") (n) (host-float-op (float-round #'round) ,width n))
                  (defun ,(name "FROM-UINT") (n) (float->bits (int->float n ,width) ,width))
                  (defun ,(name "FROM-SINT") (n) (float->bits (int->float n ,width) ,width))))))
  (define-host-float-ops "F32" 32)
  (define-host-float-ops "F64" 64))

;; Rust: cranelift/codegen/src/opts.rs, line 374-388
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L374-L388
;;
;;     fn f32_from_uint(&mut self, n: u64) -> Ieee32 {
;;         Ieee32::with_float(n as f32)
;;     }
;;
;;     fn f64_from_uint(&mut self, n: u64) -> Ieee64 {
;;         Ieee64::with_float(n as f64)
;;     }
;;
;;     fn f32_from_sint(&mut self, n: i64) -> Ieee32 {
;;         Ieee32::with_float(n as f32)
;;     }
;;
;;     fn f64_from_sint(&mut self, n: i64) -> Ieee64 {
;;         Ieee64::with_float(n as f64)
;;     }
(defun int->float (n width)
  "N rounded to nearest-even, as Rust's `n as f32` / `n as f64`."
  (multiple-value-bind (ebits mbits) (float-format width)
    (declare (ignore ebits))
    (let* ((mag (abs n))
           (len (integer-length mag))
           (excess (max 0 (- len (1+ mbits))))
           (q (ash mag (- excess)))
           (rem (ldb (byte excess 0) mag))
           (half (if (plusp excess) (ash 1 (1- excess)) 0)))
      ;; Round the dropped bits to nearest, ties to even.
      (when (and (plusp excess) (or (> rem half) (and (= rem half) (oddp q))))
        (incf q))
      (let ((r (scale-float (coerce q (if (= width 32) 'single-float 'double-float))
                            excess)))
        (if (minusp n) (- r) r)))))

;;; Control flow
;;;
;;; Blocks, block calls and trap codes are opaque leaves. The facts about the
;;; function's control-flow graph that Cranelift's block_call_block,
;;; just_trap_block and resolve_jump_table_entry look up are part of the term
;;; instead (EMBED-CFG in gen.lisp): a block call whose block only
;;; traps is (trap-block BC TRAPCODE), a jump table is (jump-table DEFAULT
;;; ENTRIES). The rules that use them are in SKELETON.
;;;
;;; Lists of terms are chains (seq X1 (seq X2 ... (seq Xn end))): the blocks
;;; of FUNC, a block's skeleton entries, the values of PARAMS, RESULTS and
;;; ARGS, a jump table's entries and a varargs instruction's value list. No
;;; node then has more arguments than an opcode's operands
;;; (+CLIF-MAX-TERM-ARITY+), which is what the CLIF-COST analysis covers.

;;; Value annotations. Cranelift uses these to steer its own e-graph; as
;;; rewrites they are the identity, so the translator drops them.

;; Rust: cranelift/codegen/src/opts.rs, line 342-347
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L342-L347
;;
;;     fn subsume(&mut self, value: Value) -> Value {
;;         trace!("subsume: {}", value);
;;         self.ctx.subsume_values.insert(value);
;;         self.ctx.stats.subsume += 1;
;;         value
;;     }
(defun subsume (value) value)

;; Rust: cranelift/codegen/src/opts.rs, line 335-340
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L335-L340
;;
;;     fn remat(&mut self, value: Value) -> Value {
;;         trace!("remat: {}", value);
;;         self.ctx.remat_values.insert(value);
;;         self.ctx.stats.remat += 1;
;;         value
;;     }
(defun remat (value) value)

;;; Division by constants (div_const.rs). Results are ISLE enum values,
;;; represented as lists headed by the variant name as a keyword.

;; Rust: cranelift/codegen/src/opts/div_const.rs, line 41-85
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts/div_const.rs#L41-L85
;;
;;     pub fn magic_u32(d: u32) -> MU32 {
;;         debug_assert_ne!(d, 0);
;;         debug_assert_ne!(d, 1); // d==1 generates out of range shifts.
;;
;;         let mut do_add: bool = false;
;;         let mut p: i32 = 31;
;;         let nc: u32 = 0xFFFFFFFFu32 - u32::wrapping_neg(d) % d;
;;         let mut q1: u32 = 0x80000000u32 / nc;
;;         let mut r1: u32 = 0x80000000u32 - q1 * nc;
;;         let mut q2: u32 = 0x7FFFFFFFu32 / d;
;;         let mut r2: u32 = 0x7FFFFFFFu32 - q2 * d;
;;         loop {
;;             p = p + 1;
;;             if r1 >= nc - r1 {
;;                 q1 = u32::wrapping_add(u32::wrapping_mul(2, q1), 1);
;;                 r1 = u32::wrapping_sub(u32::wrapping_mul(2, r1), nc);
;;             } else {
;;                 q1 = u32::wrapping_mul(2, q1);
;;                 r1 = 2 * r1;
;;             }
;;             if r2 + 1 >= d - r2 {
;;                 if q2 >= 0x7FFFFFFFu32 {
;;                     do_add = true;
;;                 }
;;                 q2 = 2 * q2 + 1;
;;                 r2 = u32::wrapping_sub(u32::wrapping_add(u32::wrapping_mul(2, r2), 1), d);
;;             } else {
;;                 if q2 >= 0x80000000u32 {
;;                     do_add = true;
;;                 }
;;                 q2 = u32::wrapping_mul(2, q2);
;;                 r2 = 2 * r2 + 1;
;;             }
;;             let delta: u32 = d - 1 - r2;
;;             if !(p < 64 && (q1 < delta || (q1 == delta && r1 == 0))) {
;;                 break;
;;             }
;;         }
;;
;;         MU32 {
;;             mul_by: q2 + 1,
;;             do_add,
;;             shift_by: p - 32,
;;         }
;;     }
;;
;; Rust: cranelift/codegen/src/opts/div_const.rs, line 87-131
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts/div_const.rs#L87-L131
;;
;;     pub fn magic_u64(d: u64) -> MU64 {
;;         debug_assert_ne!(d, 0);
;;         debug_assert_ne!(d, 1); // d==1 generates out of range shifts.
;;
;;         let mut do_add: bool = false;
;;         let mut p: i32 = 63;
;;         let nc: u64 = 0xFFFFFFFFFFFFFFFFu64 - u64::wrapping_neg(d) % d;
;;         let mut q1: u64 = 0x8000000000000000u64 / nc;
;;         let mut r1: u64 = 0x8000000000000000u64 - q1 * nc;
;;         let mut q2: u64 = 0x7FFFFFFFFFFFFFFFu64 / d;
;;         let mut r2: u64 = 0x7FFFFFFFFFFFFFFFu64 - q2 * d;
;;         loop {
;;             p = p + 1;
;;             if r1 >= nc - r1 {
;;                 q1 = u64::wrapping_add(u64::wrapping_mul(2, q1), 1);
;;                 r1 = u64::wrapping_sub(u64::wrapping_mul(2, r1), nc);
;;             } else {
;;                 q1 = u64::wrapping_mul(2, q1);
;;                 r1 = 2 * r1;
;;             }
;;             if r2 + 1 >= d - r2 {
;;                 if q2 >= 0x7FFFFFFFFFFFFFFFu64 {
;;                     do_add = true;
;;                 }
;;                 q2 = 2 * q2 + 1;
;;                 r2 = u64::wrapping_sub(u64::wrapping_add(u64::wrapping_mul(2, r2), 1), d);
;;             } else {
;;                 if q2 >= 0x8000000000000000u64 {
;;                     do_add = true;
;;                 }
;;                 q2 = u64::wrapping_mul(2, q2);
;;                 r2 = 2 * r2 + 1;
;;             }
;;             let delta: u64 = d - 1 - r2;
;;             if !(p < 128 && (q1 < delta || (q1 == delta && r1 == 0))) {
;;                 break;
;;             }
;;         }
;;
;;         MU64 {
;;             mul_by: q2 + 1,
;;             do_add,
;;             shift_by: p - 64,
;;         }
;;     }
(defun magic-u (d bits)
  (assert (> d 1))
  (let* ((mod (ash 1 bits))
         (top (ash 1 (1- bits)))
         (do-add nil)
         (p (1- bits))
         (nc (- (1- mod) (mod (mod (- d) mod) d)))
         (q1 (floor top nc))
         (r1 (- top (* q1 nc)))
         (q2 (floor (1- top) d))
         (r2 (- (1- top) (* q2 d))))
    (loop
      (incf p)
      (if (>= r1 (- nc r1))
          (setf q1 (mod (1+ (* 2 q1)) mod)
                r1 (mod (- (* 2 r1) nc) mod))
          (setf q1 (mod (* 2 q1) mod)
                r1 (* 2 r1)))
      (if (>= (1+ r2) (- d r2))
          (progn (when (>= q2 (1- top)) (setf do-add t))
                 (setf q2 (1+ (* 2 q2))
                       r2 (mod (- (1+ (* 2 r2)) d) mod)))
          (progn (when (>= q2 top) (setf do-add t))
                 (setf q2 (mod (* 2 q2) mod)
                       r2 (1+ (* 2 r2)))))
      (let ((delta (- d 1 r2)))
        (unless (and (< p (* 2 bits)) (or (< q1 delta) (and (= q1 delta) (zerop r1))))
          (return))))
    (values (1+ q2) do-add (- p bits))))

;; Rust: cranelift/codegen/src/opts/div_const.rs, line 133-174
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts/div_const.rs#L133-L174
;;
;;     pub fn magic_s32(d: i32) -> MS32 {
;;         debug_assert_ne!(d, -1);
;;         debug_assert_ne!(d, 0);
;;         debug_assert_ne!(d, 1);
;;         let two31: u32 = 0x80000000u32;
;;         let mut p: i32 = 31;
;;         let ad: u32 = i32::wrapping_abs(d) as u32;
;;         let t: u32 = two31 + ((d as u32) >> 31);
;;         let anc: u32 = u32::wrapping_sub(t - 1, t % ad);
;;         let mut q1: u32 = two31 / anc;
;;         let mut r1: u32 = two31 - q1 * anc;
;;         let mut q2: u32 = two31 / ad;
;;         let mut r2: u32 = two31 - q2 * ad;
;;         loop {
;;             p = p + 1;
;;             q1 = 2 * q1;
;;             r1 = 2 * r1;
;;             if r1 >= anc {
;;                 q1 = q1 + 1;
;;                 r1 = r1 - anc;
;;             }
;;             q2 = 2 * q2;
;;             r2 = 2 * r2;
;;             if r2 >= ad {
;;                 q2 = q2 + 1;
;;                 r2 = r2 - ad;
;;             }
;;             let delta: u32 = ad - r2;
;;             if !(q1 < delta || (q1 == delta && r1 == 0)) {
;;                 break;
;;             }
;;         }
;;
;;         MS32 {
;;             mul_by: (if d < 0 {
;;                 u32::wrapping_neg(q2 + 1)
;;             } else {
;;                 q2 + 1
;;             }) as i32,
;;             shift_by: p - 32,
;;         }
;;     }
;;
;; Rust: cranelift/codegen/src/opts/div_const.rs, line 176-217
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts/div_const.rs#L176-L217
;;
;;     pub fn magic_s64(d: i64) -> MS64 {
;;         debug_assert_ne!(d, -1);
;;         debug_assert_ne!(d, 0);
;;         debug_assert_ne!(d, 1);
;;         let two63: u64 = 0x8000000000000000u64;
;;         let mut p: i32 = 63;
;;         let ad: u64 = i64::wrapping_abs(d) as u64;
;;         let t: u64 = two63 + ((d as u64) >> 63);
;;         let anc: u64 = u64::wrapping_sub(t - 1, t % ad);
;;         let mut q1: u64 = two63 / anc;
;;         let mut r1: u64 = two63 - q1 * anc;
;;         let mut q2: u64 = two63 / ad;
;;         let mut r2: u64 = two63 - q2 * ad;
;;         loop {
;;             p = p + 1;
;;             q1 = 2 * q1;
;;             r1 = 2 * r1;
;;             if r1 >= anc {
;;                 q1 = q1 + 1;
;;                 r1 = r1 - anc;
;;             }
;;             q2 = 2 * q2;
;;             r2 = 2 * r2;
;;             if r2 >= ad {
;;                 q2 = q2 + 1;
;;                 r2 = r2 - ad;
;;             }
;;             let delta: u64 = ad - r2;
;;             if !(q1 < delta || (q1 == delta && r1 == 0)) {
;;                 break;
;;             }
;;         }
;;
;;         MS64 {
;;             mul_by: (if d < 0 {
;;                 u64::wrapping_neg(q2 + 1)
;;             } else {
;;                 q2 + 1
;;             }) as i64,
;;             shift_by: p - 64,
;;         }
;;     }
(defun magic-s (d bits)
  (assert (not (member d '(-1 0 1))))
  (let* ((mod (ash 1 bits))
         (two (ash 1 (1- bits)))
         (p (1- bits))
         (ad (abs d))
         (tt (+ two (if (minusp d) 1 0)))
         (anc (mod (- (1- tt) (mod tt ad)) mod))
         (q1 (floor two anc))
         (r1 (- two (* q1 anc)))
         (q2 (floor two ad))
         (r2 (- two (* q2 ad))))
    (loop
      (incf p)
      (setf q1 (* 2 q1) r1 (* 2 r1))
      (when (>= r1 anc) (incf q1) (decf r1 anc))
      (setf q2 (* 2 q2) r2 (* 2 r2))
      (when (>= r2 ad) (incf q2) (decf r2 ad))
      (let ((delta (- ad r2)))
        (unless (or (< q1 delta) (and (= q1 delta) (zerop r1)))
          (return))))
    (values (wrap-to (if (minusp d) (- (1+ q2)) (1+ q2)) t bits)
            (- p bits))))

;; Rust: cranelift/codegen/src/opts.rs, line 410-421
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L410-L421
;;
;;     fn div_const_magic_u32(&mut self, d: u32) -> generated_code::DivConstMagicU32 {
;;         let div_const::MU32 {
;;             mul_by,
;;             do_add,
;;             shift_by,
;;         } = div_const::magic_u32(d);
;;         generated_code::DivConstMagicU32::U32 {
;;             mul_by,
;;             do_add,
;;             shift_by: shift_by.try_into().unwrap(),
;;         }
;;     }
(defun div-const-magic-u32 (d)
  (multiple-value-bind (mul-by do-add shift-by) (magic-u d 32)
    (list :u32 mul-by do-add shift-by)))

;; Rust: cranelift/codegen/src/opts.rs, line 423-434
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L423-L434
;;
;;     fn div_const_magic_u64(&mut self, d: u64) -> generated_code::DivConstMagicU64 {
;;         let div_const::MU64 {
;;             mul_by,
;;             do_add,
;;             shift_by,
;;         } = div_const::magic_u64(d);
;;         generated_code::DivConstMagicU64::U64 {
;;             mul_by,
;;             do_add,
;;             shift_by: shift_by.try_into().unwrap(),
;;         }
;;     }
(defun div-const-magic-u64 (d)
  (multiple-value-bind (mul-by do-add shift-by) (magic-u d 64)
    (list :u64 mul-by do-add shift-by)))

;; Rust: cranelift/codegen/src/opts.rs, line 436-442
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L436-L442
;;
;;     fn div_const_magic_s32(&mut self, d: i32) -> generated_code::DivConstMagicS32 {
;;         let div_const::MS32 { mul_by, shift_by } = div_const::magic_s32(d);
;;         generated_code::DivConstMagicS32::S32 {
;;             mul_by,
;;             shift_by: shift_by.try_into().unwrap(),
;;         }
;;     }
(defun div-const-magic-s32 (d)
  (multiple-value-bind (mul-by shift-by) (magic-s d 32)
    (list :s32 mul-by shift-by)))

;; Rust: cranelift/codegen/src/opts.rs, line 444-450
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/opts.rs#L444-L450
;;
;;     fn div_const_magic_s64(&mut self, d: i64) -> generated_code::DivConstMagicS64 {
;;         let div_const::MS64 { mul_by, shift_by } = div_const::magic_s64(d);
;;         generated_code::DivConstMagicS64::S64 {
;;             mul_by,
;;             shift_by: shift_by.try_into().unwrap(),
;;         }
;;     }
(defun div-const-magic-s64 (d)
  (multiple-value-bind (mul-by shift-by) (magic-s d 64)
    (list :s64 mul-by shift-by)))


;;;; From Cranelift's cranelift/codegen/meta/src/shared/instructions.rs
;;;; (wasmtime commit 209d6c4d2963eed81edc839878cddb0a9dc15880).

;;; One row per CLIF opcode: (OPCODE N-VALUE-ARGS N-RESULTS . FLAGS).
;;; N-VALUE-ARGS counts Value operands only (not immediates, trap codes,
;;; block calls, ...), excluding varargs, which :VARARGS flags. N-RESULTS
;;; is 2 for a varargs result list. FLAGS are the instruction-builder
;;; flags; :BRANCH and :RETURN imply :TERMINATOR.
(serapeum:eval-always
  (defparameter +clif-opcodes+
    '((atomic_cas                    3 1 :other-side-effects :can-load :can-store)
      (atomic_load                   1 1 :other-side-effects :can-load)
      (atomic_rmw                    2 1 :other-side-effects :can-load :can-store)
      (atomic_store                  2 0 :other-side-effects :can-store)
      (avg_round                     2 1)
      (band                          2 1)
      (bitcast                       1 1)
      (bitrev                        1 1)
      (bitselect                     3 1)
      (blendv                        3 1)
      (bmask                         1 1)
      (bnot                          1 1)
      (bor                           2 1)
      (br_table                      1 0 :branch :terminator)
      (brif                          1 0 :branch :terminator)
      (bswap                         1 1)
      (bxor                          2 1)
      (call                          0 2 :call :varargs)
      (call_indirect                 1 2 :call :varargs)
      (ceil                          1 1)
      (cls                           1 1)
      (clz                           1 1)
      (ctz                           1 1)
      (debugtrap                     0 0 :other-side-effects :can-load :can-store)
      (dynamic_stack_addr            0 1)
      (extract_vector                1 1)
      (extractlane                   1 1)
      (f128const                     0 1)
      (f16const                      0 1)
      (f32const                      0 1)
      (f64const                      0 1)
      (fabs                          1 1)
      (fadd                          2 1)
      (fcmp                          2 1)
      (fcopysign                     2 1)
      (fcvt_from_sint                1 1)
      (fcvt_from_uint                1 1)
      (fcvt_to_sint                  1 1 :can-trap)
      (fcvt_to_sint_sat              1 1)
      (fcvt_to_uint                  1 1 :can-trap)
      (fcvt_to_uint_sat              1 1)
      (fdemote                       1 1)
      (fdiv                          2 1)
      (fence                         0 0 :other-side-effects)
      (floor                         1 1)
      (fma                           3 1)
      (fmax                          2 1)
      (fmin                          2 1)
      (fmul                          2 1)
      (fneg                          1 1)
      (fpromote                      1 1)
      (fsub                          2 1)
      (func_addr                     0 1)
      (fvdemote                      1 1)
      (fvpromote_low                 1 1)
      (get_exception_handler_address 0 1)
      (get_frame_pointer             0 1)
      (get_pinned_reg                0 1 :other-side-effects)
      (get_return_address            0 1)
      (get_stack_pointer             0 1)
      (iabs                          1 1)
      (iadd                          2 1)
      (iadd_pairwise                 2 1)
      (icmp                          2 1)
      (iconcat                       2 1)
      (iconst                        0 1)
      (imul                          2 1)
      (ineg                          1 1)
      (insertlane                    2 1)
      (interrupt_poll                2 1 :other-side-effects :can-load :can-store :call)
      (ireduce                       1 1)
      (ishl                          2 1)
      (isplit                        1 2)
      (istore16                      2 0 :can-store)
      (istore32                      2 0 :can-store)
      (istore8                       2 0 :can-store)
      (isub                          2 1)
      (jump                          0 0 :branch :terminator)
      (load                          1 1 :can-load)
      (nearest                       1 1)
      (nop                           0 0)
      (popcnt                        1 1)
      (return                        0 0 :terminator :return :varargs)
      (return_call                   0 0 :call :terminator :return :varargs)
      (return_call_indirect          1 0 :call :terminator :return :varargs)
      (rotl                          2 1)
      (rotr                          2 1)
      (sadd_overflow                 2 2)
      (sadd_overflow_cin             3 2)
      (sadd_sat                      2 1)
      (scalar_to_vector              1 1)
      (sdiv                          2 1 :can-trap)
      (select                        3 1)
      (select_spectre_guard          3 1)
      (sequence_point                0 0 :other-side-effects)
      (set_pinned_reg                1 0 :other-side-effects)
      (sextend                       1 1)
      (shuffle                       2 1)
      (sload16                       1 1 :can-load)
      (sload16x4                     1 1 :can-load)
      (sload32                       1 1 :can-load)
      (sload32x2                     1 1 :can-load)
      (sload8                        1 1 :can-load)
      (sload8x8                      1 1 :can-load)
      (smax                          2 1)
      (smin                          2 1)
      (smul_overflow                 2 2)
      (smulhi                        2 1)
      (snarrow                       2 1)
      (splat                         1 1)
      (sqmul_round_sat               2 1)
      (sqrt                          1 1)
      (srem                          2 1 :can-trap)
      (sshr                          2 1)
      (ssub_overflow                 2 2)
      (ssub_overflow_bin             3 2)
      (ssub_sat                      2 1)
      (stack_addr                    0 1)
      (stack_switch                  3 1 :other-side-effects :can-load :can-store :call)
      (store                         2 0 :can-store)
      (swiden_high                   1 1)
      (swiden_low                    1 1)
      (swizzle                       2 1)
      (symbol_value                  0 1)
      (tls_value                     0 1)
      (trap                          0 0 :can-trap :terminator)
      (trapnz                        1 0 :can-trap)
      (trapz                         1 0 :can-trap)
      (trunc                         1 1)
      (try_call                      0 0 :call :branch :terminator :varargs)
      (try_call_indirect             1 0 :call :branch :terminator :varargs)
      (uadd_overflow                 2 2)
      (uadd_overflow_cin             3 2)
      (uadd_overflow_trap            2 1 :can-trap)
      (uadd_sat                      2 1)
      (udiv                          2 1 :can-trap)
      (uextend                       1 1)
      (uload16                       1 1 :can-load)
      (uload16x4                     1 1 :can-load)
      (uload32                       1 1 :can-load)
      (uload32x2                     1 1 :can-load)
      (uload8                        1 1 :can-load)
      (uload8x8                      1 1 :can-load)
      (umax                          2 1)
      (umin                          2 1)
      (umul_overflow                 2 2)
      (umulhi                        2 1)
      (unarrow                       2 1)
      (urem                          2 1 :can-trap)
      (ushr                          2 1)
      (usub_overflow                 2 2)
      (usub_overflow_bin             3 2)
      (usub_sat                      2 1)
      (uunarrow                      2 1)
      (uwiden_high                   1 1)
      (uwiden_low                    1 1)
      (vall_true                     1 1)
      (vany_true                     1 1)
      (vconst                        0 1)
      (vhigh_bits                    1 1)
      (x86_cvtt2dq                   1 1)
      (x86_pmaddubsw                 2 1)
      (x86_pmulhrsw                  2 1)
      (x86_pshufb                    2 1)))

  ;; Most arguments any opcode's term can have: a result-type leaf plus
  ;; one per operand (Values, immediates and entities; varargs count 1).
  (defparameter +clif-max-term-arity+ 5))


;;;; Cranelift's e-graph cost model, as ggs cost functions.
;;;;
;;;; Source: cranelift/codegen/src/egraph/cost.rs (vendored as
;;;; cranelift/codegen/src/egraph/cost.rs), plus the parts of egraph/elaborate.rs,
;;;; egraph/mod.rs and inst_predicates.rs that decide which cost applies, all at
;;;; wasmtime commit 209d6c4d2963eed81edc839878cddb0a9dc15880. Opcode flags come
;;;; from opcodes.lisp, generated from that commit's instruction definitions.
;;;;
;;;; A Cranelift cost is a saturating u32; u32::MAX is "infinity". Cranelift
;;;; extracts each e-class's cheapest value bottom-up, where
;;;;
;;;;   cost(param)              = 0
;;;;   cost(pure op over args)  = of_opcode(op) + sum(cost(arg))    [of_pure_op]
;;;;   cost(union a b)          = min(cost(a), cost(b))
;;;;
;;;; and ranks rewrites of side-effecting skeleton instructions by
;;;; of_skeleton_op(op, arity) = of_opcode(op) + arity.
;;;;
;;;; Over this port's terms, both are a tree sum of a per-symbol node cost
;;;; (CLIF-NODE-COST): of_opcode for pure opcodes, of_skeleton_op for skeleton
;;;; opcodes, and 0 for everything that is not an opcode (leaves, PARAM, the
;;;; function structure FUNC / BLOCK / PARAMS / ARGS / RESULTS, and the
;;;; skeleton-rewrite markers REMOVE_INST / REPLACE_WITH_TWO).
;;;;
;;;; One deliberate addition: each skeleton instruction also costs a large
;;;; +SKELETON-BIAS+, so that extraction accepts the skeleton rewrites Cranelift
;;;; accepts without consulting costs (see "Skeleton bias" below).
;;;;
;;;; The model is the analysis CLIF-COST, which both ggs backends take as a cost:
;;;;
;;;;   eqsat:      (make-egraph :analyses '(clif-type clif-cost))
;;;;               (greedy-extract root 'clif-cost)
;;;;   stochastic: (stochastic-search term 'cranelift 'clif-cost
;;;;                                  :analyses '(clif-type))

(serapeum:eval-always

;;; Opcode properties

(defun opcode-row (op)
  "OP's row in +CLIF-OPCODES+, or NIL if OP is not a CLIF opcode."
  (and (symbolp op) (assoc op +clif-opcodes+)))

(defun opcode-n-value-args (op) (second (opcode-row op)))
(defun opcode-n-results (op) (third (opcode-row op)))
(defun opcode-flag-p (op flag) (and (member flag (cdddr (opcode-row op))) t))

;; Rust: cranelift/codegen/src/inst_predicates.rs, line 7-15
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/inst_predicates.rs#L7-L15
;;
;;     fn trivially_has_side_effects(opcode: Opcode) -> bool {
;;         opcode.is_call()
;;             || opcode.is_branch()
;;             || opcode.is_terminator()
;;             || opcode.is_return()
;;             || opcode.can_trap()
;;             || opcode.other_side_effects()
;;             || opcode.can_store()
;;     }
(defun trivially-has-side-effects (op)
  (some (lambda (flag) (opcode-flag-p op flag))
        '(:call :branch :terminator :return :can-trap :other-side-effects :can-store)))

;; Rust: cranelift/codegen/src/inst_predicates.rs, line 63-92
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/inst_predicates.rs#L63-L92
;;
;;     pub fn is_pure_for_egraph(func: &Function, inst: Inst) -> bool {
;;         let is_pure_load = match func.dfg.insts[inst] {
;;             InstructionData::Load {
;;                 opcode: Opcode::Load,
;;                 flags,
;;                 ..
;;             } => {
;;                 let flags = func.dfg.mem_flags[flags];
;;                 flags.readonly() && flags.notrap() && flags.can_move()
;;             }
;;             _ => false,
;;         };
;;         let has_one_result = func.dfg.inst_results(inst).len() == 1;
;;         let op = func.dfg.insts[inst].opcode();
;;         has_one_result && (is_pure_load || (!op.can_load() && !trivially_has_side_effects(op)))
;;     }
;;
;; PURE-FOR-EGRAPH-P is the opcode-only part. The `is_pure_load` part needs
;; the load's MemFlags, a leaf symbol such as NOTRAP.ALIGNED.READONLY.CAN_MOVE; PURE-LOAD-FLAGS-P tests it, and the CLIF-COST
;; analysis has a clause for `load` that uses it.
(defun pure-load-flags-p (flags)
  (and (symbolp flags)
       (let ((names (uiop:split-string (string-downcase (symbol-name flags))
                                       :separator ".")))
         (every (lambda (flag) (member flag names :test #'string=))
                '("readonly" "notrap" "can_move")))))

(defun pure-for-egraph-p (op)
  (and (eql (opcode-n-results op) 1)
       (not (opcode-flag-p op :can-load))
       (not (trivially-has-side-effects op))))

;;; Costs

;; Rust: cranelift/codegen/src/egraph/cost.rs, line 47-51 and 143-149
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/egraph/cost.rs#L47-L51
;;
;;     pub(crate) fn infinity() -> Cost {
;;         Cost(u32::MAX)
;;     }
;;     ...
;;     fn add(self, other: Cost) -> Cost {
;;         Cost::new(self.cost().saturating_add(other.cost()))
;;     }
;;
;; Cranelift saturates at u32::MAX. ggs's own infinity +INF-COST+ (10^10,
;; above u32::MAX) is the bottom of a cost analysis, i.e. "no clause applied";
;; it is kept infinite rather than saturated so it stays distinguishable.
(defconstant +cost-infinity+ #xFFFFFFFF)

;; The types let SBCL compile cost comparisons as fixnum comparisons. Without
;; them, the CLIF-COST analysis's values are any real number, and every
;; comparison of one in the compiled rules prints an efficiency note.
(declaim (inline cost+2)
         (ftype (function (cost cost) cost) cost+2)
         (ftype (function (&rest cost) cost) cost+))
(defun cost+2 (a b)
  (declare (type cost a b))
  (if (or (>= a +inf-cost+) (>= b +inf-cost+))
      +inf-cost+
      (min +cost-infinity+ (+ a b))))

(defun cost+ (&rest costs)
  "Saturating sum of COSTS, like Cranelift's `Cost` addition."
  (reduce #'cost+2 costs :initial-value 0))

;; Rust: cranelift/codegen/src/egraph/cost.rs, line 67-116
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/egraph/cost.rs#L67-L116
;;
;;     fn of_opcode(op: Opcode) -> Cost {
;;         match op {
;;             // Constants.
;;             Opcode::Iconst | Opcode::F32const | Opcode::F64const => Cost::new(1),
;;
;;             // Extends/reduces.
;;             Opcode::Uextend
;;             | Opcode::Sextend
;;             | Opcode::Ireduce
;;             | Opcode::Iconcat
;;             | Opcode::Isplit => Cost::new(1),
;;
;;             // "Simple" arithmetic.
;;             Opcode::Iadd
;;             | Opcode::Isub
;;             | Opcode::Band
;;             | Opcode::Bor
;;             | Opcode::Bxor
;;             | Opcode::Bnot
;;             | Opcode::Ishl
;;             | Opcode::Ushr
;;             | Opcode::Sshr => Cost::new(3),
;;
;;             // "Expensive" arithmetic.
;;             Opcode::Imul => Cost::new(10),
;;
;;             // Everything else.
;;             _ => {
;;                 // By default, be slightly more expensive than "simple"
;;                 // arithmetic.
;;                 let mut c = Cost::new(4);
;;
;;                 // And then get more expensive as the opcode does more side
;;                 // effects.
;;                 if op.can_trap() || op.other_side_effects() {
;;                     c = c + Cost::new(10);
;;                 }
;;                 if op.can_load() {
;;                     c = c + Cost::new(20);
;;                 }
;;                 if op.can_store() {
;;                     c = c + Cost::new(50);
;;                 }
;;
;;                 c
;;             }
;;         }
;;     }
(defun cost-of-opcode (op)
  (assert (opcode-row op) () "Not a CLIF opcode: ~s" op)
  (case op
    ((iconst f32const f64const) 1)
    ((uextend sextend ireduce iconcat isplit) 1)
    ((iadd isub band bor bxor bnot ishl ushr sshr) 3)
    ((imul) 10)
    (t (cost+ 4
              (if (or (opcode-flag-p op :can-trap) (opcode-flag-p op :other-side-effects)) 10 0)
              (if (opcode-flag-p op :can-load) 20 0)
              (if (opcode-flag-p op :can-store) 50 0)))))

;; Rust: cranelift/codegen/src/egraph/cost.rs, line 120-128
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/egraph/cost.rs#L120-L128
;;
;;     pub(crate) fn of_pure_op(op: Opcode, operand_costs: impl IntoIterator<Item = Self>) -> Self {
;;         let c = Self::of_opcode(op) + operand_costs.into_iter().sum();
;;         Cost::new(c.cost())
;;     }
;;
;;     pub(crate) fn of_skeleton_op(op: Opcode, arity: usize) -> Self {
;;         Cost::of_opcode(op) + Cost::new(u32::try_from(arity).unwrap())
;;     }
;;
;; `arity` is `dfg.inst_args(inst).len()`, the number of Value arguments. It
;; is static per opcode except for varargs, which this port does not model.
(defun cost-of-skeleton-op (op)
  (cost+ (cost-of-opcode op) (opcode-n-value-args op)))

;;; Skeleton bias: Cranelift's acceptance policy for skeleton rewrites
;;
;; Rust: cranelift/codegen/src/egraph/mod.rs, line 629-743 (simplify_skeleton_inst)
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/egraph/mod.rs#L629-L743
;;
;; Cranelift does not choose among rewrites of a skeleton instruction by cost
;; alone. It accepts these unconditionally:
;;
;;   Remove, RemoveWithVal          the instruction is deleted (and its result,
;;                                  if any, replaced by a pure value)
;;   ReplaceBranchCond              the condition operand is simplified
;;   ReplaceWithTwo                 a branch to a trap block becomes trap + jump
;;
;; and ranks only instruction-for-instruction Replace by of_skeleton_op. A plain
;; tree sum would reject some of the unconditional ones, e.g. (udiv x 7) costs
;; 17 but its magic-number replacement 24. To reproduce the policy, every
;; skeleton instruction costs an extra +SKELETON-BIAS+, larger than any pure
;; value a rule produces, so that:
;;
;;   Remove (REMOVE_INST, 0) and RemoveWithVal (a pure value, < bias) always
;;     beat the instruction (>= bias);
;;   Replace keeps one bias on each side, so of_skeleton_op ranks it;
;;   ReplaceBranchCond keeps the opcode and shrinks an operand, so it wins;
;;   ReplaceWithTwo: REPLACE_WITH_TWO's two instructions together carry only
;;     +REPLACE-WITH-TWO-BIAS+ (< +SKELETON-BIAS+), so it beats the one
;;     instruction it replaces.
;;
;; The bias is a constant per skeleton instruction, so it does not change how
;; pure values compare. A function's total cost is about 2^16 per skeleton
;; instruction and saturates at u32::MAX once it has 2^16 of them.
(defconstant +skeleton-bias+ (expt 2 16))
(defconstant +replace-with-two-bias+ (expt 2 15))

(defun clif-node-cost (fsym)
  "Cost of one node with head FSYM, excluding its arguments. Pure opcodes
cost `of_opcode`, skeleton opcodes `of_skeleton_op` plus +SKELETON-BIAS+.
Non-opcodes cost 0: leaves (types, immediates, condition codes, ...) are not
Values, PARAM is Cranelift's zero-cost `ValueDef::Param`, FUNC / BLOCK / ...
are structure, and REMOVE_INST / REPLACE_WITH_TWO are skeleton-rewrite
markers. The CLIF-COST analysis prices REPLACE_WITH_TWO itself; its node cost
of 1 only keeps the generic clause's plain sum, which MIN also considers,
above its jump's cost when its trap was removed (cost 0), so that it never
ties the jump it contains (see REPLACE-WITH-TWO-COST)."
  (cond ((eq fsym 'replace_with_two) 1)
        ((not (opcode-row fsym)) 0)
        ((pure-for-egraph-p fsym) (cost-of-opcode fsym))
        (t (cost+ +skeleton-bias+ (cost-of-skeleton-op fsym)))))

(defun replace-with-two-cost (first second)
  "Cost of (REPLACE_WITH_TWO FIRST SECOND) from the costs of its two skeleton
instructions: their own costs, with their two biases replaced by one
+REPLACE-WITH-TWO-BIAS+.

The result is at least SECOND + 1, so a node always costs more than the jump
it contains. Without this floor the cost is not monotone: when the jump's
e-class is the REPLACE_WITH_TWO's own e-class (brif x, b, b == jump b),
greedy extraction can pick a node that is its own child (a cycle). With the
floor, REPLACE_WITH_TWO still beats the BRIF it replaces whenever the
condition costs anything; it ties with it when the condition is a bare
parameter."
  (if (or (>= first +inf-cost+) (>= second +inf-cost+))
      +inf-cost+
      (max (cost+ (max 0 (- (+ first second) (* 2 +skeleton-bias+)))
                  +replace-with-two-bias+)
           (cost+ second 1))))

(defparameter +clif-node-costs+
  (let ((table (make-hash-table :test 'eq)))
    (setf (gethash 'replace_with_two table) (clif-node-cost 'replace_with_two))
    (dolist (row +clif-opcodes+ table)
      (setf (gethash (car row) table) (clif-node-cost (car row)))))
  "CLIF-NODE-COST of every opcode.")

) ; eval-always

(declaim (inline node-cost))
(defun node-cost (fsym)
  (values (gethash fsym +clif-node-costs+ 0)))

;;; The CLIF-COST analysis

;; Rust: cranelift/codegen/src/egraph/elaborate.rs, line 380-420
;; https://github.com/bytecodealliance/wasmtime/blob/209d6c4d2963eed81edc839878cddb0a9dc15880/cranelift/codegen/src/egraph/elaborate.rs#L380-L420
;;
;;     ValueDef::Union(x, y) => {
;;         best[value] = core::cmp::min(best[x], best[y]);
;;     }
;;     ValueDef::Param(_, _) => {
;;         best[value] = BestEntry(Cost::zero(), value);
;;     }
;;     ValueDef::Result(inst, _) => {
;;         if let Some(_) = self.func.layout.inst_block(inst) {
;;             best[value] = BestEntry(Cost::zero(), value);
;;         } else {
;;             let cost = Cost::of_pure_op(
;;                 inst_data.opcode(),
;;                 self.func.dfg.inst_values(inst).map(|value| best[value].0),
;;             );
;;             best[value] = BestEntry(cost, value);
;;         }
;;     }
;;
;; The merge #'MIN is the union case. Clauses:
;;
;; - (?F ?A1 ... ?An), one per arity n up to +CLIF-MAX-TERM-ARITY+: the
;;   node's own cost plus its arguments'. Every node is covered, since lists
;;   (the blocks of a function, a call's arguments, ...) are chains of SEQ
;;   nodes (see EMBED-CFG), and SEQ and END cost 0 (NODE-COST of a symbol that
;;   is not an opcode). Sequence variables are avoided on purpose.
;; - LOAD, for `is_pure_load`: a pure load costs of_opcode rather than
;;   of_skeleton_op (and no bias). The generic clause gives the skeleton cost,
;;   and MIN picks this one when the load is pure.
;; - REPLACE_WITH_TWO, see REPLACE-WITH-TWO-COST. The generic clause gives the
;;   plain sum, which is larger unless the trap was removed (cost 0); then it
;;   is the jump's cost plus REPLACE_WITH_TWO's node cost of 1, the same as
;;   REPLACE-WITH-TWO-COST's floor.
(macrolet ((define-clif-cost ()
             `(define-analysis (clif-cost :merge #'min :bottom +inf-cost+ :type cost)
                ,@(loop for n from 0 to +clif-max-term-arity+
                        for args = (loop for i from 1 to n
                                         collect (intern (format nil "?A~d" i)))
                        collect `((?f ,@args)
                                  (cost+ (node-cost ?f)
                                         ,@(mapcar (lambda (a) `(clif-cost ,a)) args))))
                ((load ?ty (?flags) ?p ?offset)
                 (cost+ (if (pure-load-flags-p ?flags)
                            (cost-of-opcode 'load)
                            (node-cost 'load))
                        (clif-cost ?ty) (clif-cost ?p) (clif-cost ?offset)))
                ((replace_with_two ?first ?second)
                 (replace-with-two-cost (clif-cost ?first) (clif-cost ?second))))))
  (define-clif-cost))


;;;; From Cranelift's instruction definitions
;;;; (cranelift/codegen/meta/src/shared/instructions.rs).

;;; Type of each CLIF value, computed like Cranelift's InstBuilder does: the
;;; type argument where the term has one, else derived from the controlling
;;; operand's type, or fixed by the opcode.
(define-analysis (clif-type :merge #'or-eql)
  ((avg_round ?a0 ?a1) (clif-type ?a0))
  ((band ?a0 ?a1) (clif-type ?a0))
  ((bitcast (?ty) ?a1 ?a2) ?ty)
  ((bitrev ?a0) (clif-type ?a0))
  ((bitselect ?a0 ?a1 ?a2) (clif-type ?a1))
  ((blendv ?a0 ?a1 ?a2) (clif-type ?a1))
  ((bmask (?ty) ?a1) ?ty)
  ((bnot ?a0) (clif-type ?a0))
  ((bor ?a0 ?a1) (clif-type ?a0))
  ((bswap ?a0) (clif-type ?a0))
  ((bxor ?a0 ?a1) (clif-type ?a0))
  ((ceil ?a0) (clif-type ?a0))
  ((cls ?a0) (clif-type ?a0))
  ((clz ?a0) (clif-type ?a0))
  ((ctz ?a0) (clif-type ?a0))
  ((dynamic_stack_addr (?ty) ?a1) ?ty)
  ((extract_vector ?a0 ?a1) (ty-dynamic-to-vector (clif-type ?a0)))
  ((extractlane ?a0 ?a1) (lane-type (clif-type ?a0)))
  ((f128const ?a0) 'f128)
  ((f16const ?a0) 'f16)
  ((f32const ?a0) 'f32)
  ((f64const ?a0) 'f64)
  ((fabs ?a0) (clif-type ?a0))
  ((fadd ?a0 ?a1) (clif-type ?a0))
  ((fcmp ?a0 ?a1 ?a2) (ty-as-truthy (clif-type ?a1)))
  ((fcopysign ?a0 ?a1) (clif-type ?a0))
  ((fcvt_from_sint (?ty) ?a1) ?ty)
  ((fcvt_from_uint (?ty) ?a1) ?ty)
  ((fcvt_to_sint_sat (?ty) ?a1) ?ty)
  ((fcvt_to_uint_sat (?ty) ?a1) ?ty)
  ((fdemote (?ty) ?a1) ?ty)
  ((fdiv ?a0 ?a1) (clif-type ?a0))
  ((floor ?a0) (clif-type ?a0))
  ((fma ?a0 ?a1 ?a2) (clif-type ?a1))
  ((fmax ?a0 ?a1) (clif-type ?a0))
  ((fmin ?a0 ?a1) (clif-type ?a0))
  ((fmul ?a0 ?a1) (clif-type ?a0))
  ((fneg ?a0) (clif-type ?a0))
  ((fpromote (?ty) ?a1) ?ty)
  ((fsub ?a0 ?a1) (clif-type ?a0))
  ((func_addr (?ty) ?a1) ?ty)
  ((fvdemote ?a0) 'f32x4)
  ((fvpromote_low ?a0) 'f64x2)
  ((get_exception_handler_address (?ty) ?a1 ?a2) ?ty)
  ((get_frame_pointer (?ty)) ?ty)
  ((get_return_address (?ty)) ?ty)
  ((get_stack_pointer (?ty)) ?ty)
  ((iabs ?a0) (clif-type ?a0))
  ((iadd ?a0 ?a1) (clif-type ?a0))
  ((iadd_pairwise ?a0 ?a1) (clif-type ?a0))
  ((icmp ?a0 ?a1 ?a2) (ty-as-truthy (clif-type ?a1)))
  ((iconcat ?a0 ?a1) (ty-double-width (clif-type ?a0)))
  ((iconst (?ty) ?a1) ?ty)
  ((imul ?a0 ?a1) (clif-type ?a0))
  ((ineg ?a0) (clif-type ?a0))
  ((insertlane ?a0 ?a1 ?a2) (clif-type ?a0))
  ((ireduce (?ty) ?a1) ?ty)
  ((ishl ?a0 ?a1) (clif-type ?a0))
  ((isub ?a0 ?a1) (clif-type ?a0))
  ((load (?ty) ?a1 ?a2 ?a3) ?ty)
  ((nearest ?a0) (clif-type ?a0))
  ((popcnt ?a0) (clif-type ?a0))
  ((rotl ?a0 ?a1) (clif-type ?a0))
  ((rotr ?a0 ?a1) (clif-type ?a0))
  ((sadd_sat ?a0 ?a1) (clif-type ?a0))
  ((scalar_to_vector (?ty) ?a1) ?ty)
  ((sdiv ?a0 ?a1) (clif-type ?a0))
  ((select ?a0 ?a1 ?a2) (clif-type ?a1))
  ((select_spectre_guard ?a0 ?a1 ?a2) (clif-type ?a1))
  ((sextend (?ty) ?a1) ?ty)
  ((shuffle ?a0 ?a1 ?a2) 'i8x16)
  ((sload16 (?ty) ?a1 ?a2 ?a3) ?ty)
  ((sload16x4 ?a0 ?a1 ?a2) 'i32x4)
  ((sload32 ?a0 ?a1 ?a2) 'i64)
  ((sload32x2 ?a0 ?a1 ?a2) 'i64x2)
  ((sload8 (?ty) ?a1 ?a2 ?a3) ?ty)
  ((sload8x8 ?a0 ?a1 ?a2) 'i16x8)
  ((smax ?a0 ?a1) (clif-type ?a0))
  ((smin ?a0 ?a1) (clif-type ?a0))
  ((smulhi ?a0 ?a1) (clif-type ?a0))
  ((snarrow ?a0 ?a1) (ty-split-lanes (clif-type ?a0)))
  ((splat (?ty) ?a1) ?ty)
  ((sqmul_round_sat ?a0 ?a1) (clif-type ?a0))
  ((sqrt ?a0) (clif-type ?a0))
  ((srem ?a0 ?a1) (clif-type ?a0))
  ((sshr ?a0 ?a1) (clif-type ?a0))
  ((ssub_sat ?a0 ?a1) (clif-type ?a0))
  ((stack_addr (?ty) ?a1 ?a2) ?ty)
  ((swiden_high ?a0) (ty-merge-lanes (clif-type ?a0)))
  ((swiden_low ?a0) (ty-merge-lanes (clif-type ?a0)))
  ((swizzle ?a0 ?a1) 'i8x16)
  ((symbol_value (?ty) ?a1) ?ty)
  ((tls_value (?ty) ?a1) ?ty)
  ((trunc ?a0) (clif-type ?a0))
  ((uadd_overflow_trap ?a0 ?a1 ?a2) (clif-type ?a0))
  ((uadd_sat ?a0 ?a1) (clif-type ?a0))
  ((udiv ?a0 ?a1) (clif-type ?a0))
  ((uextend (?ty) ?a1) ?ty)
  ((uload16 (?ty) ?a1 ?a2 ?a3) ?ty)
  ((uload16x4 ?a0 ?a1 ?a2) 'i32x4)
  ((uload32 ?a0 ?a1 ?a2) 'i64)
  ((uload32x2 ?a0 ?a1 ?a2) 'i64x2)
  ((uload8 (?ty) ?a1 ?a2 ?a3) ?ty)
  ((uload8x8 ?a0 ?a1 ?a2) 'i16x8)
  ((umax ?a0 ?a1) (clif-type ?a0))
  ((umin ?a0 ?a1) (clif-type ?a0))
  ((umulhi ?a0 ?a1) (clif-type ?a0))
  ((unarrow ?a0 ?a1) (ty-split-lanes (clif-type ?a0)))
  ((urem ?a0 ?a1) (clif-type ?a0))
  ((ushr ?a0 ?a1) (clif-type ?a0))
  ((usub_sat ?a0 ?a1) (clif-type ?a0))
  ((uunarrow ?a0 ?a1) (ty-split-lanes (clif-type ?a0)))
  ((uwiden_high ?a0) (ty-merge-lanes (clif-type ?a0)))
  ((uwiden_low ?a0) (ty-merge-lanes (clif-type ?a0)))
  ((vall_true ?a0) 'i8)
  ((vany_true ?a0) 'i8)
  ((vconst (?ty) ?a1) ?ty)
  ((vhigh_bits (?ty) ?a1) ?ty)
  ((x86_cvtt2dq (?ty) ?a1) ?ty)
  ((x86_pmaddubsw ?a0 ?a1) 'i16x8)
  ((x86_pmulhrsw ?a0 ?a1) (clif-type ?a0))
  ((x86_pshufb ?a0 ?a1) 'i8x16)
  ((param (?ty) ?name) ?ty))

(defun fixed-clif-type (op)
  "Result type of OP, an opcode whose result type is fixed."
  (case op
    (f128const 'f128)
    (f16const 'f16)
    (f32const 'f32)
    (f64const 'f64)
    (fvdemote 'f32x4)
    (fvpromote_low 'f64x2)
    (shuffle 'i8x16)
    (sload16x4 'i32x4)
    (sload32 'i64)
    (sload32x2 'i64x2)
    (sload8x8 'i16x8)
    (swizzle 'i8x16)
    (uload16x4 'i32x4)
    (uload32 'i64)
    (uload32x2 'i64x2)
    (uload8x8 'i16x8)
    (vall_true 'i8)
    (vany_true 'i8)
    (x86_pmaddubsw 'i16x8)
    (x86_pshufb 'i8x16)))

(defparameter +typed-term-ops+
  '(bitcast bmask dynamic_stack_addr fcvt_from_sint fcvt_from_uint fcvt_to_sint_sat fcvt_to_uint_sat fdemote
    fpromote func_addr get_exception_handler_address get_frame_pointer get_return_address get_stack_pointer iconst ireduce
    load scalar_to_vector sextend sload16 sload8 splat stack_addr symbol_value
    tls_value uextend uload16 uload8 vconst vhigh_bits x86_cvtt2dq param)
  "Opcodes whose terms carry their result type as the first argument.")

;;; Internal ISLE constructors whose arguments and result are primitive.

(defun decompose-intcc (?arg0)
  "ISLE constructor `decompose_intcc` (icmp.isle)."
  (case ?arg0
    (eq 1)
    ((ult slt) 2)
    ((ule sle) 3)
    ((ugt sgt) 4)
    ((uge sge) 5)
    (ne 6)
    (t (error "No rule of decompose_intcc matched"))))

(defun i64-is-any-sign-power-of-two (?arg0)
  "ISLE constructor `i64_is_any_sign_power_of_two` (prelude_opt.isle)."
  (cond ((u64-is-power-of-two (i64-cast-unsigned ?arg0)) t)
        ((i64-is-negative-power-of-two ?arg0) t)
        (t nil)))

(defun i64-is-negative-power-of-two (?arg0)
  "ISLE constructor `i64_is_negative_power_of_two` (prelude_opt.isle)."
  (cond (t (u64-is-power-of-two (i64-cast-unsigned (i64-wrapping-neg ?arg0))))))

(defun intcc-comparable (?arg0 ?arg1)
  "ISLE partial constructor `intcc_comparable` (icmp.isle)."
  (block intcc-comparable
    (let ((?a0 (u64-and (intcc-class ?arg0) (intcc-class ?arg1))))
      (when-let* ((?x1 (match-u64-matches-non-zero ?a0)))
        (return-from intcc-comparable (values (u64-eq 2 ?a0) t))))
    (values nil nil)))

(defun intcc-class (?arg0)
  "ISLE constructor `intcc_class` (icmp.isle)."
  (case ?arg0
    ((ult ule ugt uge) 1)
    ((slt sle sgt sge) 2)
    ((eq ne) 3)
    (t (error "No rule of intcc_class matched"))))

(defun shift-amt-to-type (?arg0)
  "ISLE partial constructor `shift_amt_to_type` (shifts.isle)."
  (cond ((eql ?arg0 8) 'i8) ((eql ?arg0 16) 'i16) ((eql ?arg0 32) 'i32) (t nil)))

(defun splat16 (?arg0)
  "ISLE constructor `splat16` (cprop.isle)."
  (cond (t (splat32 (u64-or ?arg0 (u64-shl ?arg0 16))))))

(defun splat32 (?arg0)
  "ISLE constructor `splat32` (cprop.isle)."
  (cond (t (splat64 (u64-or ?arg0 (u64-shl ?arg0 32))))))

(defun splat8 (?arg0)
  "ISLE constructor `splat8` (cprop.isle)."
  (cond (t (splat16 (u64-or ?arg0 (u64-shl ?arg0 8))))))

(defun ty-shift-mask (?arg0)
  "ISLE constructor `ty_shift_mask` (prelude.isle)."
  (cond (t (u64-sub (ty-bits (lane-type ?arg0)) 1))))


;;;; Translated from Cranelift's cranelift/codegen/src/opts/arithmetic.isle.

(defrw* arithmetic
  ;; ISLE: (rule iadd_x_plus_zero (simplify (iadd ty x (all_zero ty))) (subsume x))
  ((iadd ?x (?op0 (?ty) 0))
   ?x
   :guard (member ?op0 '(iconst vconst)))
  ((iadd ?x (?op1 0))
   ?x
   :guard (member ?op1 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (isub ty x (all_zero ty))) (subsume x))
  ((isub ?x (?op0 (?ty) 0))
   ?x
   :guard (member ?op0 '(iconst vconst)))
  ((isub ?x (?op1 0))
   ?x
   :guard (member ?op1 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (isub ty (all_zero ty) x)) (ineg ty x))
  ((isub (?op0 (?ty) 0) ?x)
   (ineg ?x)
   :guard (member ?op0 '(iconst vconst)))
  ((isub (?op1 0) ?x)
   (ineg ?x)
   :guard (member ?op1 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (iadd ty x (ineg ty y))) (isub ty x y))
  ((iadd ?x (ineg ?y))
   (isub ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (ineg ty y) x)) (isub ty x y))
  ((iadd (ineg ?y) ?x)
   (isub ?x ?y))

  ;; ISLE: (rule (simplify (ineg ty (isub ty y x))) (isub ty x y))
  ((ineg (isub ?y ?x))
   (isub ?x ?y))

  ;; ISLE: (rule (simplify (isub ty x (ineg ty y))) (iadd ty x y))
  ((isub ?x (ineg ?y))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (ineg ty (ineg ty x))) (subsume x))
  ((ineg (ineg ?x))
   ?x)

  ;; ISLE: (rule (simplify (imul ty (ineg ty x) (ineg ty y))) (subsume (imul ty x y)))
  ((imul (ineg ?x) (ineg ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (imul ?x ?y)))))

  ;; ISLE: (rule (simplify (iabs ty (ineg ty x))) (iabs ty x))
  ((iabs (ineg ?x))
   (iabs ?x))

  ;; ISLE: (rule (simplify (iabs ty inner @ (iabs ty x))) (subsume inner))
  ((iabs (iabs ?x))
   (iabs ?x))

  ;; ISLE: (rule (simplify (isub ty x x)) (subsume (all_zero ty)))
  ((isub ?x ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty0)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify (imul ty x (iconst_u ty 1))) (subsume x))
  ((imul ?x (iconst (?ty) 1))
   ?x)

  ;; ISLE: (rule (simplify (imul ty _ zero @ (all_zero ty))) (subsume zero))
  ((imul ?_0 (?op1 (?ty) 0))
   (?op1 (?ty) 0)
   :guard (member ?op1 '(iconst vconst)))
  ((imul ?_0 (?op2 0))
   (?op2 0)
   :guard (member ?op2 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (imul ty x (iconst_s ty -1))) (ineg ty x))
  ((imul ?x (iconst (?ty) (?imm0)))
   (ineg ?x)
   :guard (eql (i64-sextend-imm64 ?ty ?imm0) -1))

  ;; ISLE: (rule (simplify (iadd ty (bnot ty x) (iconst_u ty 1))) (ineg ty x))
  ((iadd (bnot ?x) (iconst (?ty1) 1))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql ?ty1 ?ty0) (yield-rewrite (ineg ?x)))))

  ;; ISLE: (rule (simplify (bnot ty (isub ty x (iconst_s ty 1)))) (ineg ty x))
  ((bnot (isub ?x (iconst (?ty) (?imm0))))
   (ineg ?x)
   :guard (eql (i64-sextend-imm64 ?ty ?imm0) 1))

  ;; ISLE: (rule (simplify (bnot ty (iadd ty x (iconst_s ty -1)))) (ineg ty x))
  ((bnot (iadd ?x (iconst (?ty) (?imm0))))
   (ineg ?x)
   :guard (eql (i64-sextend-imm64 ?ty ?imm0) -1))

  ;; ISLE: (rule (simplify_skeleton (sdiv x (iconst_s ty 1))) x)
  ((sdiv ?x (iconst (?ty) (?imm0)))
   ?x
   :guard (eql (i64-sextend-imm64 ?ty ?imm0) 1))

  ;; ISLE: (rule (simplify_skeleton (udiv x (iconst_u ty 1))) x)
  ((udiv ?x (iconst ?ty 1))
   ?x)

  ;; ISLE: (rule (simplify_skeleton (udiv x (iconst_u ty (u64_extract_power_of_two d)))) (ushr ty x
  ;; ISLE:     (iconst_u ty (u64_ilog2 d))))
  ((udiv ?x (iconst (?ty) (?k0)))
   :eval
   (when-let* ((?x1 (match-u64-matches-power-of-two ?k0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty)))
         (let ((?c (u64-ilog2 ?k0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (when (u64-lt-eq ?c (ty-umax ?x3))
               (let ((?v4 (imm64 ?c))) (yield-rewrite (ushr ?x (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0)))
       (when (eq ?ty 'i128)
         (let ((?c (u64-ilog2 ?k0)))
           (when (u64-lt-eq ?c (ty-umax 'i64))
             (let ((?v5 (imm64 ?c))) (yield-rewrite (ushr ?x (uextend i128 (iconst i64 (?v5)))))))
           (return-from c0)))
       (when-let* ((?x6 (match-ty-int ?ty))
                   (?x7 (match-fits-in-64 ?x6)))
         (let ((?c (u64-ilog2 ?k0)))
           (when (u64-lt-eq ?c (ty-umax ?x7))
             (let ((?v8 (imm64 ?c))) (yield-rewrite (ushr ?x (iconst (?x7) (?v8)))))))))))

  ;; ISLE: (rule (simplify_skeleton (sdiv x (iconst_u ty (u64_extract_power_of_two d)))) (if-let true
  ;; ISLE:     (u64_gt d 1)) (if-let true (u32_lt (u64_trailing_zeros d) (u32_sub (ty_bits ty) 1))) (let
  ;; ISLE:     ((k u32 (u64_trailing_zeros d)) (t1 Value (sshr ty x (iconst_u ty (u32_sub k 1)))) (t2 Value
  ;; ISLE:     (ushr ty t1 (iconst_u ty (u32_sub (ty_bits ty) k)))) (t3 Value (iadd ty x t2)) (t4 Value
  ;; ISLE:     (sshr ty t3 (iconst_s ty k)))) t4))
  ((sdiv ?x (iconst (?ty) (?k0)))
   :eval
   (when-let* ((?x1 (match-u64-matches-power-of-two ?k0)))
     (when (and (u64-gt ?k0 1) (u32-lt (u64-trailing-zeros ?k0) (u32-sub (ty-bits ?ty) 1)))
       (let ((?k (u64-trailing-zeros ?k0)))
         (block c0
           (when-let* ((?x2 (match-ty-vec128 ?ty)))
             (let ((?c (u32-sub ?k 1)))
               (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
                 (when (u64-lt-eq ?c (ty-umax ?x3))
                   (let* ((?v4 (imm64 ?c))
                          (?c (u32-sub (ty-bits ?ty) ?k)))
                     (when-let* ((?x5 (match-ty-int (lane-type ?ty))))
                       (when (u64-lt-eq ?c (ty-umax ?x5))
                         (let ((?v6 (imm64 ?c)))
                           (when-let* ((?x7 (match-ty-int (lane-type ?ty))))
                             (let* ((?c_masked (u64-and (i64-cast-unsigned ?k) (ty-umax ?x7)))
                                    (?c_reextended (i64-sextend-u64 ?x7 ?c_masked)))
                               (when (i64-eq ?k ?c_reextended)
                                 (let ((?v8 (imm64 ?c_masked)))
                                   (yield-rewrite
                                     (sshr (iadd ?x (ushr (sshr ?x (splat (?x2) (iconst (?x3) (?v4)))) (splat (?ty) (iconst (?x5) (?v6))))) (splat (?ty) (iconst (?x7) (?v8)))))))))))))))
               (return-from c0)))
           (when (eq ?ty 'i128)
             (let ((?c (u32-sub ?k 1)))
               (when (u64-lt-eq ?c (ty-umax 'i64))
                 (let* ((?v9 (imm64 ?c))
                        (?c (u32-sub (ty-bits ?ty) ?k)))
                   (when (u64-lt-eq ?c (ty-umax 'i64))
                     (let* ((?v10 (imm64 ?c))
                            (?c_masked (u64-and (i64-cast-unsigned ?k) (ty-umax 'i64)))
                            (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                       (when (i64-eq ?k ?c_reextended)
                         (let ((?v11 (imm64 ?c_masked)))
                           (yield-rewrite
                             (sshr (iadd ?x (ushr (sshr ?x (uextend i128 (iconst i64 (?v9)))) (uextend i128 (iconst i64 (?v10))))) (sextend i128 (iconst i64 (?v11)))))))))))
               (return-from c0)))
           (when-let* ((?x12 (match-ty-int ?ty))
                       (?x13 (match-fits-in-64 ?x12)))
             (let ((?c (u32-sub ?k 1)))
               (when (u64-lt-eq ?c (ty-umax ?x13))
                 (let ((?v14 (imm64 ?c)))
                   (block c11
                     (when (eq ?ty 'i128)
                       (let ((?c (u32-sub (ty-bits ?ty) ?k)))
                         (when (u64-lt-eq ?c (ty-umax 'i64))
                           (let* ((?v15 (imm64 ?c))
                                  (?c_masked (u64-and (i64-cast-unsigned ?k) (ty-umax 'i64)))
                                  (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                             (when (i64-eq ?k ?c_reextended)
                               (let ((?v16 (imm64 ?c_masked)))
                                 (yield-rewrite
                                   (sshr (iadd ?x (ushr (sshr ?x (iconst (?x13) (?v14))) (uextend i128 (iconst i64 (?v15))))) (sextend i128 (iconst i64 (?v16)))))))))
                         (return-from c11)))
                     (when-let* ((?x17 (match-fits-in-64 ?ty)))
                       (let ((?c (u32-sub (ty-bits ?ty) ?k)))
                         (when (u64-lt-eq ?c (ty-umax ?x17))
                           (let* ((?v18 (imm64 ?c))
                                  (?c_masked (u64-and (i64-cast-unsigned ?k) (ty-umax ?ty)))
                                  (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
                             (when (i64-eq ?k ?c_reextended)
                               (let ((?v19 (imm64 ?c_masked)))
                                 (yield-rewrite
                                   (sshr (iadd ?x (ushr (sshr ?x (iconst (?x13) (?v14))) (iconst (?x17) (?v18)))) (iconst (?ty) (?v19))))))))))))))))))))

  ;; ISLE: (rule (simplify_skeleton (sdiv x (iconst_s ty d))) (if-let true (i64_is_negative_power_of_two
  ;; ISLE:     d)) (if-let true (i64_ne d -1)) (let ((k u32 (i64_trailing_zeros d)) (t1 Value (sshr ty x
  ;; ISLE:     (iconst_u ty (u32_sub k 1)))) (t2 Value (ushr ty t1 (iconst_u ty (u32_sub (ty_bits ty) k))))
  ;; ISLE:     (t3 Value (iadd ty x t2)) (t4 Value (sshr ty t3 (iconst_s ty k))) (t5 Value (ineg ty t4)))
  ;; ISLE:     t5))
  ((sdiv ?x (iconst (?ty) (?imm0)))
   :eval
   (let ((?d (i64-sextend-imm64 ?ty ?imm0)))
     (when (and (i64-is-negative-power-of-two ?d) (i64-ne ?d -1))
       (let ((?k (i64-trailing-zeros ?d)))
         (block c0
           (when-let* ((?x1 (match-ty-vec128 ?ty)))
             (let ((?c (u32-sub ?k 1)))
               (when-let* ((?x2 (match-ty-int (lane-type ?x1))))
                 (when (u64-lt-eq ?c (ty-umax ?x2))
                   (let* ((?v3 (imm64 ?c))
                          (?c (u32-sub (ty-bits ?ty) ?k)))
                     (when-let* ((?x4 (match-ty-int (lane-type ?ty))))
                       (when (u64-lt-eq ?c (ty-umax ?x4))
                         (let ((?v5 (imm64 ?c)))
                           (when-let* ((?x6 (match-ty-int (lane-type ?ty))))
                             (let* ((?c_masked (u64-and (i64-cast-unsigned ?k) (ty-umax ?x6)))
                                    (?c_reextended (i64-sextend-u64 ?x6 ?c_masked)))
                               (when (i64-eq ?k ?c_reextended)
                                 (let ((?v7 (imm64 ?c_masked)))
                                   (yield-rewrite
                                     (ineg (sshr (iadd ?x (ushr (sshr ?x (splat (?x1) (iconst (?x2) (?v3)))) (splat (?ty) (iconst (?x4) (?v5))))) (splat (?ty) (iconst (?x6) (?v7))))))))))))))))
               (return-from c0)))
           (when (eq ?ty 'i128)
             (let ((?c (u32-sub ?k 1)))
               (when (u64-lt-eq ?c (ty-umax 'i64))
                 (let* ((?v8 (imm64 ?c))
                        (?c (u32-sub (ty-bits ?ty) ?k)))
                   (when (u64-lt-eq ?c (ty-umax 'i64))
                     (let* ((?v9 (imm64 ?c))
                            (?c_masked (u64-and (i64-cast-unsigned ?k) (ty-umax 'i64)))
                            (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                       (when (i64-eq ?k ?c_reextended)
                         (let ((?v10 (imm64 ?c_masked)))
                           (yield-rewrite
                             (ineg (sshr (iadd ?x (ushr (sshr ?x (uextend i128 (iconst i64 (?v8)))) (uextend i128 (iconst i64 (?v9))))) (sextend i128 (iconst i64 (?v10))))))))))))
               (return-from c0)))
           (when-let* ((?x11 (match-ty-int ?ty))
                       (?x12 (match-fits-in-64 ?x11)))
             (let ((?c (u32-sub ?k 1)))
               (when (u64-lt-eq ?c (ty-umax ?x12))
                 (let ((?v13 (imm64 ?c)))
                   (block c11
                     (when (eq ?ty 'i128)
                       (let ((?c (u32-sub (ty-bits ?ty) ?k)))
                         (when (u64-lt-eq ?c (ty-umax 'i64))
                           (let* ((?v14 (imm64 ?c))
                                  (?c_masked (u64-and (i64-cast-unsigned ?k) (ty-umax 'i64)))
                                  (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                             (when (i64-eq ?k ?c_reextended)
                               (let ((?v15 (imm64 ?c_masked)))
                                 (yield-rewrite
                                   (ineg (sshr (iadd ?x (ushr (sshr ?x (iconst (?x12) (?v13))) (uextend i128 (iconst i64 (?v14))))) (sextend i128 (iconst i64 (?v15))))))))))
                         (return-from c11)))
                     (when-let* ((?x16 (match-fits-in-64 ?ty)))
                       (let ((?c (u32-sub (ty-bits ?ty) ?k)))
                         (when (u64-lt-eq ?c (ty-umax ?x16))
                           (let* ((?v17 (imm64 ?c))
                                  (?c_masked (u64-and (i64-cast-unsigned ?k) (ty-umax ?ty)))
                                  (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
                             (when (i64-eq ?k ?c_reextended)
                               (let ((?v18 (imm64 ?c_masked)))
                                 (yield-rewrite
                                   (ineg (sshr (iadd ?x (ushr (sshr ?x (iconst (?x12) (?v13))) (iconst (?x16) (?v17)))) (iconst (?ty) (?v18)))))))))))))))))))))

  ;; ISLE: (rule (simplify_skeleton (udiv x (iconst_u $I32 (u64_extract_non_zero (u32_from_u64 d)))))
  ;; ISLE:     (if-let false (u32_is_power_of_two d)) (apply_div_const_magic_u32 (Opcode.Udiv) x d))
  ((udiv ?x (iconst i32 (?k0)))
   :eval
   (when-let* ((?x1 (match-u64-matches-non-zero ?k0))
               (?x2 (match-u32-from-u64 ?k0)))
     (when (not (u32-is-power-of-two ?x2))
       (let ((?magic (div-const-magic-u32 ?x2)))
         (when (eq (car ?magic) :u32)
           (let ((?mul_by (nth 1 ?magic)))
             (when (u64-lt-eq ?mul_by (ty-umax 'i32))
               (let ((?v3 (imm64 ?mul_by)))
                 (cond ((and (eq (car ?magic) :u32) (nth 2 ?magic))
                        (when (u64-lt-eq 1 (ty-umax 'i32))
                          (cond ((and (eq (car ?magic) :u32) (eql (nth 3 ?magic) 0))
                                 (yield-rewrite
                                   (iadd (umulhi ?x (iconst i32 (?v3))) (ushr (isub ?x (umulhi ?x (iconst i32 (?v3)))) (iconst i32 1)))))
                                ((eq (car ?magic) :u32)
                                 (let ((?a4 (nth 3 ?magic)))
                                   (when-let* ((?x5 (match-u32-matches-non-zero ?a4)))
                                     (let ((?c (u32-sub ?a4 1)))
                                       (when (u64-lt-eq ?c (ty-umax 'i32))
                                         (let ((?v6 (imm64 ?c)))
                                           (yield-rewrite
                                             (ushr (iadd (umulhi ?x (iconst i32 (?v3))) (ushr (isub ?x (umulhi ?x (iconst i32 (?v3)))) (iconst i32 1))) (iconst i32 (?v6)))))))))))))
                       ((and (eq (car ?magic) :u32) (not (nth 2 ?magic)))
                        (let ((?shift_by (nth 3 ?magic)))
                          (when (u64-lt-eq ?shift_by (ty-umax 'i32))
                            (let ((?v7 (imm64 ?shift_by)))
                              (yield-rewrite (ushr (umulhi ?x (iconst i32 (?v3))) (iconst i32 (?v7)))))))))))))))))

  ;; ISLE: (rule (simplify_skeleton (udiv x (iconst_u $I64 (u64_extract_non_zero d)))) (if-let false
  ;; ISLE:     (u64_is_power_of_two d)) (apply_div_const_magic_u64 (Opcode.Udiv) x d))
  ((udiv ?x (iconst i64 (?k0)))
   :eval
   (when-let* ((?x1 (match-u64-matches-non-zero ?k0)))
     (when (not (u64-is-power-of-two ?k0))
       (let ((?magic (div-const-magic-u64 ?k0)))
         (when (eq (car ?magic) :u64)
           (let ((?mul_by (nth 1 ?magic)))
             (when (u64-lt-eq ?mul_by (ty-umax 'i64))
               (let ((?v2 (imm64 ?mul_by)))
                 (cond ((and (eq (car ?magic) :u64) (nth 2 ?magic))
                        (when (u64-lt-eq 1 (ty-umax 'i64))
                          (cond ((and (eq (car ?magic) :u64) (eql (nth 3 ?magic) 0))
                                 (yield-rewrite
                                   (iadd (umulhi ?x (iconst i64 (?v2))) (ushr (isub ?x (umulhi ?x (iconst i64 (?v2)))) (iconst i64 1)))))
                                ((eq (car ?magic) :u64)
                                 (let ((?a3 (nth 3 ?magic)))
                                   (when-let* ((?x4 (match-u32-matches-non-zero ?a3)))
                                     (let ((?c (u64-sub ?a3 1)))
                                       (when (u64-lt-eq ?c (ty-umax 'i64))
                                         (let ((?v5 (imm64 ?c)))
                                           (yield-rewrite
                                             (ushr (iadd (umulhi ?x (iconst i64 (?v2))) (ushr (isub ?x (umulhi ?x (iconst i64 (?v2)))) (iconst i64 1))) (iconst i64 (?v5)))))))))))))
                       ((and (eq (car ?magic) :u64) (not (nth 2 ?magic)))
                        (let ((?shift_by (nth 3 ?magic)))
                          (when (u64-lt-eq ?shift_by (ty-umax 'i64))
                            (let ((?v6 (imm64 ?shift_by)))
                              (yield-rewrite (ushr (umulhi ?x (iconst i64 (?v2))) (iconst i64 (?v6)))))))))))))))))

  ;; ISLE: (rule (simplify_skeleton (udiv x (iconst_u (ty_int (fits_in_16 ty)) (u64_extract_non_zero
  ;; ISLE:     (u32_from_u64 d))))) (if-let false (u32_is_power_of_two d)) (ireduce ty
  ;; ISLE:     (apply_div_const_magic_u32 (Opcode.Udiv) (uextend $I32 x) d)))
  ((udiv ?x (iconst (?k0) (?k3)))
   :eval
   (when-let* ((?x1 (match-ty-int ?k0))
               (?x2 (match-fits-in-16 ?x1))
               (?x4 (match-u64-matches-non-zero ?k3))
               (?x5 (match-u32-from-u64 ?k3)))
     (when (not (u32-is-power-of-two ?x5))
       (let ((?magic (div-const-magic-u32 ?x5)))
         (when (eq (car ?magic) :u32)
           (let ((?mul_by (nth 1 ?magic)))
             (when (u64-lt-eq ?mul_by (ty-umax 'i32))
               (let ((?v6 (imm64 ?mul_by)))
                 (cond ((and (eq (car ?magic) :u32) (nth 2 ?magic))
                        (when (u64-lt-eq 1 (ty-umax 'i32))
                          (cond ((and (eq (car ?magic) :u32) (eql (nth 3 ?magic) 0))
                                 (yield-rewrite
                                   (ireduce (?x2) (iadd (umulhi (uextend i32 ?x) (iconst i32 (?v6))) (ushr (isub (uextend i32 ?x) (umulhi (uextend i32 ?x) (iconst i32 (?v6)))) (iconst i32 1))))))
                                ((eq (car ?magic) :u32)
                                 (let ((?a7 (nth 3 ?magic)))
                                   (when-let* ((?x8 (match-u32-matches-non-zero ?a7)))
                                     (let ((?c (u32-sub ?a7 1)))
                                       (when (u64-lt-eq ?c (ty-umax 'i32))
                                         (let ((?v9 (imm64 ?c)))
                                           (yield-rewrite
                                             (ireduce (?x2) (ushr (iadd (umulhi (uextend i32 ?x) (iconst i32 (?v6))) (ushr (isub (uextend i32 ?x) (umulhi (uextend i32 ?x) (iconst i32 (?v6)))) (iconst i32 1))) (iconst i32 (?v9))))))))))))))
                       ((and (eq (car ?magic) :u32) (not (nth 2 ?magic)))
                        (let ((?shift_by (nth 3 ?magic)))
                          (when (u64-lt-eq ?shift_by (ty-umax 'i32))
                            (let ((?v10 (imm64 ?shift_by)))
                              (yield-rewrite
                                (ireduce (?x2) (ushr (umulhi (uextend i32 ?x) (iconst i32 (?v6))) (iconst i32 (?v10))))))))))))))))))

  ;; ISLE: (rule (simplify_skeleton (sdiv x (iconst_s $I32 (i64_extract_non_zero (i32_from_i64 d)))))
  ;; ISLE:     (if-let false (i64_is_any_sign_power_of_two d)) (apply_div_const_magic_s32 (Opcode.Sdiv) x
  ;; ISLE:     d))
  ((sdiv ?x (iconst i32 (?imm0)))
   :eval
   (let ((?a1 (i64-sextend-imm64 'i32 ?imm0)))
     (when-let* ((?x2 (match-i64-matches-non-zero ?a1))
                 (?x3 (match-i32-from-i64 ?a1)))
       (when (not (i64-is-any-sign-power-of-two ?x3))
         (let ((?magic (div-const-magic-s32 ?x3)))
           (when (eq (car ?magic) :s32)
             (let* ((?mul_by (nth 1 ?magic))
                    (?c_masked (u64-and (i64-cast-unsigned ?mul_by) (ty-umax 'i32)))
                    (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
               (when (i64-eq ?mul_by ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked)))
                   (block c3
                     (when (eq (car ?magic) :s32)
                       (let ((?mul_by (nth 1 ?magic)))
                         (when (and (i32-gt ?x3 0) (i32-lt ?mul_by 0))
                           (when (eq (car ?magic) :s32)
                             (let* ((?shift_by (nth 2 ?magic))
                                    (?c_masked (u64-and (i64-cast-unsigned ?shift_by) (ty-umax 'i32)))
                                    (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                               (when (i64-eq ?shift_by ?c_reextended)
                                 (let* ((?v5 (imm64 ?c_masked))
                                        (?c_masked (u64-and (i64-cast-unsigned 31) (ty-umax 'i32)))
                                        (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                                   (when (i64-eq 31 ?c_reextended)
                                     (let ((?v6 (imm64 ?c_masked)))
                                       (yield-rewrite
                                         (iadd (sshr (iadd (smulhi ?x (iconst i32 (?v4))) ?x) (iconst i32 (?v5))) (ushr (sshr (iadd (smulhi ?x (iconst i32 (?v4))) ?x) (iconst i32 (?v5))) (iconst i32 (?v6)))))))))))
                           (return-from c3))))
                     (when (eq (car ?magic) :s32)
                       (let ((?mul_by (nth 1 ?magic)))
                         (when (and (i32-lt ?x3 0) (i32-gt ?mul_by 0))
                           (when (eq (car ?magic) :s32)
                             (let* ((?shift_by (nth 2 ?magic))
                                    (?c_masked (u64-and (i64-cast-unsigned ?shift_by) (ty-umax 'i32)))
                                    (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                               (when (i64-eq ?shift_by ?c_reextended)
                                 (let* ((?v7 (imm64 ?c_masked))
                                        (?c_masked (u64-and (i64-cast-unsigned 31) (ty-umax 'i32)))
                                        (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                                   (when (i64-eq 31 ?c_reextended)
                                     (let ((?v8 (imm64 ?c_masked)))
                                       (yield-rewrite
                                         (iadd (sshr (isub (smulhi ?x (iconst i32 (?v4))) ?x) (iconst i32 (?v7))) (ushr (sshr (isub (smulhi ?x (iconst i32 (?v4))) ?x) (iconst i32 (?v7))) (iconst i32 (?v8)))))))))))
                           (return-from c3))))
                     (when (eq (car ?magic) :s32)
                       (let* ((?shift_by (nth 2 ?magic))
                              (?c_masked (u64-and (i64-cast-unsigned ?shift_by) (ty-umax 'i32)))
                              (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                         (when (i64-eq ?shift_by ?c_reextended)
                           (let* ((?v9 (imm64 ?c_masked))
                                  (?c_masked (u64-and (i64-cast-unsigned 31) (ty-umax 'i32)))
                                  (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                             (when (i64-eq 31 ?c_reextended)
                               (let ((?v10 (imm64 ?c_masked)))
                                 (yield-rewrite
                                   (iadd (sshr (smulhi ?x (iconst i32 (?v4))) (iconst i32 (?v9))) (ushr (sshr (smulhi ?x (iconst i32 (?v4))) (iconst i32 (?v9))) (iconst i32 (?v10)))))))))))))))))))))

  ;; ISLE: (rule (simplify_skeleton (sdiv x (iconst_s $I64 (i64_extract_non_zero d)))) (if-let false
  ;; ISLE:     (i64_is_any_sign_power_of_two d)) (apply_div_const_magic_s64 (Opcode.Sdiv) x d))
  ((sdiv ?x (iconst i64 (?imm0)))
   :eval
   (let ((?a1 (i64-sextend-imm64 'i64 ?imm0)))
     (when-let* ((?x2 (match-i64-matches-non-zero ?a1)))
       (when (not (i64-is-any-sign-power-of-two ?a1))
         (let ((?magic (div-const-magic-s64 ?a1)))
           (when (eq (car ?magic) :s64)
             (let* ((?mul_by (nth 1 ?magic))
                    (?c_masked (u64-and (i64-cast-unsigned ?mul_by) (ty-umax 'i64)))
                    (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
               (when (i64-eq ?mul_by ?c_reextended)
                 (let ((?v3 (imm64 ?c_masked)))
                   (block c3
                     (when (eq (car ?magic) :s64)
                       (let ((?mul_by (nth 1 ?magic)))
                         (when (and (i64-gt ?a1 0) (i64-lt ?mul_by 0))
                           (when (eq (car ?magic) :s64)
                             (let* ((?shift_by (nth 2 ?magic))
                                    (?c_masked (u64-and (i64-cast-unsigned ?shift_by) (ty-umax 'i64)))
                                    (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                               (when (i64-eq ?shift_by ?c_reextended)
                                 (let* ((?v4 (imm64 ?c_masked))
                                        (?c_masked (u64-and (i64-cast-unsigned 63) (ty-umax 'i64)))
                                        (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                                   (when (i64-eq 63 ?c_reextended)
                                     (let ((?v5 (imm64 ?c_masked)))
                                       (yield-rewrite
                                         (iadd (sshr (iadd (smulhi ?x (iconst i64 (?v3))) ?x) (iconst i64 (?v4))) (ushr (sshr (iadd (smulhi ?x (iconst i64 (?v3))) ?x) (iconst i64 (?v4))) (iconst i64 (?v5)))))))))))
                           (return-from c3))))
                     (when (eq (car ?magic) :s64)
                       (let ((?mul_by (nth 1 ?magic)))
                         (when (and (i64-lt ?a1 0) (i64-gt ?mul_by 0))
                           (when (eq (car ?magic) :s64)
                             (let* ((?shift_by (nth 2 ?magic))
                                    (?c_masked (u64-and (i64-cast-unsigned ?shift_by) (ty-umax 'i64)))
                                    (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                               (when (i64-eq ?shift_by ?c_reextended)
                                 (let* ((?v6 (imm64 ?c_masked))
                                        (?c_masked (u64-and (i64-cast-unsigned 63) (ty-umax 'i64)))
                                        (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                                   (when (i64-eq 63 ?c_reextended)
                                     (let ((?v7 (imm64 ?c_masked)))
                                       (yield-rewrite
                                         (iadd (sshr (isub (smulhi ?x (iconst i64 (?v3))) ?x) (iconst i64 (?v6))) (ushr (sshr (isub (smulhi ?x (iconst i64 (?v3))) ?x) (iconst i64 (?v6))) (iconst i64 (?v7)))))))))))
                           (return-from c3))))
                     (when (eq (car ?magic) :s64)
                       (let* ((?shift_by (nth 2 ?magic))
                              (?c_masked (u64-and (i64-cast-unsigned ?shift_by) (ty-umax 'i64)))
                              (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                         (when (i64-eq ?shift_by ?c_reextended)
                           (let* ((?v8 (imm64 ?c_masked))
                                  (?c_masked (u64-and (i64-cast-unsigned 63) (ty-umax 'i64)))
                                  (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                             (when (i64-eq 63 ?c_reextended)
                               (let ((?v9 (imm64 ?c_masked)))
                                 (yield-rewrite
                                   (iadd (sshr (smulhi ?x (iconst i64 (?v3))) (iconst i64 (?v8))) (ushr (sshr (smulhi ?x (iconst i64 (?v3))) (iconst i64 (?v8))) (iconst i64 (?v9)))))))))))))))))))))

  ;; ISLE: (rule (simplify_skeleton (sdiv x (iconst_s (ty_int (fits_in_16 ty)) (i64_extract_non_zero
  ;; ISLE:     (i32_from_i64 d))))) (if-let false (i64_is_any_sign_power_of_two (i32_into_i64 d))) (ireduce
  ;; ISLE:     ty (apply_div_const_magic_s32 (Opcode.Sdiv) (sextend $I32 x) d)))
  ((sdiv ?x (iconst (?k0) (?imm3)))
   :eval
   (when-let* ((?x1 (match-ty-int ?k0))
               (?x2 (match-fits-in-16 ?x1)))
     (let ((?a4 (i64-sextend-imm64 ?k0 ?imm3)))
       (when-let* ((?x5 (match-i64-matches-non-zero ?a4))
                   (?x6 (match-i32-from-i64 ?a4)))
         (when (not (i64-is-any-sign-power-of-two (i32-into-i64 ?x6)))
           (let ((?magic (div-const-magic-s32 ?x6)))
             (when (eq (car ?magic) :s32)
               (let* ((?mul_by (nth 1 ?magic))
                      (?c_masked (u64-and (i64-cast-unsigned ?mul_by) (ty-umax 'i32)))
                      (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                 (when (i64-eq ?mul_by ?c_reextended)
                   (let ((?v7 (imm64 ?c_masked)))
                     (block c3
                       (when (eq (car ?magic) :s32)
                         (let ((?mul_by (nth 1 ?magic)))
                           (when (and (i32-gt ?x6 0) (i32-lt ?mul_by 0))
                             (when (eq (car ?magic) :s32)
                               (let* ((?shift_by (nth 2 ?magic))
                                      (?c_masked
                                        (u64-and (i64-cast-unsigned ?shift_by) (ty-umax 'i32)))
                                      (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                                 (when (i64-eq ?shift_by ?c_reextended)
                                   (let* ((?v8 (imm64 ?c_masked))
                                          (?c_masked (u64-and (i64-cast-unsigned 31) (ty-umax 'i32)))
                                          (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                                     (when (i64-eq 31 ?c_reextended)
                                       (let ((?v9 (imm64 ?c_masked)))
                                         (yield-rewrite
                                           (ireduce (?x2) (iadd (sshr (iadd (smulhi (sextend i32 ?x) (iconst i32 (?v7))) (sextend i32 ?x)) (iconst i32 (?v8))) (ushr (sshr (iadd (smulhi (sextend i32 ?x) (iconst i32 (?v7))) (sextend i32 ?x)) (iconst i32 (?v8))) (iconst i32 (?v9))))))))))))
                             (return-from c3))))
                       (when (eq (car ?magic) :s32)
                         (let ((?mul_by (nth 1 ?magic)))
                           (when (and (i32-lt ?x6 0) (i32-gt ?mul_by 0))
                             (when (eq (car ?magic) :s32)
                               (let* ((?shift_by (nth 2 ?magic))
                                      (?c_masked
                                        (u64-and (i64-cast-unsigned ?shift_by) (ty-umax 'i32)))
                                      (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                                 (when (i64-eq ?shift_by ?c_reextended)
                                   (let* ((?v10 (imm64 ?c_masked))
                                          (?c_masked (u64-and (i64-cast-unsigned 31) (ty-umax 'i32)))
                                          (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                                     (when (i64-eq 31 ?c_reextended)
                                       (let ((?v11 (imm64 ?c_masked)))
                                         (yield-rewrite
                                           (ireduce (?x2) (iadd (sshr (isub (smulhi (sextend i32 ?x) (iconst i32 (?v7))) (sextend i32 ?x)) (iconst i32 (?v10))) (ushr (sshr (isub (smulhi (sextend i32 ?x) (iconst i32 (?v7))) (sextend i32 ?x)) (iconst i32 (?v10))) (iconst i32 (?v11))))))))))))
                             (return-from c3))))
                       (when (eq (car ?magic) :s32)
                         (let* ((?shift_by (nth 2 ?magic))
                                (?c_masked (u64-and (i64-cast-unsigned ?shift_by) (ty-umax 'i32)))
                                (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                           (when (i64-eq ?shift_by ?c_reextended)
                             (let* ((?v12 (imm64 ?c_masked))
                                    (?c_masked (u64-and (i64-cast-unsigned 31) (ty-umax 'i32)))
                                    (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                               (when (i64-eq 31 ?c_reextended)
                                 (let ((?v13 (imm64 ?c_masked)))
                                   (yield-rewrite
                                     (ireduce (?x2) (iadd (sshr (smulhi (sextend i32 ?x) (iconst i32 (?v7))) (iconst i32 (?v12))) (ushr (sshr (smulhi (sextend i32 ?x) (iconst i32 (?v7))) (iconst i32 (?v12))) (iconst i32 (?v13)))))))))))))))))))))))

  ;; ISLE: (rule (simplify_skeleton (urem x (iconst_u ty 1))) (all_zero ty))
  ((urem ?x (iconst (?ty) 1))
   :eval
   (block c0
     (when-let* ((?x0 (match-ty-vector ?ty))) (yield-rewrite (vconst (?x0) 0)) (return-from c0))
     (when (eq ?ty 'f128) (yield-rewrite (f128const 0)) (return-from c0))
     (when (eq ?ty 'f64) (yield-rewrite (f64const 0)) (return-from c0))
     (when (eq ?ty 'f32) (yield-rewrite (f32const 0)) (return-from c0))
     (when (eq ?ty 'f16) (yield-rewrite (f16const 0)) (return-from c0))
     (when-let* ((?x1 (match-ty-int ?ty)))
       (block c1
         (when (eq ?x1 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
         (when-let* ((?x2 (match-fits-in-64 ?x1))) (yield-rewrite (iconst (?x2) 0)))))))

  ;; ISLE: (rule (simplify_skeleton (srem x (iconst_u ty 1))) (all_zero ty))
  ((srem ?x (iconst (?ty) 1))
   :eval
   (block c0
     (when-let* ((?x0 (match-ty-vector ?ty))) (yield-rewrite (vconst (?x0) 0)) (return-from c0))
     (when (eq ?ty 'f128) (yield-rewrite (f128const 0)) (return-from c0))
     (when (eq ?ty 'f64) (yield-rewrite (f64const 0)) (return-from c0))
     (when (eq ?ty 'f32) (yield-rewrite (f32const 0)) (return-from c0))
     (when (eq ?ty 'f16) (yield-rewrite (f16const 0)) (return-from c0))
     (when-let* ((?x1 (match-ty-int ?ty)))
       (block c1
         (when (eq ?x1 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
         (when-let* ((?x2 (match-fits-in-64 ?x1))) (yield-rewrite (iconst (?x2) 0)))))))

  ;; ISLE: (rule (simplify_skeleton (srem x (iconst_s ty -1))) (all_zero ty))
  ((srem ?x (iconst (?ty) (?imm0)))
   :eval
   (when (eql (i64-sextend-imm64 ?ty ?imm0) -1)
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify_skeleton (urem x (iconst_u ty (u64_extract_power_of_two d)))) (if-let true
  ;; ISLE:     (u64_gt d 1)) (let ((mask Value (iconst_u ty (u64_sub (u64_shl 1 (u64_ilog2 d)) 1)))) (band
  ;; ISLE:     ty x mask)))
  ((urem ?x (iconst (?ty) (?k0)))
   :eval
   (when-let* ((?x1 (match-u64-matches-power-of-two ?k0)))
     (when (u64-gt ?k0 1)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty)))
           (let ((?c (u64-sub (u64-shl 1 (u64-ilog2 ?k0)) 1)))
             (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
               (when (u64-lt-eq ?c (ty-umax ?x3))
                 (let ((?v4 (imm64 ?c))) (yield-rewrite (band ?x (splat (?x2) (iconst (?x3) (?v4))))))))
             (return-from c0)))
         (when (eq ?ty 'i128)
           (let ((?c (u64-sub (u64-shl 1 (u64-ilog2 ?k0)) 1)))
             (when (u64-lt-eq ?c (ty-umax 'i64))
               (let ((?v5 (imm64 ?c))) (yield-rewrite (band ?x (uextend i128 (iconst i64 (?v5)))))))
             (return-from c0)))
         (when-let* ((?x6 (match-ty-int ?ty))
                     (?x7 (match-fits-in-64 ?x6)))
           (let ((?c (u64-sub (u64-shl 1 (u64-ilog2 ?k0)) 1)))
             (when (u64-lt-eq ?c (ty-umax ?x7))
               (let ((?v8 (imm64 ?c))) (yield-rewrite (band ?x (iconst (?x7) (?v8))))))))))))

  ;; ISLE: (rule (simplify_skeleton (srem x d_val @ (iconst_s ty d))) (if-let true
  ;; ISLE:     (i64_is_any_sign_power_of_two d)) (if-let true (i64_ne d 1)) (if-let true (i64_ne d -1))
  ;; ISLE:     (let ((k u32 (i64_trailing_zeros d)) (t1 Value (sshr ty x (iconst_u ty (u32_sub k 1)))) (t2
  ;; ISLE:     Value (ushr ty t1 (iconst_u ty (u32_sub (ty_bits ty) k)))) (t3 Value (iadd ty x t2)) (t4
  ;; ISLE:     Value (band ty t3 (iconst_s ty (i64_wrapping_neg (i64_shl 1 k))))) (t5 Value (isub ty x
  ;; ISLE:     t4))) t5))
  ((srem ?x (iconst (?ty) (?imm0)))
   :eval
   (let ((?d (i64-sextend-imm64 ?ty ?imm0)))
     (when (and (i64-is-any-sign-power-of-two ?d) (i64-ne ?d 1) (i64-ne ?d -1))
       (let ((?k (i64-trailing-zeros ?d)))
         (block c0
           (when-let* ((?x1 (match-ty-vec128 ?ty)))
             (let ((?c (u32-sub ?k 1)))
               (when-let* ((?x2 (match-ty-int (lane-type ?x1))))
                 (when (u64-lt-eq ?c (ty-umax ?x2))
                   (let* ((?v3 (imm64 ?c))
                          (?c (u32-sub (ty-bits ?ty) ?k)))
                     (when-let* ((?x4 (match-ty-int (lane-type ?ty))))
                       (when (u64-lt-eq ?c (ty-umax ?x4))
                         (let* ((?v5 (imm64 ?c))
                                (?c (i64-wrapping-neg (i64-shl 1 ?k))))
                           (when-let* ((?x6 (match-ty-int (lane-type ?ty))))
                             (let* ((?c_masked (u64-and (i64-cast-unsigned ?c) (ty-umax ?x6)))
                                    (?c_reextended (i64-sextend-u64 ?x6 ?c_masked)))
                               (when (i64-eq ?c ?c_reextended)
                                 (let ((?v7 (imm64 ?c_masked)))
                                   (yield-rewrite
                                     (isub ?x (band (iadd ?x (ushr (sshr ?x (splat (?x1) (iconst (?x2) (?v3)))) (splat (?ty) (iconst (?x4) (?v5))))) (splat (?ty) (iconst (?x6) (?v7))))))))))))))))
               (return-from c0)))
           (when (eq ?ty 'i128)
             (let ((?c (u32-sub ?k 1)))
               (when (u64-lt-eq ?c (ty-umax 'i64))
                 (let* ((?v8 (imm64 ?c))
                        (?c (u32-sub (ty-bits ?ty) ?k)))
                   (when (u64-lt-eq ?c (ty-umax 'i64))
                     (let* ((?v9 (imm64 ?c))
                            (?c (i64-wrapping-neg (i64-shl 1 ?k)))
                            (?c_masked (u64-and (i64-cast-unsigned ?c) (ty-umax 'i64)))
                            (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                       (when (i64-eq ?c ?c_reextended)
                         (let ((?v10 (imm64 ?c_masked)))
                           (yield-rewrite
                             (isub ?x (band (iadd ?x (ushr (sshr ?x (uextend i128 (iconst i64 (?v8)))) (uextend i128 (iconst i64 (?v9))))) (sextend i128 (iconst i64 (?v10))))))))))))
               (return-from c0)))
           (when-let* ((?x11 (match-ty-int ?ty))
                       (?x12 (match-fits-in-64 ?x11)))
             (let ((?c (u32-sub ?k 1)))
               (when (u64-lt-eq ?c (ty-umax ?x12))
                 (let ((?v13 (imm64 ?c)))
                   (block c11
                     (when (eq ?ty 'i128)
                       (let ((?c (u32-sub (ty-bits ?ty) ?k)))
                         (when (u64-lt-eq ?c (ty-umax 'i64))
                           (let* ((?v14 (imm64 ?c))
                                  (?c (i64-wrapping-neg (i64-shl 1 ?k)))
                                  (?c_masked (u64-and (i64-cast-unsigned ?c) (ty-umax 'i64)))
                                  (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                             (when (i64-eq ?c ?c_reextended)
                               (let ((?v15 (imm64 ?c_masked)))
                                 (yield-rewrite
                                   (isub ?x (band (iadd ?x (ushr (sshr ?x (iconst (?x12) (?v13))) (uextend i128 (iconst i64 (?v14))))) (sextend i128 (iconst i64 (?v15))))))))))
                         (return-from c11)))
                     (when-let* ((?x16 (match-fits-in-64 ?ty)))
                       (let ((?c (u32-sub (ty-bits ?ty) ?k)))
                         (when (u64-lt-eq ?c (ty-umax ?x16))
                           (let* ((?v17 (imm64 ?c))
                                  (?c (i64-wrapping-neg (i64-shl 1 ?k)))
                                  (?c_masked (u64-and (i64-cast-unsigned ?c) (ty-umax ?ty)))
                                  (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
                             (when (i64-eq ?c ?c_reextended)
                               (let ((?v18 (imm64 ?c_masked)))
                                 (yield-rewrite
                                   (isub ?x (band (iadd ?x (ushr (sshr ?x (iconst (?x12) (?v13))) (iconst (?x16) (?v17)))) (iconst (?ty) (?v18)))))))))))))))))))))

  ;; ISLE: (rule (simplify_skeleton (urem x (iconst_u $I32 (u64_extract_non_zero (u32_from_u64 d)))))
  ;; ISLE:     (if-let false (u32_is_power_of_two d)) (apply_div_const_magic_u32 (Opcode.Urem) x d))
  ((urem ?x (iconst i32 (?k0)))
   :eval
   (when-let* ((?x1 (match-u64-matches-non-zero ?k0))
               (?x2 (match-u32-from-u64 ?k0)))
     (when (not (u32-is-power-of-two ?x2))
       (let ((?magic (div-const-magic-u32 ?x2)))
         (when (eq (car ?magic) :u32)
           (let ((?mul_by (nth 1 ?magic)))
             (when (u64-lt-eq ?mul_by (ty-umax 'i32))
               (let ((?v3 (imm64 ?mul_by)))
                 (cond ((and (eq (car ?magic) :u32) (nth 2 ?magic))
                        (when (u64-lt-eq 1 (ty-umax 'i32))
                          (cond ((and (eq (car ?magic) :u32) (eql (nth 3 ?magic) 0))
                                 (when (u64-lt-eq ?x2 (ty-umax 'i32))
                                   (let ((?v4 (imm64 ?x2)))
                                     (yield-rewrite
                                       (isub ?x (imul (iadd (umulhi ?x (iconst i32 (?v3))) (ushr (isub ?x (umulhi ?x (iconst i32 (?v3)))) (iconst i32 1))) (iconst i32 (?v4))))))))
                                ((eq (car ?magic) :u32)
                                 (let ((?a5 (nth 3 ?magic)))
                                   (when-let* ((?x6 (match-u32-matches-non-zero ?a5)))
                                     (let ((?c (u32-sub ?a5 1)))
                                       (when (u64-lt-eq ?c (ty-umax 'i32))
                                         (let ((?v7 (imm64 ?c)))
                                           (when (u64-lt-eq ?x2 (ty-umax 'i32))
                                             (let ((?v8 (imm64 ?x2)))
                                               (yield-rewrite
                                                 (isub ?x (imul (ushr (iadd (umulhi ?x (iconst i32 (?v3))) (ushr (isub ?x (umulhi ?x (iconst i32 (?v3)))) (iconst i32 1))) (iconst i32 (?v7))) (iconst i32 (?v8))))))))))))))))
                       ((and (eq (car ?magic) :u32) (not (nth 2 ?magic)))
                        (let ((?shift_by (nth 3 ?magic)))
                          (when (u64-lt-eq ?shift_by (ty-umax 'i32))
                            (let ((?v9 (imm64 ?shift_by)))
                              (when (u64-lt-eq ?x2 (ty-umax 'i32))
                                (let ((?v10 (imm64 ?x2)))
                                  (yield-rewrite
                                    (isub ?x (imul (ushr (umulhi ?x (iconst i32 (?v3))) (iconst i32 (?v9))) (iconst i32 (?v10))))))))))))))))))))

  ;; ISLE: (rule (simplify_skeleton (urem x (iconst_u $I64 (u64_extract_non_zero d)))) (if-let false
  ;; ISLE:     (u64_is_power_of_two d)) (apply_div_const_magic_u64 (Opcode.Urem) x d))
  ((urem ?x (iconst i64 (?k0)))
   :eval
   (when-let* ((?x1 (match-u64-matches-non-zero ?k0)))
     (when (not (u64-is-power-of-two ?k0))
       (let ((?magic (div-const-magic-u64 ?k0)))
         (when (eq (car ?magic) :u64)
           (let ((?mul_by (nth 1 ?magic)))
             (when (u64-lt-eq ?mul_by (ty-umax 'i64))
               (let ((?v2 (imm64 ?mul_by)))
                 (cond ((and (eq (car ?magic) :u64) (nth 2 ?magic))
                        (when (u64-lt-eq 1 (ty-umax 'i64))
                          (cond ((and (eq (car ?magic) :u64) (eql (nth 3 ?magic) 0))
                                 (when (u64-lt-eq ?k0 (ty-umax 'i64))
                                   (let ((?v3 (imm64 ?k0)))
                                     (yield-rewrite
                                       (isub ?x (imul (iadd (umulhi ?x (iconst i64 (?v2))) (ushr (isub ?x (umulhi ?x (iconst i64 (?v2)))) (iconst i64 1))) (iconst i64 (?v3))))))))
                                ((eq (car ?magic) :u64)
                                 (let ((?a4 (nth 3 ?magic)))
                                   (when-let* ((?x5 (match-u32-matches-non-zero ?a4)))
                                     (let ((?c (u64-sub ?a4 1)))
                                       (when (u64-lt-eq ?c (ty-umax 'i64))
                                         (let ((?v6 (imm64 ?c)))
                                           (when (u64-lt-eq ?k0 (ty-umax 'i64))
                                             (let ((?v7 (imm64 ?k0)))
                                               (yield-rewrite
                                                 (isub ?x (imul (ushr (iadd (umulhi ?x (iconst i64 (?v2))) (ushr (isub ?x (umulhi ?x (iconst i64 (?v2)))) (iconst i64 1))) (iconst i64 (?v6))) (iconst i64 (?v7))))))))))))))))
                       ((and (eq (car ?magic) :u64) (not (nth 2 ?magic)))
                        (let ((?shift_by (nth 3 ?magic)))
                          (when (u64-lt-eq ?shift_by (ty-umax 'i64))
                            (let ((?v8 (imm64 ?shift_by)))
                              (when (u64-lt-eq ?k0 (ty-umax 'i64))
                                (let ((?v9 (imm64 ?k0)))
                                  (yield-rewrite
                                    (isub ?x (imul (ushr (umulhi ?x (iconst i64 (?v2))) (iconst i64 (?v8))) (iconst i64 (?v9))))))))))))))))))))

  ;; ISLE: (rule (simplify_skeleton (srem x (iconst_s $I32 (i64_extract_non_zero (i32_from_i64 d)))))
  ;; ISLE:     (if-let false (i64_is_any_sign_power_of_two d)) (apply_div_const_magic_s32 (Opcode.Srem) x
  ;; ISLE:     d))
  ((srem ?x (iconst i32 (?imm0)))
   :eval
   (let ((?a1 (i64-sextend-imm64 'i32 ?imm0)))
     (when-let* ((?x2 (match-i64-matches-non-zero ?a1))
                 (?x3 (match-i32-from-i64 ?a1)))
       (when (not (i64-is-any-sign-power-of-two ?x3))
         (let ((?magic (div-const-magic-s32 ?x3)))
           (when (eq (car ?magic) :s32)
             (let* ((?mul_by (nth 1 ?magic))
                    (?c_masked (u64-and (i64-cast-unsigned ?mul_by) (ty-umax 'i32)))
                    (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
               (when (i64-eq ?mul_by ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked)))
                   (block c3
                     (when (eq (car ?magic) :s32)
                       (let ((?mul_by (nth 1 ?magic)))
                         (when (and (i32-gt ?x3 0) (i32-lt ?mul_by 0))
                           (when (eq (car ?magic) :s32)
                             (let* ((?shift_by (nth 2 ?magic))
                                    (?c_masked (u64-and (i64-cast-unsigned ?shift_by) (ty-umax 'i32)))
                                    (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                               (when (i64-eq ?shift_by ?c_reextended)
                                 (let* ((?v5 (imm64 ?c_masked))
                                        (?c_masked (u64-and (i64-cast-unsigned 31) (ty-umax 'i32)))
                                        (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                                   (when (i64-eq 31 ?c_reextended)
                                     (let* ((?v6 (imm64 ?c_masked))
                                            (?c_masked
                                              (u64-and (i64-cast-unsigned ?x3) (ty-umax 'i32)))
                                            (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                                       (when (i64-eq ?x3 ?c_reextended)
                                         (let ((?v7 (imm64 ?c_masked)))
                                           (yield-rewrite
                                             (isub ?x (imul (iadd (sshr (iadd (smulhi ?x (iconst i32 (?v4))) ?x) (iconst i32 (?v5))) (ushr (sshr (iadd (smulhi ?x (iconst i32 (?v4))) ?x) (iconst i32 (?v5))) (iconst i32 (?v6)))) (iconst i32 (?v7)))))))))))))
                           (return-from c3))))
                     (when (eq (car ?magic) :s32)
                       (let ((?mul_by (nth 1 ?magic)))
                         (when (and (i32-lt ?x3 0) (i32-gt ?mul_by 0))
                           (when (eq (car ?magic) :s32)
                             (let* ((?shift_by (nth 2 ?magic))
                                    (?c_masked (u64-and (i64-cast-unsigned ?shift_by) (ty-umax 'i32)))
                                    (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                               (when (i64-eq ?shift_by ?c_reextended)
                                 (let* ((?v8 (imm64 ?c_masked))
                                        (?c_masked (u64-and (i64-cast-unsigned 31) (ty-umax 'i32)))
                                        (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                                   (when (i64-eq 31 ?c_reextended)
                                     (let* ((?v9 (imm64 ?c_masked))
                                            (?c_masked
                                              (u64-and (i64-cast-unsigned ?x3) (ty-umax 'i32)))
                                            (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                                       (when (i64-eq ?x3 ?c_reextended)
                                         (let ((?v10 (imm64 ?c_masked)))
                                           (yield-rewrite
                                             (isub ?x (imul (iadd (sshr (isub (smulhi ?x (iconst i32 (?v4))) ?x) (iconst i32 (?v8))) (ushr (sshr (isub (smulhi ?x (iconst i32 (?v4))) ?x) (iconst i32 (?v8))) (iconst i32 (?v9)))) (iconst i32 (?v10)))))))))))))
                           (return-from c3))))
                     (when (eq (car ?magic) :s32)
                       (let* ((?shift_by (nth 2 ?magic))
                              (?c_masked (u64-and (i64-cast-unsigned ?shift_by) (ty-umax 'i32)))
                              (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                         (when (i64-eq ?shift_by ?c_reextended)
                           (let* ((?v11 (imm64 ?c_masked))
                                  (?c_masked (u64-and (i64-cast-unsigned 31) (ty-umax 'i32)))
                                  (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                             (when (i64-eq 31 ?c_reextended)
                               (let* ((?v12 (imm64 ?c_masked))
                                      (?c_masked (u64-and (i64-cast-unsigned ?x3) (ty-umax 'i32)))
                                      (?c_reextended (i64-sextend-u64 'i32 ?c_masked)))
                                 (when (i64-eq ?x3 ?c_reextended)
                                   (let ((?v13 (imm64 ?c_masked)))
                                     (yield-rewrite
                                       (isub ?x (imul (iadd (sshr (smulhi ?x (iconst i32 (?v4))) (iconst i32 (?v11))) (ushr (sshr (smulhi ?x (iconst i32 (?v4))) (iconst i32 (?v11))) (iconst i32 (?v12)))) (iconst i32 (?v13)))))))))))))))))))))))

  ;; ISLE: (rule (simplify_skeleton (srem x (iconst_s $I64 (i64_extract_non_zero d)))) (if-let false
  ;; ISLE:     (i64_is_any_sign_power_of_two d)) (apply_div_const_magic_s64 (Opcode.Srem) x d))
  ((srem ?x (iconst i64 (?imm0)))
   :eval
   (let ((?a1 (i64-sextend-imm64 'i64 ?imm0)))
     (when-let* ((?x2 (match-i64-matches-non-zero ?a1)))
       (when (not (i64-is-any-sign-power-of-two ?a1))
         (let ((?magic (div-const-magic-s64 ?a1)))
           (when (eq (car ?magic) :s64)
             (let* ((?mul_by (nth 1 ?magic))
                    (?c_masked (u64-and (i64-cast-unsigned ?mul_by) (ty-umax 'i64)))
                    (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
               (when (i64-eq ?mul_by ?c_reextended)
                 (let ((?v3 (imm64 ?c_masked)))
                   (block c3
                     (when (eq (car ?magic) :s64)
                       (let ((?mul_by (nth 1 ?magic)))
                         (when (and (i64-gt ?a1 0) (i64-lt ?mul_by 0))
                           (when (eq (car ?magic) :s64)
                             (let* ((?shift_by (nth 2 ?magic))
                                    (?c_masked (u64-and (i64-cast-unsigned ?shift_by) (ty-umax 'i64)))
                                    (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                               (when (i64-eq ?shift_by ?c_reextended)
                                 (let* ((?v4 (imm64 ?c_masked))
                                        (?c_masked (u64-and (i64-cast-unsigned 63) (ty-umax 'i64)))
                                        (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                                   (when (i64-eq 63 ?c_reextended)
                                     (let* ((?v5 (imm64 ?c_masked))
                                            (?c_masked
                                              (u64-and (i64-cast-unsigned ?a1) (ty-umax 'i64)))
                                            (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                                       (when (i64-eq ?a1 ?c_reextended)
                                         (let ((?v6 (imm64 ?c_masked)))
                                           (yield-rewrite
                                             (isub ?x (imul (iadd (sshr (iadd (smulhi ?x (iconst i64 (?v3))) ?x) (iconst i64 (?v4))) (ushr (sshr (iadd (smulhi ?x (iconst i64 (?v3))) ?x) (iconst i64 (?v4))) (iconst i64 (?v5)))) (iconst i64 (?v6)))))))))))))
                           (return-from c3))))
                     (when (eq (car ?magic) :s64)
                       (let ((?mul_by (nth 1 ?magic)))
                         (when (and (i64-lt ?a1 0) (i64-gt ?mul_by 0))
                           (when (eq (car ?magic) :s64)
                             (let* ((?shift_by (nth 2 ?magic))
                                    (?c_masked (u64-and (i64-cast-unsigned ?shift_by) (ty-umax 'i64)))
                                    (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                               (when (i64-eq ?shift_by ?c_reextended)
                                 (let* ((?v7 (imm64 ?c_masked))
                                        (?c_masked (u64-and (i64-cast-unsigned 63) (ty-umax 'i64)))
                                        (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                                   (when (i64-eq 63 ?c_reextended)
                                     (let* ((?v8 (imm64 ?c_masked))
                                            (?c_masked
                                              (u64-and (i64-cast-unsigned ?a1) (ty-umax 'i64)))
                                            (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                                       (when (i64-eq ?a1 ?c_reextended)
                                         (let ((?v9 (imm64 ?c_masked)))
                                           (yield-rewrite
                                             (isub ?x (imul (iadd (sshr (isub (smulhi ?x (iconst i64 (?v3))) ?x) (iconst i64 (?v7))) (ushr (sshr (isub (smulhi ?x (iconst i64 (?v3))) ?x) (iconst i64 (?v7))) (iconst i64 (?v8)))) (iconst i64 (?v9)))))))))))))
                           (return-from c3))))
                     (when (eq (car ?magic) :s64)
                       (let* ((?shift_by (nth 2 ?magic))
                              (?c_masked (u64-and (i64-cast-unsigned ?shift_by) (ty-umax 'i64)))
                              (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                         (when (i64-eq ?shift_by ?c_reextended)
                           (let* ((?v10 (imm64 ?c_masked))
                                  (?c_masked (u64-and (i64-cast-unsigned 63) (ty-umax 'i64)))
                                  (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                             (when (i64-eq 63 ?c_reextended)
                               (let* ((?v11 (imm64 ?c_masked))
                                      (?c_masked (u64-and (i64-cast-unsigned ?a1) (ty-umax 'i64)))
                                      (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                                 (when (i64-eq ?a1 ?c_reextended)
                                   (let ((?v12 (imm64 ?c_masked)))
                                     (yield-rewrite
                                       (isub ?x (imul (iadd (sshr (smulhi ?x (iconst i64 (?v3))) (iconst i64 (?v10))) (ushr (sshr (smulhi ?x (iconst i64 (?v3))) (iconst i64 (?v10))) (iconst i64 (?v11)))) (iconst i64 (?v12)))))))))))))))))))))))

  ;; ISLE: (rule (simplify (imul ty x (iconst_u _ 2))) (iadd ty x x))
  ((imul ?x (iconst (?t0) 2))
   (iadd ?x ?x))

  ;; ISLE: (rule (simplify (imul ty x (iconst _ (imm64_power_of_two c)))) (ishl ty x (iconst ty (imm64
  ;; ISLE:     c))))
  ((imul ?x (iconst (?t0) (?k1)))
   :eval
   (when-let* ((?x2 (match-imm64-power-of-two ?k1)))
     (let ((?v3 (imm64 ?x2))) (yield-rewrite (ishl ?x (iconst (?t0) (?v3)))))))

  ;; ISLE: (rule (simplify (fneg ty (fneg ty x))) (subsume x))
  ((fneg (fneg ?x))
   ?x)

  ;; ISLE: (rule (simplify (fma ty (fneg ty x) (fneg ty y) z)) (fma ty x y z))
  ((fma (fneg ?x) (fneg ?y) ?z)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (fma ?x ?y ?z)))))

  ;; ISLE: (rule fmul_fneg_fneg (simplify (fmul ty (fneg ty x) (fneg ty y))) (fmul ty x y))
  ((fmul (fneg ?x) (fneg ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (fmul ?x ?y)))))

  ;; ISLE: (rule (simplify (sshr ty (imul ty (sextend _ x @ (value_type half_ty)) (sextend _ y @
  ;; ISLE:     (value_type half_ty))) (iconst_u _ k))) (if-let true (ty_equal half_ty (ty_half_width ty)))
  ;; ISLE:     (if-let true (u64_eq k (ty_bits_u64 half_ty))) (sextend ty (smulhi half_ty x y)))
  ((sshr (imul (sextend (?t0) ?x) (sextend ?t2 ?y)) (iconst ?t4 (?k)))
   :eval
   (when-let* ((?ty1 (clif-type ?x))
               (?ty3 (clif-type ?y)))
     (when (eql ?ty3 ?ty1)
       (when-let* ((?r5 (ty-half-width ?t0)))
         (when (and (ty-equal ?ty1 ?r5) (u64-eq ?k (ty-bits-u64 ?ty1)))
           (yield-rewrite (sextend (?t0) (smulhi ?x ?y))))))))

  ;; ISLE: (rule (simplify (ushr ty (imul ty (uextend _ x @ (value_type half_ty)) (uextend _ y @
  ;; ISLE:     (value_type half_ty))) (iconst_u _ k))) (if-let true (ty_equal half_ty (ty_half_width ty)))
  ;; ISLE:     (if-let true (u64_eq k (ty_bits_u64 half_ty))) (uextend ty (umulhi half_ty x y)))
  ((ushr (imul (uextend (?t0) ?x) (uextend ?t2 ?y)) (iconst ?t4 (?k)))
   :eval
   (when-let* ((?ty1 (clif-type ?x))
               (?ty3 (clif-type ?y)))
     (when (eql ?ty3 ?ty1)
       (when-let* ((?r5 (ty-half-width ?t0)))
         (when (and (ty-equal ?ty1 ?r5) (u64-eq ?k (ty-bits-u64 ?ty1)))
           (yield-rewrite (uextend (?t0) (umulhi ?x ?y))))))))

  ;; ISLE: (rule (simplify (fcvt_from_uint ty (uextend _ val))) (fcvt_from_uint ty val))
  ((fcvt_from_uint ?ty (uextend ?t0 ?val))
   (fcvt_from_uint ?ty ?val))

  ;; ISLE: (rule (simplify (fcvt_from_sint ty (sextend _ val))) (fcvt_from_sint ty val))
  ((fcvt_from_sint ?ty (sextend ?t0 ?val))
   (fcvt_from_sint ?ty ?val))

  ;; ISLE: (rule (simplify (iadd ty (bor ty x (iconst ty n)) (iconst ty m))) (if-let m (imm64_neg ty n))
  ;; ISLE:     (band ty x (iconst ty (imm64_not ty n))))
  ((iadd (bor ?x (iconst (?ty) (?n))) (iconst (?ty0) (?m)))
   :eval
   (when (and (eql ?ty0 ?ty) (eql (imm64-neg ?ty ?n) ?m))
     (let ((?v1 (imm64-not ?ty ?n))) (yield-rewrite (band ?x (iconst (?ty) (?v1)))))))

  ;; ISLE: (rule (simplify (isub ty (iadd ty x y) (bor ty x y))) (band ty x y))
  ((isub (iadd ?x ?y) (bor ?x ?y))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (imul ty x (ishl ty (iconst_s ty 1) y))) (ishl ty x y))
  ((imul ?x (ishl (iconst (?ty) (?imm0)) ?y))
   (ishl ?x ?y)
   :guard (eql (i64-sextend-imm64 ?ty ?imm0) 1))

  ;; ISLE: (rule (simplify (iadd ty (isub ty x y) y)) x)
  ((iadd (isub ?x ?y) ?y)
   ?x)

  ;; ISLE: (rule (simplify (iadd ty y (isub ty x y))) x)
  ((iadd ?y (isub ?x ?y))
   ?x)

  ;; ISLE: (rule (simplify (isub ty (iadd ty x y) x)) y)
  ((isub (iadd ?x ?y) ?x)
   ?y)

  ;; ISLE: (rule (simplify (isub ty (iadd ty x y) y)) x)
  ((isub (iadd ?x ?y) ?y)
   ?x)

  ;; ISLE: (rule (simplify (isub ty (isub ty x y) x)) (ineg ty y))
  ((isub (isub ?x ?y) ?x)
   (ineg ?y))

  ;; ISLE: (rule (simplify (ne ty (iconst_u ty1 x) (imul ty1 y (iconst_u ty1 z)))) (if-let 0
  ;; ISLE:     (u64_checked_rem x z)) (if-let 1 (u64_rem z 2)) (ne ty y (iconst ty1 (imm64 (u64_div x
  ;; ISLE:     z)))))
  ((icmp ne (iconst (?ty1) (?x)) (imul ?y (iconst (?ty10) (?z))))
   :eval
   (when (and (eql ?ty10 ?ty1) (eql ?ty10 ?ty1))
     (when-let* ((?r3 (u64-checked-rem ?x ?z)))
       (when (and (eql ?r3 0) (eql (u64-rem ?z 2) 1))
         (let ((?v4 (imm64 (u64-div ?x ?z)))) (yield-rewrite (icmp ne ?y (iconst (?ty1) (?v4)))))))))

  ;; ISLE: (rule (simplify (ne ty (iconst_u ty1 x) (imul ty1 (iconst_u ty1 y) z))) (if-let 0
  ;; ISLE:     (u64_checked_rem x y)) (if-let 1 (u64_rem y 2)) (ne ty z (iconst ty1 (imm64 (u64_div x
  ;; ISLE:     y)))))
  ((icmp ne (iconst (?ty1) (?x)) (imul (iconst (?ty10) (?y)) ?z))
   :eval
   (when (and (eql ?ty10 ?ty1) (eql ?ty10 ?ty1))
     (when-let* ((?r3 (u64-checked-rem ?x ?y)))
       (when (and (eql ?r3 0) (eql (u64-rem ?y 2) 1))
         (let ((?v4 (imm64 (u64-div ?x ?y)))) (yield-rewrite (icmp ne ?z (iconst (?ty1) (?v4)))))))))

  ;; ISLE: (rule (simplify (ne ty (imul ty1 x (iconst_u ty1 y)) (iconst_u ty1 z))) (if-let 0
  ;; ISLE:     (u64_checked_rem z y)) (if-let 1 (u64_rem y 2)) (ne ty x (iconst ty1 (imm64 (u64_div z
  ;; ISLE:     y)))))
  ((icmp ne (imul ?x (iconst (?ty1) (?y))) (iconst (?ty10) (?z)))
   :eval
   (when (eql ?ty10 ?ty1)
     (when-let* ((?r3 (u64-checked-rem ?z ?y)))
       (when (and (eql ?r3 0) (eql (u64-rem ?y 2) 1))
         (let ((?v4 (imm64 (u64-div ?z ?y)))) (yield-rewrite (icmp ne ?x (iconst (?ty1) (?v4)))))))))

  ;; ISLE: (rule (simplify (ne ty (imul ty1 (iconst_u ty1 x) y) (iconst_u ty1 z))) (if-let 0
  ;; ISLE:     (u64_checked_rem z x)) (if-let 1 (u64_rem x 2)) (ne ty y (iconst ty1 (imm64 (u64_div z
  ;; ISLE:     x)))))
  ((icmp ne (imul (iconst (?ty1) (?x)) ?y) (iconst (?ty10) (?z)))
   :eval
   (when (eql ?ty10 ?ty1)
     (when-let* ((?r3 (u64-checked-rem ?z ?x)))
       (when (and (eql ?r3 0) (eql (u64-rem ?x 2) 1))
         (let ((?v4 (imm64 (u64-div ?z ?x)))) (yield-rewrite (icmp ne ?y (iconst (?ty1) (?v4)))))))))

  ;; ISLE: (rule (simplify (eq ty (iconst_u ty1 x) (imul ty1 y (iconst_u ty1 z)))) (if-let 0
  ;; ISLE:     (u64_checked_rem x z)) (if-let 1 (u64_rem z 2)) (eq ty y (iconst ty1 (imm64 (u64_div x
  ;; ISLE:     z)))))
  ((icmp eq (iconst (?ty1) (?x)) (imul ?y (iconst (?ty10) (?z))))
   :eval
   (when (and (eql ?ty10 ?ty1) (eql ?ty10 ?ty1))
     (when-let* ((?r3 (u64-checked-rem ?x ?z)))
       (when (and (eql ?r3 0) (eql (u64-rem ?z 2) 1))
         (let ((?v4 (imm64 (u64-div ?x ?z)))) (yield-rewrite (icmp eq ?y (iconst (?ty1) (?v4)))))))))

  ;; ISLE: (rule (simplify (eq ty (iconst_u ty1 x) (imul ty1 (iconst_u ty1 y) z))) (if-let 0
  ;; ISLE:     (u64_checked_rem x y)) (if-let 1 (u64_rem y 2)) (eq ty z (iconst ty1 (imm64 (u64_div x
  ;; ISLE:     y)))))
  ((icmp eq (iconst (?ty1) (?x)) (imul (iconst (?ty10) (?y)) ?z))
   :eval
   (when (and (eql ?ty10 ?ty1) (eql ?ty10 ?ty1))
     (when-let* ((?r3 (u64-checked-rem ?x ?y)))
       (when (and (eql ?r3 0) (eql (u64-rem ?y 2) 1))
         (let ((?v4 (imm64 (u64-div ?x ?y)))) (yield-rewrite (icmp eq ?z (iconst (?ty1) (?v4)))))))))

  ;; ISLE: (rule (simplify (eq ty (imul ty1 x (iconst_u ty1 y)) (iconst_u ty1 z))) (if-let 0
  ;; ISLE:     (u64_checked_rem z y)) (if-let 1 (u64_rem y 2)) (eq ty x (iconst ty1 (imm64 (u64_div z
  ;; ISLE:     y)))))
  ((icmp eq (imul ?x (iconst (?ty1) (?y))) (iconst (?ty10) (?z)))
   :eval
   (when (eql ?ty10 ?ty1)
     (when-let* ((?r3 (u64-checked-rem ?z ?y)))
       (when (and (eql ?r3 0) (eql (u64-rem ?y 2) 1))
         (let ((?v4 (imm64 (u64-div ?z ?y)))) (yield-rewrite (icmp eq ?x (iconst (?ty1) (?v4)))))))))

  ;; ISLE: (rule (simplify (eq ty (imul ty1 (iconst_u ty1 x) y) (iconst_u ty1 z))) (if-let 0
  ;; ISLE:     (u64_checked_rem z x)) (if-let 1 (u64_rem x 2)) (eq ty y (iconst ty1 (imm64 (u64_div z
  ;; ISLE:     x)))))
  ((icmp eq (imul (iconst (?ty1) (?x)) ?y) (iconst (?ty10) (?z)))
   :eval
   (when (eql ?ty10 ?ty1)
     (when-let* ((?r3 (u64-checked-rem ?z ?x)))
       (when (and (eql ?r3 0) (eql (u64-rem ?x 2) 1))
         (let ((?v4 (imm64 (u64-div ?z ?x)))) (yield-rewrite (icmp eq ?y (iconst (?ty1) (?v4)))))))))

  ;; ISLE: (rule (simplify (iadd ty (iadd ty x y) (ineg ty y))) x)
  ((iadd (iadd ?x ?y) (ineg ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)) (?ty1 (clif-type ?y))) (when (eql ?ty1 ?ty0) (yield-rewrite ?x))))

  ;; ISLE: (rule (simplify (iadd ty (ineg ty y) (iadd ty x y))) x)
  ((iadd (ineg ?y) (iadd ?x ?y))
   ?x)

  ;; ISLE: (rule (simplify (iadd ty (iadd ty y x) (ineg ty y))) x)
  ((iadd (iadd ?y ?x) (ineg ?y))
   ?x)

  ;; ISLE: (rule (simplify (iadd ty (ineg ty y) (iadd ty y x))) x)
  ((iadd (ineg ?y) (iadd ?y ?x))
   ?x)

  ;; ISLE: (rule (simplify (isub ty (bor ty x y) (band ty x y))) (bxor ty x y))
  ((isub (bor ?x ?y) (band ?x ?y))
   (bxor ?x ?y))

  ;; ISLE: (rule (simplify (isub ty (bor ty x y) (band ty y x))) (bxor ty x y))
  ((isub (bor ?x ?y) (band ?y ?x))
   (bxor ?x ?y))

  ;; ISLE: (rule (simplify (isub ty (bor ty y x) (band ty x y))) (bxor ty x y))
  ((isub (bor ?y ?x) (band ?x ?y))
   (bxor ?x ?y))

  ;; ISLE: (rule (simplify (isub ty (bor ty y x) (band ty y x))) (bxor ty x y))
  ((isub (bor ?y ?x) (band ?y ?x))
   (bxor ?x ?y))

  ;; ISLE: (rule (simplify (isub ty (band ty x y) (bor ty x y))) (ineg ty (bxor ty x y)))
  ((isub (band ?x ?y) (bor ?x ?y))
   (ineg (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (isub ty (band ty y x) (bor ty x y))) (ineg ty (bxor ty x y)))
  ((isub (band ?y ?x) (bor ?x ?y))
   (ineg (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (isub ty (iadd ty x y) (band ty x y))) (bor ty x y))
  ((isub (iadd ?x ?y) (band ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (isub ty (iadd ty x y) (band ty y x))) (bor ty x y))
  ((isub (iadd ?x ?y) (band ?y ?x))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (isub ty (iadd ty y x) (band ty x y))) (bor ty x y))
  ((isub (iadd ?y ?x) (band ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (isub ty (iadd ty y x) (band ty y x))) (bor ty x y))
  ((isub (iadd ?y ?x) (band ?y ?x))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (isub ty (bor ty x y) (bxor ty x y))) (band ty x y))
  ((isub (bor ?x ?y) (bxor ?x ?y))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (isub ty (bor ty x y) (bxor ty y x))) (band ty x y))
  ((isub (bor ?x ?y) (bxor ?y ?x))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (isub ty (bor ty y x) (bxor ty x y))) (band ty x y))
  ((isub (bor ?y ?x) (bxor ?x ?y))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (isub ty (bor ty y x) (bxor ty y x))) (band ty x y))
  ((isub (bor ?y ?x) (bxor ?y ?x))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (isub ty (bxor ty x y) (bor ty x y))) (ineg ty (band ty x y)))
  ((isub (bxor ?x ?y) (bor ?x ?y))
   (ineg (band ?x ?y)))

  ;; ISLE: (rule (simplify (isub ty (bxor ty x y) (bor ty y x))) (ineg ty (band ty x y)))
  ((isub (bxor ?x ?y) (bor ?y ?x))
   (ineg (band ?x ?y)))

  ;; ISLE: (rule (simplify (iadd ty (bxor ty x y) (ishl ty (band ty x y) (iconst_u ty 1)))) (iadd ty x y))
  ((iadd (bxor ?x ?y) (ishl (band ?x ?y) (iconst (?ty1) 1)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql ?ty1 ?ty0) (yield-rewrite (iadd ?x ?y)))))

  ;; ISLE: (rule (simplify (iadd ty (bxor ty x y) (ishl ty (band ty y x) (iconst_u ty 1)))) (iadd ty x y))
  ((iadd (bxor ?x ?y) (ishl (band ?y ?x) (iconst (?ty1) 1)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql ?ty1 ?ty0) (yield-rewrite (iadd ?x ?y)))))

  ;; ISLE: (rule (simplify (iadd ty (ishl ty (band ty x y) (iconst_u ty 1)) (bxor ty x y))) (iadd ty x y))
  ((iadd (ishl (band ?x ?y) (iconst (?ty1) 1)) (bxor ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql ?ty1 ?ty0) (yield-rewrite (iadd ?x ?y)))))

  ;; ISLE: (rule (simplify (iadd ty (ishl ty (band ty x y) (iconst_u ty 1)) (bxor ty y x))) (iadd ty x y))
  ((iadd (ishl (band ?x ?y) (iconst (?ty1) 1)) (bxor ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql ?ty1 ?ty0) (yield-rewrite (iadd ?x ?y)))))

  ;; ISLE: (rule (simplify (iadd ty (bnot (ty_int ty) x) x)) (iconst_s ty -1))
  ((iadd (bnot ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?x1 (match-ty-int ?ty0)))
     (when (eql ?ty0 ?x1)
       (block c0
         (when (eq ?x1 'i128)
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax 'i64)))
                  (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v2 (imm64 ?c_masked))) (yield-rewrite (sextend i128 (iconst i64 (?v2)))))))
           (return-from c0))
         (when-let* ((?x3 (match-fits-in-64 ?x1)))
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                  (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (iconst (?x3) (?v4)))))))))))

  ;; ISLE: (rule (simplify (iadd ty x (bnot (ty_int ty) x))) (iconst_s ty -1))
  ((iadd ?x (bnot ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?x1 (match-ty-int ?ty0)))
     (when (eql ?ty0 ?x1)
       (block c0
         (when (eq ?x1 'i128)
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax 'i64)))
                  (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v2 (imm64 ?c_masked))) (yield-rewrite (sextend i128 (iconst i64 (?v2)))))))
           (return-from c0))
         (when-let* ((?x3 (match-fits-in-64 ?x1)))
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                  (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (iconst (?x3) (?v4)))))))))))

  ;; ISLE: (rule (simplify (isub ty (iadd ty x y) (iadd ty x z))) (isub ty y z))
  ((isub (iadd ?x ?y) (iadd ?x ?z))
   (isub ?y ?z))

  ;; ISLE: (rule (simplify (isub ty (iadd ty x y) (iadd ty z x))) (isub ty y z))
  ((isub (iadd ?x ?y) (iadd ?z ?x))
   (isub ?y ?z))

  ;; ISLE: (rule (simplify (isub ty (iadd ty y x) (iadd ty x z))) (isub ty y z))
  ((isub (iadd ?y ?x) (iadd ?x ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (isub ?y ?z)))))

  ;; ISLE: (rule (simplify (isub ty (iadd ty y x) (iadd ty z x))) (isub ty y z))
  ((isub (iadd ?y ?x) (iadd ?z ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (isub ?y ?z)))))

  ;; ISLE: (rule (simplify (iadd ty (isub ty x y) (isub ty y x))) (subsume (all_zero ty)))
  ((iadd (isub ?x ?y) (isub ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty0)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify (isub ty (isub ty x z) (isub ty y z))) (isub ty x y))
  ((isub (isub ?x ?z) (isub ?y ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (isub ?x ?y)))))

  ;; ISLE: (rule (simplify (isub ty (isub ty x y) (isub ty x z))) (isub ty z y))
  ((isub (isub ?x ?y) (isub ?x ?z))
   (isub ?z ?y))

  ;; ISLE: (rule (simplify (iadd ty (umin ty x y) (umax ty x y))) (iadd ty x y))
  ((iadd (umin ?x ?y) (umax ?x ?y))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (umax ty x y) (umin ty x y))) (iadd ty x y))
  ((iadd (umax ?x ?y) (umin ?x ?y))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (umin ty x y) (umax ty y x))) (iadd ty x y))
  ((iadd (umin ?x ?y) (umax ?y ?x))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (umax ty y x) (umin ty x y))) (iadd ty x y))
  ((iadd (umax ?y ?x) (umin ?x ?y))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (umin ty y x) (umax ty x y))) (iadd ty x y))
  ((iadd (umin ?y ?x) (umax ?x ?y))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (umax ty x y) (umin ty y x))) (iadd ty x y))
  ((iadd (umax ?x ?y) (umin ?y ?x))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (umin ty y x) (umax ty y x))) (iadd ty x y))
  ((iadd (umin ?y ?x) (umax ?y ?x))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (umax ty y x) (umin ty y x))) (iadd ty x y))
  ((iadd (umax ?y ?x) (umin ?y ?x))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (smin ty x y) (smax ty x y))) (iadd ty x y))
  ((iadd (smin ?x ?y) (smax ?x ?y))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (smax ty x y) (smin ty x y))) (iadd ty x y))
  ((iadd (smax ?x ?y) (smin ?x ?y))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (smin ty x y) (smax ty y x))) (iadd ty x y))
  ((iadd (smin ?x ?y) (smax ?y ?x))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (smax ty y x) (smin ty x y))) (iadd ty x y))
  ((iadd (smax ?y ?x) (smin ?x ?y))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (smin ty y x) (smax ty x y))) (iadd ty x y))
  ((iadd (smin ?y ?x) (smax ?x ?y))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (smax ty x y) (smin ty y x))) (iadd ty x y))
  ((iadd (smax ?x ?y) (smin ?y ?x))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (smin ty y x) (smax ty y x))) (iadd ty x y))
  ((iadd (smin ?y ?x) (smax ?y ?x))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (smax ty y x) (smin ty y x))) (iadd ty x y))
  ((iadd (smax ?y ?x) (smin ?y ?x))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (isub ty (iadd ty x z) (iadd ty y z))) (isub ty x y))
  ((isub (iadd ?x ?z) (iadd ?y ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (isub ?x ?y)))))

  ;; ISLE: (rule (simplify (isub ty (iadd ty x z) (iadd ty z y))) (isub ty x y))
  ((isub (iadd ?x ?z) (iadd ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (isub ?x ?y)))))

  ;; ISLE: (rule (simplify (isub ty (iadd ty z x) (iadd ty y z))) (isub ty x y))
  ((isub (iadd ?z ?x) (iadd ?y ?z))
   (isub ?x ?y))

  ;; ISLE: (rule (simplify (isub ty (iadd ty z x) (iadd ty z y))) (isub ty x y))
  ((isub (iadd ?z ?x) (iadd ?z ?y))
   (isub ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (isub ty x y) (iadd ty y z))) (iadd ty x z))
  ((iadd (isub ?x ?y) (iadd ?y ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (iadd ?x ?z)))))

  ;; ISLE: (rule (simplify (iadd ty (iadd ty y z) (isub ty x y))) (iadd ty x z))
  ((iadd (iadd ?y ?z) (isub ?x ?y))
   (iadd ?x ?z))

  ;; ISLE: (rule (simplify (iadd ty (isub ty x y) (iadd ty z y))) (iadd ty x z))
  ((iadd (isub ?x ?y) (iadd ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (iadd ?x ?z)))))

  ;; ISLE: (rule (simplify (iadd ty (iadd ty z y) (isub ty x y))) (iadd ty x z))
  ((iadd (iadd ?z ?y) (isub ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?z))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (iadd ?x ?z)))))

  ;; ISLE: (rule (simplify (isub ty x (iadd ty x y))) (ineg ty y))
  ((isub ?x (iadd ?x ?y))
   (ineg ?y))

  ;; ISLE: (rule (simplify (isub ty x (iadd ty y x))) (ineg ty y))
  ((isub ?x (iadd ?y ?x))
   (ineg ?y))

  ;; ISLE: (rule (simplify (iadd ty x (iadd ty y (isub ty z x)))) (iadd ty y z))
  ((iadd ?x (iadd ?y (isub ?z ?x)))
   (iadd ?y ?z))

  ;; ISLE: (rule (simplify (iadd ty (iadd ty y (isub ty z x)) x)) (iadd ty y z))
  ((iadd (iadd ?y (isub ?z ?x)) ?x)
   (iadd ?y ?z))

  ;; ISLE: (rule (simplify (iadd ty x (iadd ty (isub ty z x) y))) (iadd ty y z))
  ((iadd ?x (iadd (isub ?z ?x) ?y))
   (iadd ?y ?z))

  ;; ISLE: (rule (simplify (iadd ty (iadd ty (isub ty z x) y) x)) (iadd ty y z))
  ((iadd (iadd (isub ?z ?x) ?y) ?x)
   (iadd ?y ?z))

  ;; ISLE: (rule (simplify (eq ty (iadd cty x y) (iadd cty y x))) (cmp_true ty))
  ((icmp eq (iadd ?x ?y) (iadd ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (eq ty (iadd cty y x) (iadd cty x y))) (cmp_true ty))
  ((icmp eq (iadd ?y ?x) (iadd ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (eq ty (iadd cty x y) (iadd cty x y))) (cmp_true ty))
  ((icmp eq (iadd ?x ?y) (iadd ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (eq ty (iadd cty y x) (iadd cty y x))) (cmp_true ty))
  ((icmp eq (iadd ?y ?x) (iadd ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (ne cty (isub ty x y) x)) (ne cty y (all_zero ty)))
  ((icmp ne (isub ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty0)))
         (yield-rewrite (icmp ne ?y (vconst (?x2) 0)))
         (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (icmp ne ?y (f128const 0))) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (icmp ne ?y (f64const 0))) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (icmp ne ?y (f32const 0))) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (icmp ne ?y (f16const 0))) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty0)))
         (block c6
           (when (eq ?x3 'i128)
             (yield-rewrite (icmp ne ?y (uextend i128 (iconst i64 0))))
             (return-from c6))
           (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (icmp ne ?y (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (ne cty x (isub ty x y))) (ne cty y (all_zero ty)))
  ((icmp ne ?x (isub ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty0)))
         (yield-rewrite (icmp ne ?y (vconst (?x2) 0)))
         (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (icmp ne ?y (f128const 0))) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (icmp ne ?y (f64const 0))) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (icmp ne ?y (f32const 0))) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (icmp ne ?y (f16const 0))) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty0)))
         (block c6
           (when (eq ?x3 'i128)
             (yield-rewrite (icmp ne ?y (uextend i128 (iconst i64 0))))
             (return-from c6))
           (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (icmp ne ?y (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (eq cty (isub ty x y) x)) (eq cty y (all_zero ty)))
  ((icmp eq (isub ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty0)))
         (yield-rewrite (icmp eq ?y (vconst (?x2) 0)))
         (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (icmp eq ?y (f128const 0))) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (icmp eq ?y (f64const 0))) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (icmp eq ?y (f32const 0))) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (icmp eq ?y (f16const 0))) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty0)))
         (block c6
           (when (eq ?x3 'i128)
             (yield-rewrite (icmp eq ?y (uextend i128 (iconst i64 0))))
             (return-from c6))
           (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (icmp eq ?y (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (eq cty x (isub ty x y))) (eq cty y (all_zero ty)))
  ((icmp eq ?x (isub ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty0)))
         (yield-rewrite (icmp eq ?y (vconst (?x2) 0)))
         (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (icmp eq ?y (f128const 0))) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (icmp eq ?y (f64const 0))) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (icmp eq ?y (f32const 0))) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (icmp eq ?y (f16const 0))) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty0)))
         (block c6
           (when (eq ?x3 'i128)
             (yield-rewrite (icmp eq ?y (uextend i128 (iconst i64 0))))
             (return-from c6))
           (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (icmp eq ?y (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (eq cty (iadd ty x y) y)) (eq cty x (all_zero ty)))
  ((icmp eq (iadd ?x ?y) ?y)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty0)))
         (yield-rewrite (icmp eq ?x (vconst (?x2) 0)))
         (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (icmp eq ?x (f128const 0))) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (icmp eq ?x (f64const 0))) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (icmp eq ?x (f32const 0))) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (icmp eq ?x (f16const 0))) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty0)))
         (block c6
           (when (eq ?x3 'i128)
             (yield-rewrite (icmp eq ?x (uextend i128 (iconst i64 0))))
             (return-from c6))
           (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (icmp eq ?x (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (eq cty (iadd ty y x) y)) (eq cty x (all_zero ty)))
  ((icmp eq (iadd ?y ?x) ?y)
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty0)))
         (yield-rewrite (icmp eq ?x (vconst (?x2) 0)))
         (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (icmp eq ?x (f128const 0))) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (icmp eq ?x (f64const 0))) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (icmp eq ?x (f32const 0))) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (icmp eq ?x (f16const 0))) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty0)))
         (block c6
           (when (eq ?x3 'i128)
             (yield-rewrite (icmp eq ?x (uextend i128 (iconst i64 0))))
             (return-from c6))
           (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (icmp eq ?x (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (eq cty y (iadd ty x y))) (eq cty x (all_zero ty)))
  ((icmp eq ?y (iadd ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty0)))
         (yield-rewrite (icmp eq ?x (vconst (?x2) 0)))
         (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (icmp eq ?x (f128const 0))) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (icmp eq ?x (f64const 0))) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (icmp eq ?x (f32const 0))) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (icmp eq ?x (f16const 0))) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty0)))
         (block c6
           (when (eq ?x3 'i128)
             (yield-rewrite (icmp eq ?x (uextend i128 (iconst i64 0))))
             (return-from c6))
           (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (icmp eq ?x (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (eq cty y (iadd ty y x))) (eq cty x (all_zero ty)))
  ((icmp eq ?y (iadd ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty0)))
         (yield-rewrite (icmp eq ?x (vconst (?x2) 0)))
         (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (icmp eq ?x (f128const 0))) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (icmp eq ?x (f64const 0))) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (icmp eq ?x (f32const 0))) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (icmp eq ?x (f16const 0))) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty0)))
         (block c6
           (when (eq ?x3 'i128)
             (yield-rewrite (icmp eq ?x (uextend i128 (iconst i64 0))))
             (return-from c6))
           (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (icmp eq ?x (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (eq ty (ineg ty x) (ineg ty y))) (eq ty x y))
  ((icmp eq (ineg ?x) (ineg ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0)
       (when-let* ((?ty2 (ty-as-truthy ?ty0))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))))

  ;; ISLE: (rule (simplify (ineg ty (imul ty (ineg ty y) x))) (imul ty x y))
  ((ineg (imul (ineg ?y) ?x))
   (imul ?x ?y))

  ;; ISLE: (rule (simplify (ineg ty (imul ty x (ineg ty y)))) (imul ty x y))
  ((ineg (imul ?x (ineg ?y)))
   (imul ?x ?y))

  ;; ISLE: (rule (simplify (sge ty (smax ty x y) x)) (cmp_true ty))
  ((icmp sge (smax ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (sge ty (smax ty y x) x)) (cmp_true ty))
  ((icmp sge (smax ?y ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (sle ty x (smax ty x y))) (cmp_true ty))
  ((icmp sle ?x (smax ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (sle ty x (smax ty y x))) (cmp_true ty))
  ((icmp sle ?x (smax ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (uge ty (umax ty x y) x)) (cmp_true ty))
  ((icmp uge (umax ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (uge ty (umax ty y x) x)) (cmp_true ty))
  ((icmp uge (umax ?y ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (ule ty x (umax ty x y))) (cmp_true ty))
  ((icmp ule ?x (umax ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (ule ty x (umax ty y x))) (cmp_true ty))
  ((icmp ule ?x (umax ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (sge ty x (smin ty x y))) (cmp_true ty))
  ((icmp sge ?x (smin ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (sge ty x (smin ty y x))) (cmp_true ty))
  ((icmp sge ?x (smin ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (sle ty (smin ty x y) x)) (cmp_true ty))
  ((icmp sle (smin ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (sle ty (smin ty y x) x)) (cmp_true ty))
  ((icmp sle (smin ?y ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (uge ty x (umin ty x y))) (cmp_true ty))
  ((icmp uge ?x (umin ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (uge ty x (umin ty y x))) (cmp_true ty))
  ((icmp uge ?x (umin ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (ule ty (umin ty x y) x)) (cmp_true ty))
  ((icmp ule (umin ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (ule ty (umin ty y x) x)) (cmp_true ty))
  ((icmp ule (umin ?y ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                    (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?x3) (?v4))))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c3
             (when (eq ?x5 'i128)
               (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (uextend i128 (iconst i64 1))))
               (return-from c3))
             (when-let* ((?x6 (match-fits-in-64 ?x5)))
               (when (u64-lt-eq 1 (ty-umax ?x6)) (yield-rewrite (iconst (?x6) 1))))))))))

  ;; ISLE: (rule (simplify (umin ty x x)) x)
  ((umin ?x ?x)
   ?x)

  ;; ISLE: (rule (simplify (smin ty x x)) x)
  ((smin ?x ?x)
   ?x)

  ;; ISLE: (rule (simplify (umax ty x x)) x)
  ((umax ?x ?x)
   ?x)

  ;; ISLE: (rule (simplify (smax ty x x)) x)
  ((smax ?x ?x)
   ?x)

  ;; ISLE: (rule (simplify (smax ty (smax ty x y) x)) (smax ty x y))
  ((smax (smax ?x ?y) ?x)
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (smax ty y x) x)) (smax ty x y))
  ((smax (smax ?y ?x) ?x)
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty x (smax ty x y))) (smax ty x y))
  ((smax ?x (smax ?x ?y))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty x (smax ty y x))) (smax ty x y))
  ((smax ?x (smax ?y ?x))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (umax ty x y) x)) (umax ty x y))
  ((umax (umax ?x ?y) ?x)
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (umax ty y x) x)) (umax ty x y))
  ((umax (umax ?y ?x) ?x)
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty x (umax ty x y))) (umax ty x y))
  ((umax ?x (umax ?x ?y))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty x (umax ty y x))) (umax ty x y))
  ((umax ?x (umax ?y ?x))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (smin ty x y) x)) (smin ty x y))
  ((smin (smin ?x ?y) ?x)
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (smin ty y x) x)) (smin ty x y))
  ((smin (smin ?y ?x) ?x)
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty x (smin ty x y))) (smin ty x y))
  ((smin ?x (smin ?x ?y))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty x (smin ty y x))) (smin ty x y))
  ((smin ?x (smin ?y ?x))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (umin ty x y) x)) (umin ty x y))
  ((umin (umin ?x ?y) ?x)
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (umin ty y x) x)) (umin ty x y))
  ((umin (umin ?y ?x) ?x)
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty x (umin ty x y))) (umin ty x y))
  ((umin ?x (umin ?x ?y))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty x (umin ty y x))) (umin ty x y))
  ((umin ?x (umin ?y ?x))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (smax ty x y) y)) y)
  ((smin (smax ?x ?y) ?y)
   ?y)

  ;; ISLE: (rule (simplify (smin ty (smax ty y x) y)) y)
  ((smin (smax ?y ?x) ?y)
   ?y)

  ;; ISLE: (rule (simplify (smin ty y (smax ty x y))) y)
  ((smin ?y (smax ?x ?y))
   ?y)

  ;; ISLE: (rule (simplify (smin ty y (smax ty y x))) y)
  ((smin ?y (smax ?y ?x))
   ?y)

  ;; ISLE: (rule (simplify (umin ty (umax ty x y) y)) y)
  ((umin (umax ?x ?y) ?y)
   ?y)

  ;; ISLE: (rule (simplify (umin ty (umax ty y x) y)) y)
  ((umin (umax ?y ?x) ?y)
   ?y)

  ;; ISLE: (rule (simplify (umin ty y (umax ty x y))) y)
  ((umin ?y (umax ?x ?y))
   ?y)

  ;; ISLE: (rule (simplify (umin ty y (umax ty y x))) y)
  ((umin ?y (umax ?y ?x))
   ?y)

  ;; ISLE: (rule (simplify (smax ty (smin ty x y) y)) y)
  ((smax (smin ?x ?y) ?y)
   ?y)

  ;; ISLE: (rule (simplify (smax ty (smin ty y x) y)) y)
  ((smax (smin ?y ?x) ?y)
   ?y)

  ;; ISLE: (rule (simplify (smax ty y (smin ty x y))) y)
  ((smax ?y (smin ?x ?y))
   ?y)

  ;; ISLE: (rule (simplify (smax ty y (smin ty y x))) y)
  ((smax ?y (smin ?y ?x))
   ?y)

  ;; ISLE: (rule (simplify (umax ty (umin ty x y) y)) y)
  ((umax (umin ?x ?y) ?y)
   ?y)

  ;; ISLE: (rule (simplify (umax ty (umin ty y x) y)) y)
  ((umax (umin ?y ?x) ?y)
   ?y)

  ;; ISLE: (rule (simplify (umax ty y (umin ty x y))) y)
  ((umax ?y (umin ?x ?y))
   ?y)

  ;; ISLE: (rule (simplify (umax ty y (umin ty y x))) y)
  ((umax ?y (umin ?y ?x))
   ?y)

  ;; ISLE: (rule (simplify (smin ty (smax ty x y) (smin ty x y))) (smin ty x y))
  ((smin (smax ?x ?y) (smin ?x ?y))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (smax ty x y) (smin ty y x))) (smin ty x y))
  ((smin (smax ?x ?y) (smin ?y ?x))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (smax ty x y) (umin ty x y))) (umin ty x y))
  ((smin (smax ?x ?y) (umin ?x ?y))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (smax ty x y) (umin ty y x))) (umin ty x y))
  ((smin (smax ?x ?y) (umin ?y ?x))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (smin ty x y) (smax ty x y))) (smin ty x y))
  ((smin (smin ?x ?y) (smax ?x ?y))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (smin ty x y) (smax ty y x))) (smin ty x y))
  ((smin (smin ?x ?y) (smax ?y ?x))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (smin ty x y) (umax ty x y))) (smin ty x y))
  ((smin (smin ?x ?y) (umax ?x ?y))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (smin ty x y) (umax ty y x))) (smin ty x y))
  ((smin (smin ?x ?y) (umax ?y ?x))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (umax ty x y) (smin ty x y))) (smin ty x y))
  ((smin (umax ?x ?y) (smin ?x ?y))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (umax ty x y) (smin ty y x))) (smin ty x y))
  ((smin (umax ?x ?y) (smin ?y ?x))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (umax ty x y) (umin ty x y))) (smin ty x y))
  ((smin (umax ?x ?y) (umin ?x ?y))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (umax ty x y) (umin ty y x))) (smin ty x y))
  ((smin (umax ?x ?y) (umin ?y ?x))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (umin ty x y) (smax ty x y))) (umin ty x y))
  ((smin (umin ?x ?y) (smax ?x ?y))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (umin ty x y) (smax ty y x))) (umin ty x y))
  ((smin (umin ?x ?y) (smax ?y ?x))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (umin ty x y) (umax ty x y))) (smin ty x y))
  ((smin (umin ?x ?y) (umax ?x ?y))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (smin ty (umin ty x y) (umax ty y x))) (smin ty x y))
  ((smin (umin ?x ?y) (umax ?y ?x))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (smax ty x y) (smin ty x y))) (umin ty x y))
  ((umin (smax ?x ?y) (smin ?x ?y))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (smax ty x y) (smin ty y x))) (umin ty x y))
  ((umin (smax ?x ?y) (smin ?y ?x))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (smax ty x y) (umin ty x y))) (umin ty x y))
  ((umin (smax ?x ?y) (umin ?x ?y))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (smax ty x y) (umin ty y x))) (umin ty x y))
  ((umin (smax ?x ?y) (umin ?y ?x))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (smin ty x y) (smax ty x y))) (umin ty x y))
  ((umin (smin ?x ?y) (smax ?x ?y))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (smin ty x y) (smax ty y x))) (umin ty x y))
  ((umin (smin ?x ?y) (smax ?y ?x))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (smin ty x y) (umax ty x y))) (smin ty x y))
  ((umin (smin ?x ?y) (umax ?x ?y))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (smin ty x y) (umax ty y x))) (smin ty x y))
  ((umin (smin ?x ?y) (umax ?y ?x))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (umax ty x y) (smin ty x y))) (smin ty x y))
  ((umin (umax ?x ?y) (smin ?x ?y))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (umax ty x y) (smin ty y x))) (smin ty x y))
  ((umin (umax ?x ?y) (smin ?y ?x))
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (umax ty x y) (umin ty x y))) (umin ty x y))
  ((umin (umax ?x ?y) (umin ?x ?y))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (umax ty x y) (umin ty y x))) (umin ty x y))
  ((umin (umax ?x ?y) (umin ?y ?x))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (umin ty x y) (smax ty x y))) (umin ty x y))
  ((umin (umin ?x ?y) (smax ?x ?y))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (umin ty x y) (smax ty y x))) (umin ty x y))
  ((umin (umin ?x ?y) (smax ?y ?x))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (umin ty x y) (umax ty x y))) (umin ty x y))
  ((umin (umin ?x ?y) (umax ?x ?y))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (umin ty (umin ty x y) (umax ty y x))) (umin ty x y))
  ((umin (umin ?x ?y) (umax ?y ?x))
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (smax ty x y) (smin ty x y))) (smax ty x y))
  ((smax (smax ?x ?y) (smin ?x ?y))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (smax ty x y) (smin ty y x))) (smax ty x y))
  ((smax (smax ?x ?y) (smin ?y ?x))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (smax ty x y) (umin ty x y))) (smax ty x y))
  ((smax (smax ?x ?y) (umin ?x ?y))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (smax ty x y) (umin ty y x))) (smax ty x y))
  ((smax (smax ?x ?y) (umin ?y ?x))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (smin ty x y) (smax ty x y))) (smax ty x y))
  ((smax (smin ?x ?y) (smax ?x ?y))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (smin ty x y) (smax ty y x))) (smax ty x y))
  ((smax (smin ?x ?y) (smax ?y ?x))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (smin ty x y) (umax ty x y))) (umax ty x y))
  ((smax (smin ?x ?y) (umax ?x ?y))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (smin ty x y) (umax ty y x))) (umax ty x y))
  ((smax (smin ?x ?y) (umax ?y ?x))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (umax ty x y) (smin ty x y))) (umax ty x y))
  ((smax (umax ?x ?y) (smin ?x ?y))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (umax ty x y) (smin ty y x))) (umax ty x y))
  ((smax (umax ?x ?y) (smin ?y ?x))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (umax ty x y) (umin ty x y))) (smax ty x y))
  ((smax (umax ?x ?y) (umin ?x ?y))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (umax ty x y) (umin ty y x))) (smax ty x y))
  ((smax (umax ?x ?y) (umin ?y ?x))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (umin ty x y) (smax ty x y))) (smax ty x y))
  ((smax (umin ?x ?y) (smax ?x ?y))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (umin ty x y) (smax ty y x))) (smax ty x y))
  ((smax (umin ?x ?y) (smax ?y ?x))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (umin ty x y) (umax ty x y))) (smax ty x y))
  ((smax (umin ?x ?y) (umax ?x ?y))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (smax ty (umin ty x y) (umax ty y x))) (smax ty x y))
  ((smax (umin ?x ?y) (umax ?y ?x))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (smax ty x y) (smin ty x y))) (umax ty x y))
  ((umax (smax ?x ?y) (smin ?x ?y))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (smax ty x y) (smin ty y x))) (umax ty x y))
  ((umax (smax ?x ?y) (smin ?y ?x))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (smax ty x y) (umin ty x y))) (smax ty x y))
  ((umax (smax ?x ?y) (umin ?x ?y))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (smax ty x y) (umin ty y x))) (smax ty x y))
  ((umax (smax ?x ?y) (umin ?y ?x))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (smin ty x y) (smax ty x y))) (umax ty x y))
  ((umax (smin ?x ?y) (smax ?x ?y))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (smin ty x y) (smax ty y x))) (umax ty x y))
  ((umax (smin ?x ?y) (smax ?y ?x))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (smin ty x y) (umax ty x y))) (umax ty x y))
  ((umax (smin ?x ?y) (umax ?x ?y))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (smin ty x y) (umax ty y x))) (umax ty x y))
  ((umax (smin ?x ?y) (umax ?y ?x))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (umax ty x y) (smin ty x y))) (umax ty x y))
  ((umax (umax ?x ?y) (smin ?x ?y))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (umax ty x y) (smin ty y x))) (umax ty x y))
  ((umax (umax ?x ?y) (smin ?y ?x))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (umax ty x y) (umin ty x y))) (umax ty x y))
  ((umax (umax ?x ?y) (umin ?x ?y))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (umax ty x y) (umin ty y x))) (umax ty x y))
  ((umax (umax ?x ?y) (umin ?y ?x))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (umin ty x y) (smax ty x y))) (smax ty x y))
  ((umax (umin ?x ?y) (smax ?x ?y))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (umin ty x y) (smax ty y x))) (smax ty x y))
  ((umax (umin ?x ?y) (smax ?y ?x))
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (umin ty x y) (umax ty x y))) (umax ty x y))
  ((umax (umin ?x ?y) (umax ?x ?y))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (umax ty (umin ty x y) (umax ty y x))) (umax ty x y))
  ((umax (umin ?x ?y) (umax ?y ?x))
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (sgt ty x (smax ty x y))) (all_zero ty))
  ((icmp sgt ?x (smax ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
         (when-let* ((?x3 (match-ty-int ?ty0)))
           (block c1
             (when (eq ?x3 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
             (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (sgt ty x (smax ty y x))) (all_zero ty))
  ((icmp sgt ?x (smax ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
         (when-let* ((?x3 (match-ty-int ?ty0)))
           (block c1
             (when (eq ?x3 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
             (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (slt ty (smax ty x y) x)) (all_zero ty))
  ((icmp slt (smax ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
         (when-let* ((?x3 (match-ty-int ?ty0)))
           (block c1
             (when (eq ?x3 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
             (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (slt ty (smax ty y x) x)) (all_zero ty))
  ((icmp slt (smax ?y ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
         (when-let* ((?x3 (match-ty-int ?ty0)))
           (block c1
             (when (eq ?x3 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
             (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (ugt ty x (umax ty x y))) (all_zero ty))
  ((icmp ugt ?x (umax ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
         (when-let* ((?x3 (match-ty-int ?ty0)))
           (block c1
             (when (eq ?x3 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
             (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (ugt ty x (umax ty y x))) (all_zero ty))
  ((icmp ugt ?x (umax ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
         (when-let* ((?x3 (match-ty-int ?ty0)))
           (block c1
             (when (eq ?x3 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
             (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (ult ty (umax ty x y) x)) (all_zero ty))
  ((icmp ult (umax ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
         (when-let* ((?x3 (match-ty-int ?ty0)))
           (block c1
             (when (eq ?x3 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
             (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (ult ty (umax ty y x) x)) (all_zero ty))
  ((icmp ult (umax ?y ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
         (when-let* ((?x3 (match-ty-int ?ty0)))
           (block c1
             (when (eq ?x3 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
             (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (iconst (?x4) 0)))))))))

  ;; ISLE: (rule imul_ineg_const (simplify (imul (fits_in_64 ty) (ineg ty x) (iconst ty y))) (imul ty x
  ;; ISLE:     (iconst ty (imm64_neg ty y))))
  ((imul (ineg ?x) (iconst (?ty1) (?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?ty1 ?ty0)
       (when-let* ((?x2 (match-fits-in-64 ?ty0)))
         (when (eql ?x2 ?ty0)
           (let ((?v3 (imm64-neg ?ty0 ?y))) (yield-rewrite (imul ?x (iconst (?ty0) (?v3))))))))))

  ;; ISLE: (rule (simplify (ineg (ty_int ty) (bnot ty x))) (iadd ty x (iconst_u ty 1)))
  ((ineg (bnot ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?x1 (match-ty-int ?ty0)))
     (when (eql ?x1 ?ty0)
       (block c0
         (when (eq ?ty0 'i128)
           (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (iadd ?x (uextend i128 (iconst i64 1)))))
           (return-from c0))
         (when-let* ((?x2 (match-fits-in-64 ?ty0)))
           (when (u64-lt-eq 1 (ty-umax ?x2)) (yield-rewrite (iadd ?x (iconst (?x2) 1)))))))))

  ;; ISLE: (rule (simplify (bnot (ty_int ty) (ineg ty x))) (isub ty x (iconst_u ty 1)))
  ((bnot (ineg ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?x1 (match-ty-int ?ty0)))
     (when (eql ?x1 ?ty0)
       (block c0
         (when (eq ?ty0 'i128)
           (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (isub ?x (uextend i128 (iconst i64 1)))))
           (return-from c0))
         (when-let* ((?x2 (match-fits-in-64 ?ty0)))
           (when (u64-lt-eq 1 (ty-umax ?x2)) (yield-rewrite (isub ?x (iconst (?x2) 1)))))))))

  ;; ISLE: (rule (simplify (isub ty (iconst_s ty -1) x)) (bnot ty x))
  ((isub (iconst (?ty) (?imm0)) ?x)
   (bnot ?x)
   :guard (eql (i64-sextend-imm64 ?ty ?imm0) -1))

  ;; ISLE: (rule (simplify (ineg (fits_in_64 ty) (iconst ty x))) (iconst ty (imm64_neg ty x)))
  ((ineg (iconst (?ty) (?x)))
   :eval
   (when-let* ((?x0 (match-fits-in-64 ?ty)))
     (when (eql ?x0 ?ty) (let ((?v1 (imm64-neg ?ty ?x))) (yield-rewrite (iconst (?ty) (?v1)))))))

  ;; ISLE: (rule (simplify (ineg (fits_in_64 ty) (imul ty x (iconst ty c)))) (imul ty x (iconst ty
  ;; ISLE:     (imm64_neg ty c))))
  ((ineg (imul ?x (iconst (?ty) (?c))))
   :eval
   (when-let* ((?x0 (match-fits-in-64 ?ty)))
     (when (eql ?x0 ?ty)
       (let ((?v1 (imm64-neg ?ty ?c))) (yield-rewrite (imul ?x (iconst (?ty) (?v1))))))))

  ;; ISLE: (rule (simplify (isub ty x (ishl ty (ineg ty y) z))) (iadd ty x (ishl ty y z)))
  ((isub ?x (ishl (ineg ?y) ?z))
   (iadd ?x (ishl ?y ?z)))

  ;; ISLE: (rule (simplify (bxor ty (ishl ty x y) (ishl ty z y))) (ishl ty (bxor ty x z) y))
  ((bxor (ishl ?x ?y) (ishl ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (ishl (bxor ?x ?z) ?y)))))

  ;; ISLE: (rule (simplify (bxor ty (sshr ty x y) (sshr ty z y))) (sshr ty (bxor ty x z) y))
  ((bxor (sshr ?x ?y) (sshr ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (sshr (bxor ?x ?z) ?y)))))

  ;; ISLE: (rule (simplify (bxor ty (ushr ty x y) (ushr ty z y))) (ushr ty (bxor ty x z) y))
  ((bxor (ushr ?x ?y) (ushr ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (ushr (bxor ?x ?z) ?y)))))

  ;; ISLE: (rule (simplify (imul ty (smax ty (ineg ty x) x) (smax ty (ineg ty x) x))) (imul ty x x))
  ((imul (smax (ineg ?x) ?x) (smax (ineg ?x) ?x))
   (imul ?x ?x))

  ;; ISLE: (rule (simplify (imul ty (smax ty (ineg ty x) x) (smax ty x (ineg ty x)))) (imul ty x x))
  ((imul (smax (ineg ?x) ?x) (smax ?x (ineg ?x)))
   (imul ?x ?x))

  ;; ISLE: (rule (simplify (imul ty (smax ty x (ineg ty x)) (smax ty (ineg ty x) x))) (imul ty x x))
  ((imul (smax ?x (ineg ?x)) (smax (ineg ?x) ?x))
   (imul ?x ?x))

  ;; ISLE: (rule (simplify (imul ty (smax ty x (ineg ty x)) (smax ty x (ineg ty x)))) (imul ty x x))
  ((imul (smax ?x (ineg ?x)) (smax ?x (ineg ?x)))
   (imul ?x ?x))

  ;; ISLE: (rule (simplify (imul ty (umax ty (ineg ty x) x) (umax ty (ineg ty x) x))) (imul ty x x))
  ((imul (umax (ineg ?x) ?x) (umax (ineg ?x) ?x))
   (imul ?x ?x))

  ;; ISLE: (rule (simplify (imul ty (umax ty (ineg ty x) x) (umax ty x (ineg ty x)))) (imul ty x x))
  ((imul (umax (ineg ?x) ?x) (umax ?x (ineg ?x)))
   (imul ?x ?x))

  ;; ISLE: (rule (simplify (imul ty (umax ty x (ineg ty x)) (umax ty (ineg ty x) x))) (imul ty x x))
  ((imul (umax ?x (ineg ?x)) (umax (ineg ?x) ?x))
   (imul ?x ?x))

  ;; ISLE: (rule (simplify (imul ty (umax ty x (ineg ty x)) (umax ty x (ineg ty x)))) (imul ty x x))
  ((imul (umax ?x (ineg ?x)) (umax ?x (ineg ?x)))
   (imul ?x ?x))

  ;; ISLE: (rule (simplify_skeleton (udiv x (ishl ty (iconst_u ty 1) y))) (ushr ty x y))
  ((udiv ?x (ishl (iconst (?ty) 1) ?y))
   (ushr ?x ?y))

  ;; ISLE: (rule (simplify_skeleton (urem x divisor @ (ishl ty (iconst_u ty 1) k))) (band ty x (isub ty
  ;; ISLE:     divisor (iconst_u ty 1))))
  ((urem ?x (ishl (iconst (?ty) 1) ?k))
   :eval
   (block c0
     (when-let* ((?x0 (match-ty-vec128 ?ty)))
       (when-let* ((?x1 (match-ty-int (lane-type ?x0))))
         (when (u64-lt-eq 1 (ty-umax ?x1))
           (yield-rewrite (band ?x (isub (ishl (iconst (?ty) 1) ?k) (splat (?x0) (iconst (?x1) 1)))))))
       (return-from c0))
     (when (eq ?ty 'i128)
       (when (u64-lt-eq 1 (ty-umax 'i64))
         (yield-rewrite (band ?x (isub (ishl (iconst (?ty) 1) ?k) (uextend i128 (iconst i64 1))))))
       (return-from c0))
     (when-let* ((?x2 (match-ty-int ?ty))
                 (?x3 (match-fits-in-64 ?x2)))
       (when (u64-lt-eq 1 (ty-umax ?x3))
         (yield-rewrite (band ?x (isub (ishl (iconst (?ty) 1) ?k) (iconst (?x3) 1))))))))

  ;; ISLE: (rule (simplify (iadd (fits_in_64 ty) (isub ty x (band ty y (iconst ty z))) y)) (iadd ty (band
  ;; ISLE:     ty y (iconst ty (imm64_not ty z))) x))
  ((iadd (isub ?x (band ?y (iconst (?ty) (?z)))) ?y)
   :eval
   (when-let* ((?x0 (match-fits-in-64 ?ty)))
     (when (eql ?x0 ?ty)
       (let ((?v1 (imm64-not ?ty ?z))) (yield-rewrite (iadd (band ?y (iconst (?ty) (?v1))) ?x))))))

  ;; ISLE: (rule (simplify (iadd (fits_in_64 ty) x (isub ty y (band ty x (iconst ty z))))) (iadd ty (band
  ;; ISLE:     ty x (iconst ty (imm64_not ty z))) y))
  ((iadd ?x (isub ?y (band ?x (iconst (?ty) (?z)))))
   :eval
   (when-let* ((?x0 (match-fits-in-64 ?ty)))
     (when (eql ?x0 ?ty)
       (let ((?v1 (imm64-not ?ty ?z))) (yield-rewrite (iadd (band ?x (iconst (?ty) (?v1))) ?y))))))

  ;; ISLE: (rule (simplify (isub (fits_in_64 ty) (iadd ty x y) (band ty x (iconst ty z)))) (iadd ty (band
  ;; ISLE:     ty x (iconst ty (imm64_not ty z))) y))
  ((isub (iadd ?x ?y) (band ?x (iconst (?ty1) (?z))))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?ty1 ?ty0)
       (when-let* ((?x2 (match-fits-in-64 ?ty0)))
         (when (eql ?x2 ?ty0)
           (let ((?v3 (imm64-not ?ty0 ?z))) (yield-rewrite (iadd (band ?x (iconst (?ty0) (?v3))) ?y))))))))

  ;; ISLE: (rule (simplify (isub (fits_in_64 ty) (iadd ty x y) (band ty y (iconst ty z)))) (iadd ty (band
  ;; ISLE:     ty y (iconst ty (imm64_not ty z))) x))
  ((isub (iadd ?x ?y) (band ?y (iconst (?ty1) (?z))))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0))
       (when-let* ((?x2 (match-fits-in-64 ?ty0)))
         (when (eql ?x2 ?ty0)
           (let ((?v3 (imm64-not ?ty0 ?z))) (yield-rewrite (iadd (band ?y (iconst (?ty0) (?v3))) ?x))))))))

  ;; ISLE: (rule (simplify (imul ty (iadd ty (ishl ty (iconst_u ty 1) x) (iconst_u ty 1)) y)) (iadd ty
  ;; ISLE:     (ishl ty y x) y))
  ((imul (iadd (ishl (iconst (?ty) 1) ?x) (iconst (?ty0) 1)) ?y)
   (iadd (ishl ?y ?x) ?y)
   :guard (eql ?ty0 ?ty))

  ;; ISLE: (rule (simplify (imul ty x (iadd ty (ishl ty (iconst_u ty 1) y) (iconst_u ty 1)))) (iadd ty
  ;; ISLE:     (ishl ty x y) x))
  ((imul ?x (iadd (ishl (iconst (?ty) 1) ?y) (iconst (?ty0) 1)))
   (iadd (ishl ?x ?y) ?x)
   :guard (eql ?ty0 ?ty))

  ;; ISLE: (rule (simplify (isub (fits_in_64 ty) x (band ty x (iconst ty y)))) (band ty x (iconst ty
  ;; ISLE:     (imm64_not ty y))))
  ((isub ?x (band ?x (iconst (?ty) (?y))))
   :eval
   (when-let* ((?x0 (match-fits-in-64 ?ty)))
     (when (eql ?x0 ?ty)
       (let ((?v1 (imm64-not ?ty ?y))) (yield-rewrite (band ?x (iconst (?ty) (?v1))))))))

  ;; ISLE: (rule (simplify (isub (fits_in_64 ty) (iadd ty x (iconst ty y)) (iadd ty z (iconst ty p))))
  ;; ISLE:     (iadd ty (isub ty x z) (iconst ty (imm64_sub ty y p))))
  ((isub (iadd ?x (iconst (?ty) (?y))) (iadd ?z (iconst (?ty0) (?p))))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty0 ?ty))
     (when-let* ((?x1 (match-fits-in-64 ?ty)))
       (when (eql ?x1 ?ty)
         (let ((?v2 (imm64-sub ?ty ?y ?p))) (yield-rewrite (iadd (isub ?x ?z) (iconst (?ty) (?v2)))))))))

  ;; ISLE: (rule (simplify (isub (fits_in_64 ty) (isub ty (iconst ty x) y) (isub ty (iconst ty z) p)))
  ;; ISLE:     (iadd ty (isub ty p y) (iconst ty (imm64_sub ty x z))))
  ((isub (isub (iconst (?ty) (?x)) ?y) (isub (iconst (?ty0) (?z)) ?p))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty0 ?ty))
     (when-let* ((?x1 (match-fits-in-64 ?ty)))
       (when (eql ?x1 ?ty)
         (let ((?v2 (imm64-sub ?ty ?x ?z))) (yield-rewrite (iadd (isub ?p ?y) (iconst (?ty) (?v2)))))))))

  ;; ISLE: (rule (simplify (isub (fits_in_64 ty) (isub ty x (iconst ty y)) (isub ty z (iconst ty p))))
  ;; ISLE:     (iadd ty (isub ty x z) (iconst ty (imm64_sub ty p y))))
  ((isub (isub ?x (iconst (?ty) (?y))) (isub ?z (iconst (?ty0) (?p))))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty0 ?ty))
     (when-let* ((?x1 (match-fits-in-64 ?ty)))
       (when (eql ?x1 ?ty)
         (let ((?v2 (imm64-sub ?ty ?p ?y))) (yield-rewrite (iadd (isub ?x ?z) (iconst (?ty) (?v2)))))))))

  ;; ISLE: (rule (simplify (iadd (fits_in_64 ty) (iadd ty x (iconst ty y)) (isub ty (iconst ty z) p)))
  ;; ISLE:     (iadd ty (isub ty x p) (iconst ty (imm64_add ty y z))))
  ((iadd (iadd ?x (iconst (?ty) (?y))) (isub (iconst (?ty0) (?z)) ?p))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty0 ?ty))
     (when-let* ((?x1 (match-fits-in-64 ?ty)))
       (when (eql ?x1 ?ty)
         (let ((?v2 (imm64-add ?ty ?y ?z))) (yield-rewrite (iadd (isub ?x ?p) (iconst (?ty) (?v2)))))))))

  ;; ISLE: (rule (simplify (iadd (fits_in_64 ty) (isub ty (iconst ty x) y) (iadd ty z (iconst ty p))))
  ;; ISLE:     (iadd ty (isub ty z y) (iconst ty (imm64_add ty p x))))
  ((iadd (isub (iconst (?ty) (?x)) ?y) (iadd ?z (iconst (?ty0) (?p))))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty0 ?ty))
     (when-let* ((?x1 (match-fits-in-64 ?ty)))
       (when (eql ?x1 ?ty)
         (let ((?v2 (imm64-add ?ty ?p ?x))) (yield-rewrite (iadd (isub ?z ?y) (iconst (?ty) (?v2))))))))))


;;;; Translated from Cranelift's cranelift/codegen/src/opts/bitops.isle.

(defrw* bitops
  ;; ISLE: (rule bor_x_zero (simplify (bor ty x (all_zero ty))) (subsume x))
  ((bor ?x (?op0 (?ty) 0))
   ?x
   :guard (member ?op0 '(iconst vconst)))
  ((bor ?x (?op1 0))
   ?x
   :guard (member ?op1 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule bor_zero_x (simplify (bor ty (all_zero ty) x)) (subsume x))
  ((bor (?op0 (?ty) 0) ?x)
   ?x
   :guard (member ?op0 '(iconst vconst)))
  ((bor (?op1 0) ?x)
   ?x
   :guard (member ?op1 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (bor ty x x)) (subsume x))
  ((bor ?x ?x)
   ?x)

  ;; ISLE: (rule bxor_x_zero (simplify (bxor ty x (all_zero ty))) (subsume x))
  ((bxor ?x (?op0 (?ty) 0))
   ?x
   :guard (member ?op0 '(iconst vconst)))
  ((bxor ?x (?op1 0))
   ?x
   :guard (member ?op1 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule bxor_zero_x (simplify (bxor ty (all_zero ty) x)) (subsume x))
  ((bxor (?op0 (?ty) 0) ?x)
   ?x
   :guard (member ?op0 '(iconst vconst)))
  ((bxor (?op1 0) ?x)
   ?x
   :guard (member ?op1 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (bxor ty x x)) (subsume (all_zero ty)))
  ((bxor ?x ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty0)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify (bxor (ty_int_vec128 ty) x (bnot ty x))) (subsume (iconst_s ty -1)))
  ((bxor ?x (bnot ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?x1 (match-ty-int-vec128 ?ty0)))
     (when (eql ?x1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (let* ((?ty (lane-type ?x2))
                  (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                  (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
           (return-from c0))
         (when (eq ?ty0 'i128)
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax 'i64)))
                  (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (sextend i128 (iconst i64 (?v4)))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0))
                     (?x6 (match-fits-in-64 ?x5)))
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x6)))
                  (?c_reextended (i64-sextend-u64 ?x6 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v7 (imm64 ?c_masked))) (yield-rewrite (iconst (?x6) (?v7)))))))))))

  ;; ISLE: (rule (simplify (bxor (ty_int_vec128 ty) (bnot ty x) x)) (subsume (iconst_s ty -1)))
  ((bxor (bnot ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?x1 (match-ty-int-vec128 ?ty0)))
     (when (eql ?x1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (let* ((?ty (lane-type ?x2))
                  (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                  (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
           (return-from c0))
         (when (eq ?ty0 'i128)
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax 'i64)))
                  (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (sextend i128 (iconst i64 (?v4)))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0))
                     (?x6 (match-fits-in-64 ?x5)))
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x6)))
                  (?c_reextended (i64-sextend-u64 ?x6 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v7 (imm64 ?c_masked))) (yield-rewrite (iconst (?x6) (?v7)))))))))))

  ;; ISLE: (rule (simplify (bor (ty_int_vec128 ty) x (bnot ty x))) (subsume (iconst_s ty -1)))
  ((bor ?x (bnot ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?x1 (match-ty-int-vec128 ?ty0)))
     (when (eql ?x1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (let* ((?ty (lane-type ?x2))
                  (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                  (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
           (return-from c0))
         (when (eq ?ty0 'i128)
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax 'i64)))
                  (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (sextend i128 (iconst i64 (?v4)))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0))
                     (?x6 (match-fits-in-64 ?x5)))
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x6)))
                  (?c_reextended (i64-sextend-u64 ?x6 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v7 (imm64 ?c_masked))) (yield-rewrite (iconst (?x6) (?v7)))))))))))

  ;; ISLE: (rule (simplify (bor (ty_int_vec128 ty) (bnot ty x) x)) (subsume (iconst_s ty -1)))
  ((bor (bnot ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?x1 (match-ty-int-vec128 ?ty0)))
     (when (eql ?x1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (let* ((?ty (lane-type ?x2))
                  (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                  (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
           (return-from c0))
         (when (eq ?ty0 'i128)
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax 'i64)))
                  (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (sextend i128 (iconst i64 (?v4)))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0))
                     (?x6 (match-fits-in-64 ?x5)))
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x6)))
                  (?c_reextended (i64-sextend-u64 ?x6 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v7 (imm64 ?c_masked))) (yield-rewrite (iconst (?x6) (?v7)))))))))))

  ;; ISLE: (rule (simplify (band ty x x)) (subsume x))
  ((band ?x ?x)
   ?x)

  ;; ISLE: (rule (simplify (band ty x (iconst_s ty -1))) (subsume x))
  ((band ?x (iconst (?ty) (?imm0)))
   ?x
   :guard (eql (i64-sextend-imm64 ?ty ?imm0) -1))

  ;; ISLE: (rule (simplify (band ty x zero @ (all_zero ty))) (subsume zero))
  ((band ?x (?op0 (?ty) 0))
   (?op0 (?ty) 0)
   :guard (member ?op0 '(iconst vconst)))
  ((band ?x (?op1 0))
   (?op1 0)
   :guard (member ?op1 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (band ty zero @ (all_zero ty) x)) (subsume zero))
  ((band (?op0 (?ty) 0) ?x)
   (?op0 (?ty) 0)
   :guard (member ?op0 '(iconst vconst)))
  ((band (?op1 0) ?x)
   (?op1 0)
   :guard (member ?op1 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (band ty x (bnot ty x))) (subsume (all_zero ty)))
  ((band ?x (bnot ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty0)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify (band ty (bnot ty x) x)) (subsume (all_zero ty)))
  ((band (bnot ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty0)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify (bxor ty (band ty X Y) (bxor ty X Y))) (bor ty X Y))
  ((bxor (band ?x ?y) (bxor ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bnot ty (bnot ty x))) (subsume x))
  ((bnot (bnot ?x))
   ?x)

  ;; ISLE: (rule (simplify (bor ty (band ty x y) z @ (bnot ty y))) (bor ty x z))
  ((bor (band ?x ?y) (bnot ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor ?x (bnot ?y))))))

  ;; ISLE: (rule (simplify (bor ty z @ (bnot ty y) (band ty x y))) (bor ty x z))
  ((bor (bnot ?y) (band ?x ?y))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bor ty (band ty x (iconst_u ty y)) z @ (iconst_u ty zk))) (if-let true (u64_eq
  ;; ISLE:     (u64_and (ty_mask ty) zk) (u64_and (ty_mask ty) (u64_not y)))) (bor ty x z))
  ((bor (band ?x (iconst (?ty) (?y))) (iconst (?ty0) (?zk)))
   (bor ?x (iconst (?ty0) (?zk)))
   :guard (and (eql ?ty0 ?ty)
               (u64-eq (u64-and (ty-mask ?ty) ?zk) (u64-and (ty-mask ?ty) (u64-not ?y)))))

  ;; ISLE: (rule (simplify (bxor ty x (iconst_s ty -1))) (bnot ty x))
  ((bxor ?x (iconst (?ty) (?imm0)))
   (bnot ?x)
   :guard (eql (i64-sextend-imm64 ?ty ?imm0) -1))

  ;; ISLE: (rule (simplify (sshr ty (bor ty x (ineg ty x)) (iconst_u ty shift_amt))) (if-let true (u64_eq
  ;; ISLE:     shift_amt (ty_shift_mask ty))) (bmask ty x))
  ((sshr (bor ?x (ineg ?x)) (iconst (?ty1) (?shift_amt)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?ty1 ?ty0) (u64-eq ?shift_amt (ty-shift-mask ?ty0)))
       (yield-rewrite (bmask (?ty0) ?x)))))

  ;; ISLE: (rule (simplify (sshr ty (bor ty (ineg ty x) x) (iconst_u ty shift_amt))) (if-let true (u64_eq
  ;; ISLE:     shift_amt (ty_shift_mask ty))) (bmask ty x))
  ((sshr (bor (ineg ?x) ?x) (iconst (?ty1) (?shift_amt)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?ty1 ?ty0) (u64-eq ?shift_amt (ty-shift-mask ?ty0)))
       (yield-rewrite (bmask (?ty0) ?x)))))

  ;; ISLE: (rule (simplify (bmask $I8 cmp @ (icmp $I8 _ _ _))) (ineg $I8 cmp))
  ((bmask i8 (icmp ?_0 ?_1 ?_2))
   :eval
   (when-let* ((?ty3 (clif-type ?_1))
               (?ty4 (ty-as-truthy ?ty3)))
     (when (eq ?ty4 'i8) (yield-rewrite (ineg (icmp ?_0 ?_1 ?_2))))))

  ;; ISLE: (rule (simplify (bmask ty v)) (if-let x (truthy v)) (bmask ty x))
  ((bmask ?ty (sextend ?t0 ?x))
   (bmask ?ty ?x))
  ((bmask ?ty (uextend ?t1 ?x))
   (bmask ?ty ?x))
  ((bmask ?ty (bmask ?t2 ?x))
   (bmask ?ty ?x))
  ((bmask ?ty (ineg ?x))
   (bmask ?ty ?x))
  ((bmask ?ty (bswap ?x))
   (bmask ?ty ?x))
  ((bmask ?ty (bitrev ?x))
   (bmask ?ty ?x))
  ((bmask ?ty (popcnt ?x))
   (bmask ?ty ?x))
  ((bmask ?ty (rotl ?x ?_3))
   (bmask ?ty ?x))
  ((bmask ?ty (rotr ?x ?_4))
   (bmask ?ty ?x))
  ((bmask ?ty (select ?x (iconst ?t5 (?k6)) (?op9 ?t8 0)))
   :eval
   (when-let* ((?x7 (match-u64-matches-non-zero ?k6)))
     (when (member ?op9 '(iconst vconst)) (yield-rewrite (bmask ?ty ?x)))))
  ((bmask ?ty (select ?x (iconst ?t5 (?k6)) (?op10 0)))
   :eval
   (when-let* ((?x7 (match-u64-matches-non-zero ?k6)))
     (when (member ?op10 '(f16const f32const f64const f128const)) (yield-rewrite (bmask ?ty ?x)))))
  ((bmask ?ty (icmp ne ?x (?op13 ?t12 0)))
   (bmask ?ty ?x)
   :guard (member ?op13 '(iconst vconst)))
  ((bmask ?ty (icmp ne ?x (?op14 0)))
   (bmask ?ty ?x)
   :guard (member ?op14 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (select ty v t f)) (if-let c (truthy v)) (select ty c t f))
  ((select (sextend ?t1 ?x) ?t ?f)
   (select ?x ?t ?f))
  ((select (uextend ?t2 ?x) ?t ?f)
   (select ?x ?t ?f))
  ((select (bmask ?t3 ?x) ?t ?f)
   (select ?x ?t ?f))
  ((select (ineg ?x) ?t ?f)
   (select ?x ?t ?f))
  ((select (bswap ?x) ?t ?f)
   (select ?x ?t ?f))
  ((select (bitrev ?x) ?t ?f)
   (select ?x ?t ?f))
  ((select (popcnt ?x) ?t ?f)
   (select ?x ?t ?f))
  ((select (rotl ?x ?_4) ?t ?f)
   (select ?x ?t ?f))
  ((select (rotr ?x ?_5) ?t ?f)
   (select ?x ?t ?f))
  ((select (select ?x (iconst ?t6 (?k7)) (?op10 ?t9 0)) ?t ?f)
   :eval
   (when-let* ((?x8 (match-u64-matches-non-zero ?k7)))
     (when (member ?op10 '(iconst vconst)) (yield-rewrite (select ?x ?t ?f)))))
  ((select (select ?x (iconst ?t6 (?k7)) (?op11 0)) ?t ?f)
   :eval
   (when-let* ((?x8 (match-u64-matches-non-zero ?k7)))
     (when (member ?op11 '(f16const f32const f64const f128const)) (yield-rewrite (select ?x ?t ?f)))))
  ((select (icmp ne ?x (?op14 ?t13 0)) ?t ?f)
   (select ?x ?t ?f)
   :guard (member ?op14 '(iconst vconst)))
  ((select (icmp ne ?x (?op15 0)) ?t ?f)
   (select ?x ?t ?f)
   :guard (member ?op15 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (ne cty v (all_zero _))) (if-let c (truthy v)) (if-let (value_type
  ;; ISLE:     (ty_int_ref_scalar_64_extract ty)) c) (ne cty c (all_zero ty)))
  ((icmp ne (sextend (?t3) ?x) (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?ty4 (clif-type ?x))
                 (?x5 (match-ty-int-ref-scalar-64-extract ?ty4)))
       (yield-rewrite (icmp ne ?x (iconst (?x5) 0))))))
  ((icmp ne (uextend (?t6) ?x) (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?ty7 (clif-type ?x))
                 (?x8 (match-ty-int-ref-scalar-64-extract ?ty7)))
       (yield-rewrite (icmp ne ?x (iconst (?x8) 0))))))
  ((icmp ne (bmask (?t9) ?x) (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?ty10 (clif-type ?x))
                 (?x11 (match-ty-int-ref-scalar-64-extract ?ty10)))
       (yield-rewrite (icmp ne ?x (iconst (?x11) 0))))))
  ((icmp ne (ineg ?x) (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?ty12 (clif-type ?x))
                 (?x13 (match-ty-int-ref-scalar-64-extract ?ty12)))
       (yield-rewrite (icmp ne ?x (iconst (?x13) 0))))))
  ((icmp ne (bswap ?x) (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?ty14 (clif-type ?x))
                 (?x15 (match-ty-int-ref-scalar-64-extract ?ty14)))
       (yield-rewrite (icmp ne ?x (iconst (?x15) 0))))))
  ((icmp ne (bitrev ?x) (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?ty16 (clif-type ?x))
                 (?x17 (match-ty-int-ref-scalar-64-extract ?ty16)))
       (yield-rewrite (icmp ne ?x (iconst (?x17) 0))))))
  ((icmp ne (popcnt ?x) (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?ty18 (clif-type ?x))
                 (?x19 (match-ty-int-ref-scalar-64-extract ?ty18)))
       (yield-rewrite (icmp ne ?x (iconst (?x19) 0))))))
  ((icmp ne (rotl ?x ?_20) (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?ty21 (clif-type ?x))
                 (?x22 (match-ty-int-ref-scalar-64-extract ?ty21)))
       (yield-rewrite (icmp ne ?x (iconst (?x22) 0))))))
  ((icmp ne (rotr ?x ?_23) (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?ty24 (clif-type ?x))
                 (?x25 (match-ty-int-ref-scalar-64-extract ?ty24)))
       (yield-rewrite (icmp ne ?x (iconst (?x25) 0))))))
  ((icmp ne (select ?x (iconst (?t26) (?k27)) (?op30 (?t29) 0)) (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?x28 (match-u64-matches-non-zero ?k27)))
       (when (member ?op30 '(iconst vconst))
         (when-let* ((?ty31 (clif-type ?x))
                     (?x32 (match-ty-int-ref-scalar-64-extract ?ty31)))
           (yield-rewrite (icmp ne ?x (iconst (?x32) 0))))))))
  ((icmp ne (select ?x (iconst (?t26) (?k27)) (?op33 0)) (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?x28 (match-u64-matches-non-zero ?k27)))
       (when (member ?op33 '(f16const f32const f64const f128const))
         (when-let* ((?ty35 (clif-type ?x))
                     (?x36 (match-ty-int-ref-scalar-64-extract ?ty35)))
           (yield-rewrite (icmp ne ?x (iconst (?x36) 0))))))))
  ((icmp ne (icmp ne ?x (?op38 (?t37) 0)) (?op1 (?t0) 0))
   :eval
   (when (and (member ?op1 '(iconst vconst)) (member ?op38 '(iconst vconst)))
     (when-let* ((?ty39 (clif-type ?x))
                 (?x40 (match-ty-int-ref-scalar-64-extract ?ty39)))
       (yield-rewrite (icmp ne ?x (iconst (?x40) 0))))))
  ((icmp ne (icmp ne ?x (?op41 0)) (?op1 (?t0) 0))
   :eval
   (when (and (member ?op1 '(iconst vconst)) (member ?op41 '(f16const f32const f64const f128const)))
     (when-let* ((?ty43 (clif-type ?x))
                 (?x44 (match-ty-int-ref-scalar-64-extract ?ty43)))
       (yield-rewrite (icmp ne ?x (iconst (?x44) 0))))))
  ((icmp ne (sextend (?t48) ?x) (?op45 0))
   :eval
   (when (member ?op45 '(f16const f32const f64const f128const))
     (when-let* ((?ty49 (clif-type ?x))
                 (?x50 (match-ty-int-ref-scalar-64-extract ?ty49)))
       (yield-rewrite (icmp ne ?x (iconst (?x50) 0))))))
  ((icmp ne (uextend (?t51) ?x) (?op45 0))
   :eval
   (when (member ?op45 '(f16const f32const f64const f128const))
     (when-let* ((?ty52 (clif-type ?x))
                 (?x53 (match-ty-int-ref-scalar-64-extract ?ty52)))
       (yield-rewrite (icmp ne ?x (iconst (?x53) 0))))))
  ((icmp ne (bmask (?t54) ?x) (?op45 0))
   :eval
   (when (member ?op45 '(f16const f32const f64const f128const))
     (when-let* ((?ty55 (clif-type ?x))
                 (?x56 (match-ty-int-ref-scalar-64-extract ?ty55)))
       (yield-rewrite (icmp ne ?x (iconst (?x56) 0))))))
  ((icmp ne (ineg ?x) (?op45 0))
   :eval
   (when (member ?op45 '(f16const f32const f64const f128const))
     (when-let* ((?ty57 (clif-type ?x))
                 (?x58 (match-ty-int-ref-scalar-64-extract ?ty57)))
       (yield-rewrite (icmp ne ?x (iconst (?x58) 0))))))
  ((icmp ne (bswap ?x) (?op45 0))
   :eval
   (when (member ?op45 '(f16const f32const f64const f128const))
     (when-let* ((?ty59 (clif-type ?x))
                 (?x60 (match-ty-int-ref-scalar-64-extract ?ty59)))
       (yield-rewrite (icmp ne ?x (iconst (?x60) 0))))))
  ((icmp ne (bitrev ?x) (?op45 0))
   :eval
   (when (member ?op45 '(f16const f32const f64const f128const))
     (when-let* ((?ty61 (clif-type ?x))
                 (?x62 (match-ty-int-ref-scalar-64-extract ?ty61)))
       (yield-rewrite (icmp ne ?x (iconst (?x62) 0))))))
  ((icmp ne (popcnt ?x) (?op45 0))
   :eval
   (when (member ?op45 '(f16const f32const f64const f128const))
     (when-let* ((?ty63 (clif-type ?x))
                 (?x64 (match-ty-int-ref-scalar-64-extract ?ty63)))
       (yield-rewrite (icmp ne ?x (iconst (?x64) 0))))))
  ((icmp ne (rotl ?x ?_65) (?op45 0))
   :eval
   (when (member ?op45 '(f16const f32const f64const f128const))
     (when-let* ((?ty66 (clif-type ?x))
                 (?x67 (match-ty-int-ref-scalar-64-extract ?ty66)))
       (yield-rewrite (icmp ne ?x (iconst (?x67) 0))))))
  ((icmp ne (rotr ?x ?_68) (?op45 0))
   :eval
   (when (member ?op45 '(f16const f32const f64const f128const))
     (when-let* ((?ty69 (clif-type ?x))
                 (?x70 (match-ty-int-ref-scalar-64-extract ?ty69)))
       (yield-rewrite (icmp ne ?x (iconst (?x70) 0))))))
  ((icmp ne (select ?x (iconst (?t71) (?k72)) (?op75 (?t74) 0)) (?op45 0))
   :eval
   (when (member ?op45 '(f16const f32const f64const f128const))
     (when-let* ((?x73 (match-u64-matches-non-zero ?k72)))
       (when (member ?op75 '(iconst vconst))
         (when-let* ((?ty76 (clif-type ?x))
                     (?x77 (match-ty-int-ref-scalar-64-extract ?ty76)))
           (yield-rewrite (icmp ne ?x (iconst (?x77) 0))))))))
  ((icmp ne (select ?x (iconst (?t71) (?k72)) (?op78 0)) (?op45 0))
   :eval
   (when (member ?op45 '(f16const f32const f64const f128const))
     (when-let* ((?x73 (match-u64-matches-non-zero ?k72)))
       (when (member ?op78 '(f16const f32const f64const f128const))
         (when-let* ((?ty80 (clif-type ?x))
                     (?x81 (match-ty-int-ref-scalar-64-extract ?ty80)))
           (yield-rewrite (icmp ne ?x (iconst (?x81) 0))))))))
  ((icmp ne (icmp ne ?x (?op83 (?t82) 0)) (?op45 0))
   :eval
   (when (and (member ?op45 '(f16const f32const f64const f128const)) (member ?op83 '(iconst vconst)))
     (when-let* ((?ty84 (clif-type ?x))
                 (?x85 (match-ty-int-ref-scalar-64-extract ?ty84)))
       (yield-rewrite (icmp ne ?x (iconst (?x85) 0))))))
  ((icmp ne (icmp ne ?x (?op86 0)) (?op45 0))
   :eval
   (when (and (member ?op45 '(f16const f32const f64const f128const)) (member ?op86 '(f16const f32const f64const f128const)))
     (when-let* ((?ty88 (clif-type ?x))
                 (?x89 (match-ty-int-ref-scalar-64-extract ?ty88)))
       (yield-rewrite (icmp ne ?x (iconst (?x89) 0))))))

  ;; ISLE: (rule (simplify (sextend ty (bmask _ x))) (bmask ty x))
  ((sextend ?ty (bmask ?t0 ?x))
   (bmask ?ty ?x))

  ;; ISLE: (rule (simplify (ireduce ty (bmask _ x))) (bmask ty x))
  ((ireduce ?ty (bmask ?t0 ?x))
   (bmask ?ty ?x))

  ;; ISLE: (rule (simplify (bswap ty (bswap ty x))) (subsume x))
  ((bswap (bswap ?x))
   ?x)

  ;; ISLE: (rule (simplify (bitrev ty (bitrev ty x))) (subsume x))
  ((bitrev (bitrev ?x))
   ?x)

  ;; ISLE: (rule (simplify (bor ty @ $I32 (bor ty (ishl ty x (iconst_u ty 24)) (ishl ty (band ty x
  ;; ISLE:     (iconst_u ty 65280)) (iconst_u ty 8))) (bor ty (band ty (ushr ty x (iconst_u ty 8))
  ;; ISLE:     (iconst_u ty 65280)) (ushr ty x (iconst_u ty 24))))) (bswap ty x))
  ((bor (bor (ishl ?x (iconst (?ty) 24)) (ishl (band ?x (iconst (?ty1) 65280)) (iconst (?ty2) 8))) (bor (band (ushr ?x (iconst (?ty3) 8)) (iconst (?ty4) 65280)) (ushr ?x (iconst (?ty5) 24))))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?ty0 ?ty) (eql ?ty1 ?ty) (eql ?ty0 ?ty) (eql ?ty2 ?ty) (eql ?ty0 ?ty) (eql ?ty0 ?ty) (eql ?ty3 ?ty) (eql ?ty0 ?ty) (eql ?ty4 ?ty) (eql ?ty0 ?ty) (eql ?ty5 ?ty) (eql ?ty0 ?ty) (eql ?ty0 ?ty) (eql ?ty0 ?ty) (eq ?ty 'i32))
       (yield-rewrite (bswap ?x)))))

  ;; ISLE: (rule (simplify (bor ty @ $I64 (bor ty (bor ty (ishl ty x (iconst_u ty 56)) (ishl ty (band ty x
  ;; ISLE:     (iconst_u ty 65280)) (iconst_u ty 40))) (bor ty (ishl ty (band ty x (iconst_u ty 16711680))
  ;; ISLE:     (iconst_u ty 24)) (ishl ty (band ty x (iconst_u ty 4278190080)) (iconst_u ty 8)))) (bor ty
  ;; ISLE:     (bor ty (band ty (ushr ty x (iconst_u ty 8)) (iconst_u ty 4278190080)) (band ty (ushr ty x
  ;; ISLE:     (iconst_u ty 24)) (iconst_u ty 16711680))) (bor ty (band ty (ushr ty x (iconst_u ty 40))
  ;; ISLE:     (iconst_u ty 65280)) (ushr ty x (iconst_u ty 56)))))) (bswap ty x))
  ((bor (bor (bor (ishl ?x (iconst (?ty) 56)) (ishl (band ?x (iconst (?ty1) 65280)) (iconst (?ty2) 40))) (bor (ishl (band ?x (iconst (?ty3) 16711680)) (iconst (?ty4) 24)) (ishl (band ?x (iconst (?ty5) 4278190080)) (iconst (?ty6) 8)))) (bor (bor (band (ushr ?x (iconst (?ty7) 8)) (iconst (?ty8) 4278190080)) (band (ushr ?x (iconst (?ty9) 24)) (iconst (?ty10) 16711680))) (bor (band (ushr ?x (iconst (?ty11) 40)) (iconst (?ty12) 65280)) (ushr ?x (iconst (?ty13) 56)))))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?ty0 ?ty) (eql ?ty1 ?ty) (eql ?ty0 ?ty) (eql ?ty2 ?ty) (eql ?ty0 ?ty) (eql ?ty0 ?ty) (eql ?ty3 ?ty) (eql ?ty0 ?ty) (eql ?ty4 ?ty) (eql ?ty0 ?ty) (eql ?ty5 ?ty) (eql ?ty0 ?ty) (eql ?ty6 ?ty) (eql ?ty0 ?ty) (eql ?ty0 ?ty) (eql ?ty0 ?ty) (eql ?ty7 ?ty) (eql ?ty0 ?ty) (eql ?ty8 ?ty) (eql ?ty0 ?ty) (eql ?ty9 ?ty) (eql ?ty0 ?ty) (eql ?ty10 ?ty) (eql ?ty0 ?ty) (eql ?ty0 ?ty) (eql ?ty11 ?ty) (eql ?ty0 ?ty) (eql ?ty12 ?ty) (eql ?ty0 ?ty) (eql ?ty13 ?ty) (eql ?ty0 ?ty) (eql ?ty0 ?ty) (eql ?ty0 ?ty) (eql ?ty0 ?ty) (eq ?ty 'i64))
       (yield-rewrite (bswap ?x)))))

  ;; ISLE: (rule (simplify (bxor ty (bor ty x y) (band ty x y))) (bxor ty x y))
  ((bxor (bor ?x ?y) (band ?x ?y))
   (bxor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bor ty x y) x)) (bor ty x y))
  ((bor (bor ?x ?y) ?x)
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bor ty x y) y)) (bor ty x y))
  ((bor (bor ?x ?y) ?y)
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty x (bor ty x y))) (bor ty x y))
  ((bor ?x (bor ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty y (bor ty x y))) (bor ty x y))
  ((bor ?y (bor ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (band ty (band ty x y) x)) (band ty x y))
  ((band (band ?x ?y) ?x)
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (band ty x y) y)) (band ty x y))
  ((band (band ?x ?y) ?y)
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty x (band ty x y))) (band ty x y))
  ((band ?x (band ?x ?y))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty y (band ty x y))) (band ty x y))
  ((band ?y (band ?x ?y))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bxor ty x (bnot ty y)) x)) (band ty x y))
  ((band (bxor ?x (bnot ?y)) ?x)
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bxor ty (bnot ty y) x) x)) (band ty x y))
  ((band (bxor (bnot ?y) ?x) ?x)
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty x (bxor ty x (bnot ty y)))) (band ty x y))
  ((band ?x (bxor ?x (bnot ?y)))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty x (bxor ty (bnot ty y) x))) (band ty x y))
  ((band ?x (bxor (bnot ?y) ?x))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (band ty x y) (bxor ty x y))) (bor ty x y))
  ((iadd (band ?x ?y) (bxor ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (bxor ty x y) (band ty x y))) (bor ty x y))
  ((iadd (bxor ?x ?y) (band ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (bor ty x y) (band ty x y))) (iadd ty x y))
  ((iadd (bor ?x ?y) (band ?x ?y))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (iadd ty (band ty x y) (bor ty x y))) (iadd ty x y))
  ((iadd (band ?x ?y) (bor ?x ?y))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (band ty x y) x)) x)
  ((bor (band ?x ?y) ?x)
   ?x)

  ;; ISLE: (rule (simplify (bor ty x (band ty x y))) x)
  ((bor ?x (band ?x ?y))
   ?x)

  ;; ISLE: (rule (simplify (bxor ty (bxor ty x y) y)) x)
  ((bxor (bxor ?x ?y) ?y)
   ?x)

  ;; ISLE: (rule (simplify (bxor ty y (bxor ty x y))) x)
  ((bxor ?y (bxor ?x ?y))
   ?x)

  ;; ISLE: (rule (simplify (bor ty (band ty x y) (bnot ty x))) (bor ty y (bnot ty x)))
  ((bor (band ?x ?y) (bnot ?x))
   (bor ?y (bnot ?x)))

  ;; ISLE: (rule (simplify (bor ty (bnot ty x) (band ty x y))) (bor ty y (bnot ty x)))
  ((bor (bnot ?x) (band ?x ?y))
   (bor ?y (bnot ?x)))

  ;; ISLE: (rule (simplify (bxor ty (band ty z x) (band ty z y))) (band ty z (bxor ty x y)))
  ((bxor (band ?z ?x) (band ?z ?y))
   (band ?z (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (band ty x y) (bnot ty (bxor ty x y)))) (bnot ty (bxor ty x y)))
  ((bor (band ?x ?y) (bnot (bxor ?x ?y)))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bxor ty x y)) (band ty x y))) (bnot ty (bxor ty x y)))
  ((bor (bnot (bxor ?x ?y)) (band ?x ?y))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (band ty x y) (bnot ty (bxor ty y x)))) (bnot ty (bxor ty x y)))
  ((bor (band ?x ?y) (bnot (bxor ?y ?x)))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bxor ty y x)) (band ty x y))) (bnot ty (bxor ty x y)))
  ((bor (bnot (bxor ?y ?x)) (band ?x ?y))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (band ty y x) (bnot ty (bxor ty x y)))) (bnot ty (bxor ty x y)))
  ((bor (band ?y ?x) (bnot (bxor ?x ?y)))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bxor ty x y)) (band ty y x))) (bnot ty (bxor ty x y)))
  ((bor (bnot (bxor ?x ?y)) (band ?y ?x))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (band ty y x) (bnot ty (bxor ty y x)))) (bnot ty (bxor ty x y)))
  ((bor (band ?y ?x) (bnot (bxor ?y ?x)))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bxor ty y x)) (band ty y x))) (bnot ty (bxor ty x y)))
  ((bor (bnot (bxor ?y ?x)) (band ?y ?x))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (iadd ty (bor ty x y) (ineg ty y))) (band ty x (bnot ty y)))
  ((iadd (bor ?x ?y) (ineg ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band ?x (bnot ?y))))))

  ;; ISLE: (rule (simplify (iadd ty (ineg ty y) (bor ty x y))) (band ty x (bnot ty y)))
  ((iadd (ineg ?y) (bor ?x ?y))
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (iadd ty (bor ty y x) (ineg ty y))) (band ty x (bnot ty y)))
  ((iadd (bor ?y ?x) (ineg ?y))
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (iadd ty (ineg ty y) (bor ty y x))) (band ty x (bnot ty y)))
  ((iadd (ineg ?y) (bor ?y ?x))
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (band ty (bor ty x y) x)) x)
  ((band (bor ?x ?y) ?x)
   ?x)

  ;; ISLE: (rule (simplify (band ty x (bor ty x y))) x)
  ((band ?x (bor ?x ?y))
   ?x)

  ;; ISLE: (rule (simplify (band ty (bor ty y x) x)) x)
  ((band (bor ?y ?x) ?x)
   ?x)

  ;; ISLE: (rule (simplify (band ty x (bor ty y x))) x)
  ((band ?x (bor ?y ?x))
   ?x)

  ;; ISLE: (rule (simplify (band ty (bor ty x z) (bor ty y z))) (bor ty (band ty x y) z))
  ((band (bor ?x ?z) (bor ?y ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor (band ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (band ty (bor ty y z) (bor ty x z))) (bor ty (band ty x y) z))
  ((band (bor ?y ?z) (bor ?x ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor (band ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (band ty (bor ty x z) (bor ty z y))) (bor ty (band ty x y) z))
  ((band (bor ?x ?z) (bor ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor (band ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (band ty (bor ty z y) (bor ty x z))) (bor ty (band ty x y) z))
  ((band (bor ?z ?y) (bor ?x ?z))
   (bor (band ?x ?y) ?z))

  ;; ISLE: (rule (simplify (band ty (bor ty z x) (bor ty y z))) (bor ty (band ty x y) z))
  ((band (bor ?z ?x) (bor ?y ?z))
   (bor (band ?x ?y) ?z))

  ;; ISLE: (rule (simplify (band ty (bor ty y z) (bor ty z x))) (bor ty (band ty x y) z))
  ((band (bor ?y ?z) (bor ?z ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor (band ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (band ty (bor ty z x) (bor ty z y))) (bor ty (band ty x y) z))
  ((band (bor ?z ?x) (bor ?z ?y))
   (bor (band ?x ?y) ?z))

  ;; ISLE: (rule (simplify (band ty (bor ty z y) (bor ty z x))) (bor ty (band ty x y) z))
  ((band (bor ?z ?y) (bor ?z ?x))
   (bor (band ?x ?y) ?z))

  ;; ISLE: (rule (simplify (bor ty (band ty x z) (band ty y z))) (band ty (bor ty x y) z))
  ((bor (band ?x ?z) (band ?y ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band (bor ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (bor ty (band ty y z) (band ty x z))) (band ty (bor ty x y) z))
  ((bor (band ?y ?z) (band ?x ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band (bor ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (bor ty (band ty x z) (band ty z y))) (band ty (bor ty x y) z))
  ((bor (band ?x ?z) (band ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band (bor ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (bor ty (band ty z y) (band ty x z))) (band ty (bor ty x y) z))
  ((bor (band ?z ?y) (band ?x ?z))
   (band (bor ?x ?y) ?z))

  ;; ISLE: (rule (simplify (bor ty (band ty z x) (band ty y z))) (band ty (bor ty x y) z))
  ((bor (band ?z ?x) (band ?y ?z))
   (band (bor ?x ?y) ?z))

  ;; ISLE: (rule (simplify (bor ty (band ty y z) (band ty z x))) (band ty (bor ty x y) z))
  ((bor (band ?y ?z) (band ?z ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band (bor ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (bor ty (band ty z x) (band ty z y))) (band ty (bor ty x y) z))
  ((bor (band ?z ?x) (band ?z ?y))
   (band (bor ?x ?y) ?z))

  ;; ISLE: (rule (simplify (bor ty (band ty z y) (band ty z x))) (band ty (bor ty x y) z))
  ((bor (band ?z ?y) (band ?z ?x))
   (band (bor ?x ?y) ?z))

  ;; ISLE: (rule (simplify (bxor ty (bor ty x y) (bor ty x (bnot ty y)))) (bnot ty x))
  ((bxor (bor ?x ?y) (bor ?x (bnot ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bnot ?x)))))

  ;; ISLE: (rule (simplify (bxor ty (bor ty x (bnot ty y)) (bor ty x y))) (bnot ty x))
  ((bxor (bor ?x (bnot ?y)) (bor ?x ?y))
   (bnot ?x))

  ;; ISLE: (rule (simplify (bxor ty (bor ty x y) (bor ty (bnot ty y) x))) (bnot ty x))
  ((bxor (bor ?x ?y) (bor (bnot ?y) ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0)) (yield-rewrite (bnot ?x)))))

  ;; ISLE: (rule (simplify (bxor ty (bor ty (bnot ty y) x) (bor ty x y))) (bnot ty x))
  ((bxor (bor (bnot ?y) ?x) (bor ?x ?y))
   (bnot ?x))

  ;; ISLE: (rule (simplify (bxor ty (bor ty y x) (bor ty x (bnot ty y)))) (bnot ty x))
  ((bxor (bor ?y ?x) (bor ?x (bnot ?y)))
   (bnot ?x))

  ;; ISLE: (rule (simplify (bxor ty (bor ty x (bnot ty y)) (bor ty y x))) (bnot ty x))
  ((bxor (bor ?x (bnot ?y)) (bor ?y ?x))
   (bnot ?x))

  ;; ISLE: (rule (simplify (bxor ty (bor ty y x) (bor ty (bnot ty y) x))) (bnot ty x))
  ((bxor (bor ?y ?x) (bor (bnot ?y) ?x))
   (bnot ?x))

  ;; ISLE: (rule (simplify (bxor ty (bor ty (bnot ty y) x) (bor ty y x))) (bnot ty x))
  ((bxor (bor (bnot ?y) ?x) (bor ?y ?x))
   (bnot ?x))

  ;; ISLE: (rule (simplify (band ty (bnot ty x) (bnot ty y))) (bnot ty (bor ty x y)))
  ((band (bnot ?x) (bnot ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bnot (bor ?x ?y))))))

  ;; ISLE: (rule (simplify (band ty (bnot ty y) (bnot ty x))) (bnot ty (bor ty x y)))
  ((band (bnot ?y) (bnot ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bnot (bor ?x ?y))))))

  ;; ISLE: (rule (simplify (bor ty (bnot ty x) (bnot ty y))) (bnot ty (band ty x y)))
  ((bor (bnot ?x) (bnot ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bnot (band ?x ?y))))))

  ;; ISLE: (rule (simplify (bor ty (bnot ty y) (bnot ty x))) (bnot ty (band ty x y)))
  ((bor (bnot ?y) (bnot ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bnot (band ?x ?y))))))

  ;; ISLE: (rule (simplify (bor ty (bxor ty (bxor ty x y) z) x)) (bor ty (bxor ty y z) x))
  ((bor (bxor (bxor ?x ?y) ?z) ?x)
   (bor (bxor ?y ?z) ?x))

  ;; ISLE: (rule (simplify (bor ty x (bxor ty (bxor ty x y) z))) (bor ty (bxor ty y z) x))
  ((bor ?x (bxor (bxor ?x ?y) ?z))
   (bor (bxor ?y ?z) ?x))

  ;; ISLE: (rule (simplify (bor ty (bxor ty z (bxor ty x y)) x)) (bor ty (bxor ty y z) x))
  ((bor (bxor ?z (bxor ?x ?y)) ?x)
   (bor (bxor ?y ?z) ?x))

  ;; ISLE: (rule (simplify (bor ty x (bxor ty z (bxor ty x y)))) (bor ty (bxor ty y z) x))
  ((bor ?x (bxor ?z (bxor ?x ?y)))
   (bor (bxor ?y ?z) ?x))

  ;; ISLE: (rule (simplify (bor ty (bxor ty (bxor ty y x) z) x)) (bor ty (bxor ty y z) x))
  ((bor (bxor (bxor ?y ?x) ?z) ?x)
   (bor (bxor ?y ?z) ?x))

  ;; ISLE: (rule (simplify (bor ty x (bxor ty (bxor ty y x) z))) (bor ty (bxor ty y z) x))
  ((bor ?x (bxor (bxor ?y ?x) ?z))
   (bor (bxor ?y ?z) ?x))

  ;; ISLE: (rule (simplify (bor ty (bxor ty z (bxor ty y x)) x)) (bor ty (bxor ty y z) x))
  ((bor (bxor ?z (bxor ?y ?x)) ?x)
   (bor (bxor ?y ?z) ?x))

  ;; ISLE: (rule (simplify (bor ty x (bxor ty z (bxor ty y x)))) (bor ty (bxor ty y z) x))
  ((bor ?x (bxor ?z (bxor ?y ?x)))
   (bor (bxor ?y ?z) ?x))

  ;; ISLE: (rule (simplify (eq ty (bxor cty x z) (bxor cty y z))) (eq ty x y))
  ((icmp eq (bxor ?x ?z) (bxor ?y ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))

  ;; ISLE: (rule (simplify (eq ty (bxor cty y z) (bxor cty x z))) (eq ty x y))
  ((icmp eq (bxor ?y ?z) (bxor ?x ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))

  ;; ISLE: (rule (simplify (eq ty (bxor cty x z) (bxor cty z y))) (eq ty x y))
  ((icmp eq (bxor ?x ?z) (bxor ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))

  ;; ISLE: (rule (simplify (eq ty (bxor cty z y) (bxor cty x z))) (eq ty x y))
  ((icmp eq (bxor ?z ?y) (bxor ?x ?z))
   (icmp eq ?x ?y))

  ;; ISLE: (rule (simplify (eq ty (bxor cty z x) (bxor cty y z))) (eq ty x y))
  ((icmp eq (bxor ?z ?x) (bxor ?y ?z))
   (icmp eq ?x ?y))

  ;; ISLE: (rule (simplify (eq ty (bxor cty y z) (bxor cty z x))) (eq ty x y))
  ((icmp eq (bxor ?y ?z) (bxor ?z ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))

  ;; ISLE: (rule (simplify (eq ty (bxor cty z x) (bxor cty z y))) (eq ty x y))
  ((icmp eq (bxor ?z ?x) (bxor ?z ?y))
   (icmp eq ?x ?y))

  ;; ISLE: (rule (simplify (eq ty (bxor cty z y) (bxor cty z x))) (eq ty x y))
  ((icmp eq (bxor ?z ?y) (bxor ?z ?x))
   (icmp eq ?x ?y))

  ;; ISLE: (rule (simplify (bor ty y (bnot ty (bor ty x y)))) (bor ty y (bnot ty x)))
  ((bor ?y (bnot (bor ?x ?y)))
   (bor ?y (bnot ?x)))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bor ty x y)) y)) (bor ty y (bnot ty x)))
  ((bor (bnot (bor ?x ?y)) ?y)
   (bor ?y (bnot ?x)))

  ;; ISLE: (rule (simplify (bor ty y (bnot ty (bor ty y x)))) (bor ty y (bnot ty x)))
  ((bor ?y (bnot (bor ?y ?x)))
   (bor ?y (bnot ?x)))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bor ty y x)) y)) (bor ty y (bnot ty x)))
  ((bor (bnot (bor ?y ?x)) ?y)
   (bor ?y (bnot ?x)))

  ;; ISLE: (rule (simplify (band ty y (bnot ty (band ty x y)))) (band ty y (bnot ty x)))
  ((band ?y (bnot (band ?x ?y)))
   (band ?y (bnot ?x)))

  ;; ISLE: (rule (simplify (band ty (bnot ty (band ty x y)) y)) (band ty y (bnot ty x)))
  ((band (bnot (band ?x ?y)) ?y)
   (band ?y (bnot ?x)))

  ;; ISLE: (rule (simplify (band ty y (bnot ty (band ty y x)))) (band ty y (bnot ty x)))
  ((band ?y (bnot (band ?y ?x)))
   (band ?y (bnot ?x)))

  ;; ISLE: (rule (simplify (band ty (bnot ty (band ty y x)) y)) (band ty y (bnot ty x)))
  ((band (bnot (band ?y ?x)) ?y)
   (band ?y (bnot ?x)))

  ;; ISLE: (rule (simplify (bxor ty (bnot ty x) (bor ty x y))) (bor ty x (bnot ty y)))
  ((bxor (bnot ?x) (bor ?x ?y))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty (bor ty x y) (bnot ty x))) (bor ty x (bnot ty y)))
  ((bxor (bor ?x ?y) (bnot ?x))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty (bnot ty x) (bor ty y x))) (bor ty x (bnot ty y)))
  ((bxor (bnot ?x) (bor ?y ?x))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty (bor ty y x) (bnot ty x))) (bor ty x (bnot ty y)))
  ((bxor (bor ?y ?x) (bnot ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor ?x (bnot ?y))))))

  ;; ISLE: (rule (simplify (bor ty (slt ty x y) (sgt ty x y))) (ne ty x y))
  ((bor (icmp slt ?x ?y) (icmp sgt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (sgt ty x y) (slt ty x y))) (ne ty x y))
  ((bor (icmp sgt ?x ?y) (icmp slt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (slt ty x y) (slt ty y x))) (ne ty x y))
  ((bor (icmp slt ?x ?y) (icmp slt ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (slt ty y x) (slt ty x y))) (ne ty x y))
  ((bor (icmp slt ?y ?x) (icmp slt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (sgt ty y x) (sgt ty x y))) (ne ty x y))
  ((bor (icmp sgt ?y ?x) (icmp sgt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (sgt ty x y) (sgt ty y x))) (ne ty x y))
  ((bor (icmp sgt ?x ?y) (icmp sgt ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (sgt ty y x) (slt ty y x))) (ne ty x y))
  ((bor (icmp sgt ?y ?x) (icmp slt ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (slt ty y x) (sgt ty y x))) (ne ty x y))
  ((bor (icmp slt ?y ?x) (icmp sgt ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (ult ty x y) (ugt ty x y))) (ne ty x y))
  ((bor (icmp ult ?x ?y) (icmp ugt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (ugt ty x y) (ult ty x y))) (ne ty x y))
  ((bor (icmp ugt ?x ?y) (icmp ult ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (ult ty x y) (ult ty y x))) (ne ty x y))
  ((bor (icmp ult ?x ?y) (icmp ult ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (ult ty y x) (ult ty x y))) (ne ty x y))
  ((bor (icmp ult ?y ?x) (icmp ult ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (ugt ty y x) (ugt ty x y))) (ne ty x y))
  ((bor (icmp ugt ?y ?x) (icmp ugt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (ugt ty x y) (ugt ty y x))) (ne ty x y))
  ((bor (icmp ugt ?x ?y) (icmp ugt ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (ugt ty y x) (ult ty y x))) (ne ty x y))
  ((bor (icmp ugt ?y ?x) (icmp ult ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (ult ty y x) (ugt ty y x))) (ne ty x y))
  ((bor (icmp ult ?y ?x) (icmp ugt ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bnot ty (band ty (bnot ty x) y))) (bor ty x (bnot ty y)))
  ((bnot (band (bnot ?x) ?y))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bnot ty (band ty y (bnot ty x)))) (bor ty x (bnot ty y)))
  ((bnot (band ?y (bnot ?x)))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bnot ty (bor ty (bnot ty x) y))) (band ty x (bnot ty y)))
  ((bnot (bor (bnot ?x) ?y))
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bnot ty (bor ty y (bnot ty x)))) (band ty x (bnot ty y)))
  ((bnot (bor ?y (bnot ?x)))
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bor ty (ult ty x y) (eq ty x y))) (ule ty x y))
  ((bor (icmp ult ?x ?y) (icmp eq ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (eq ty x y) (ult ty x y))) (ule ty x y))
  ((bor (icmp eq ?x ?y) (icmp ult ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (ult ty x y) (eq ty y x))) (ule ty x y))
  ((bor (icmp ult ?x ?y) (icmp eq ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (eq ty y x) (ult ty x y))) (ule ty x y))
  ((bor (icmp eq ?y ?x) (icmp ult ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (ugt ty y x) (eq ty x y))) (ule ty x y))
  ((bor (icmp ugt ?y ?x) (icmp eq ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (eq ty x y) (ugt ty y x))) (ule ty x y))
  ((bor (icmp eq ?x ?y) (icmp ugt ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (ugt ty y x) (eq ty y x))) (ule ty x y))
  ((bor (icmp ugt ?y ?x) (icmp eq ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (eq ty y x) (ugt ty y x))) (ule ty x y))
  ((bor (icmp eq ?y ?x) (icmp ugt ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (slt ty x y) (eq ty x y))) (sle ty x y))
  ((bor (icmp slt ?x ?y) (icmp eq ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp sle ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (eq ty x y) (slt ty x y))) (sle ty x y))
  ((bor (icmp eq ?x ?y) (icmp slt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp sle ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (slt ty x y) (eq ty y x))) (sle ty x y))
  ((bor (icmp slt ?x ?y) (icmp eq ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp sle ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (eq ty y x) (slt ty x y))) (sle ty x y))
  ((bor (icmp eq ?y ?x) (icmp slt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp sle ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (sgt ty y x) (eq ty x y))) (sle ty x y))
  ((bor (icmp sgt ?y ?x) (icmp eq ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp sle ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (eq ty x y) (sgt ty y x))) (sle ty x y))
  ((bor (icmp eq ?x ?y) (icmp sgt ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp sle ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (sgt ty y x) (eq ty y x))) (sle ty x y))
  ((bor (icmp sgt ?y ?x) (icmp eq ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp sle ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (eq ty y x) (sgt ty y x))) (sle ty x y))
  ((bor (icmp eq ?y ?x) (icmp sgt ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp sle ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x z) (bxor ty (bxor ty x z) y))) (bor ty (bxor ty x z) y))
  ((bor (bxor ?x ?z) (bxor (bxor ?x ?z) ?y))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty (bxor ty x z) y) (bxor ty x z))) (bor ty (bxor ty x z) y))
  ((bor (bxor (bxor ?x ?z) ?y) (bxor ?x ?z))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x z) (bxor ty y (bxor ty x z)))) (bor ty (bxor ty x z) y))
  ((bor (bxor ?x ?z) (bxor ?y (bxor ?x ?z)))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty y (bxor ty x z)) (bxor ty x z))) (bor ty (bxor ty x z) y))
  ((bor (bxor ?y (bxor ?x ?z)) (bxor ?x ?z))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x z) (bxor ty (bxor ty z x) y))) (bor ty (bxor ty x z) y))
  ((bor (bxor ?x ?z) (bxor (bxor ?z ?x) ?y))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty (bxor ty z x) y) (bxor ty x z))) (bor ty (bxor ty x z) y))
  ((bor (bxor (bxor ?z ?x) ?y) (bxor ?x ?z))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x z) (bxor ty y (bxor ty z x)))) (bor ty (bxor ty x z) y))
  ((bor (bxor ?x ?z) (bxor ?y (bxor ?z ?x)))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty y (bxor ty z x)) (bxor ty x z))) (bor ty (bxor ty x z) y))
  ((bor (bxor ?y (bxor ?z ?x)) (bxor ?x ?z))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty z x) (bxor ty (bxor ty x z) y))) (bor ty (bxor ty x z) y))
  ((bor (bxor ?z ?x) (bxor (bxor ?x ?z) ?y))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty (bxor ty x z) y) (bxor ty z x))) (bor ty (bxor ty x z) y))
  ((bor (bxor (bxor ?x ?z) ?y) (bxor ?z ?x))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty z x) (bxor ty y (bxor ty x z)))) (bor ty (bxor ty x z) y))
  ((bor (bxor ?z ?x) (bxor ?y (bxor ?x ?z)))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty y (bxor ty x z)) (bxor ty z x))) (bor ty (bxor ty x z) y))
  ((bor (bxor ?y (bxor ?x ?z)) (bxor ?z ?x))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty z x) (bxor ty (bxor ty z x) y))) (bor ty (bxor ty x z) y))
  ((bor (bxor ?z ?x) (bxor (bxor ?z ?x) ?y))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty (bxor ty z x) y) (bxor ty z x))) (bor ty (bxor ty x z) y))
  ((bor (bxor (bxor ?z ?x) ?y) (bxor ?z ?x))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty z x) (bxor ty y (bxor ty z x)))) (bor ty (bxor ty x z) y))
  ((bor (bxor ?z ?x) (bxor ?y (bxor ?z ?x)))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty y (bxor ty z x)) (bxor ty z x))) (bor ty (bxor ty x z) y))
  ((bor (bxor ?y (bxor ?z ?x)) (bxor ?z ?x))
   (bor (bxor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty x (bxor ty x y))) (bor ty x y))
  ((bor ?x (bxor ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x y) x)) (bor ty x y))
  ((bor (bxor ?x ?y) ?x)
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty x (bxor ty y x))) (bor ty x y))
  ((bor ?x (bxor ?y ?x))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty y x) x)) (bor ty x y))
  ((bor (bxor ?y ?x) ?x)
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bnot ty (iadd ty (bnot ty x) y))) (isub ty x y))
  ((bnot (iadd (bnot ?x) ?y))
   (isub ?x ?y))

  ;; ISLE: (rule (simplify (bnot ty (iadd ty y (bnot ty x)))) (isub ty x y))
  ((bnot (iadd ?y (bnot ?x)))
   (isub ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x z) (bor ty y x))) (bor ty (bor ty y x) z))
  ((bor (bxor ?x ?z) (bor ?y ?x))
   (bor (bor ?y ?x) ?z))

  ;; ISLE: (rule (simplify (bor ty (bor ty y x) (bxor ty x z))) (bor ty (bor ty y x) z))
  ((bor (bor ?y ?x) (bxor ?x ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor (bor ?y ?x) ?z)))))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x z) (bor ty x y))) (bor ty (bor ty y x) z))
  ((bor (bxor ?x ?z) (bor ?x ?y))
   (bor (bor ?y ?x) ?z))

  ;; ISLE: (rule (simplify (bor ty (bor ty x y) (bxor ty x z))) (bor ty (bor ty y x) z))
  ((bor (bor ?x ?y) (bxor ?x ?z))
   (bor (bor ?y ?x) ?z))

  ;; ISLE: (rule (simplify (bor ty (bxor ty z x) (bor ty y x))) (bor ty (bor ty y x) z))
  ((bor (bxor ?z ?x) (bor ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?z))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor (bor ?y ?x) ?z)))))

  ;; ISLE: (rule (simplify (bor ty (bor ty y x) (bxor ty z x))) (bor ty (bor ty y x) z))
  ((bor (bor ?y ?x) (bxor ?z ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor (bor ?y ?x) ?z)))))

  ;; ISLE: (rule (simplify (bor ty (bxor ty z x) (bor ty x y))) (bor ty (bor ty y x) z))
  ((bor (bxor ?z ?x) (bor ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?z))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor (bor ?y ?x) ?z)))))

  ;; ISLE: (rule (simplify (bor ty (bor ty x y) (bxor ty z x))) (bor ty (bor ty y x) z))
  ((bor (bor ?x ?y) (bxor ?z ?x))
   (bor (bor ?y ?x) ?z))

  ;; ISLE: (rule (simplify (bxor ty (bor ty y x) (bxor ty y x))) (band ty x y))
  ((bxor (bor ?y ?x) (bxor ?y ?x))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (bxor ty (bxor ty y x) (bor ty y x))) (band ty x y))
  ((bxor (bxor ?y ?x) (bor ?y ?x))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (bxor ty (bor ty y x) (bxor ty x y))) (band ty x y))
  ((bxor (bor ?y ?x) (bxor ?x ?y))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (bxor ty (bxor ty x y) (bor ty y x))) (band ty x y))
  ((bxor (bxor ?x ?y) (bor ?y ?x))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (bxor ty (bor ty x y) (bxor ty y x))) (band ty x y))
  ((bxor (bor ?x ?y) (bxor ?y ?x))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (bxor ty (bxor ty y x) (bor ty x y))) (band ty x y))
  ((bxor (bxor ?y ?x) (bor ?x ?y))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (bxor ty (bor ty x y) (bxor ty x y))) (band ty x y))
  ((bxor (bor ?x ?y) (bxor ?x ?y))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (bxor ty (bxor ty x y) (bor ty x y))) (band ty x y))
  ((bxor (bxor ?x ?y) (bor ?x ?y))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (band ty (bxor ty y x) z) x)) (bor ty (band ty y z) x))
  ((bor (band (bxor ?y ?x) ?z) ?x)
   (bor (band ?y ?z) ?x))

  ;; ISLE: (rule (simplify (bor ty x (band ty (bxor ty y x) z))) (bor ty (band ty y z) x))
  ((bor ?x (band (bxor ?y ?x) ?z))
   (bor (band ?y ?z) ?x))

  ;; ISLE: (rule (simplify (bor ty (band ty z (bxor ty y x)) x)) (bor ty (band ty y z) x))
  ((bor (band ?z (bxor ?y ?x)) ?x)
   (bor (band ?y ?z) ?x))

  ;; ISLE: (rule (simplify (bor ty x (band ty z (bxor ty y x)))) (bor ty (band ty y z) x))
  ((bor ?x (band ?z (bxor ?y ?x)))
   (bor (band ?y ?z) ?x))

  ;; ISLE: (rule (simplify (bor ty (band ty (bxor ty x y) z) x)) (bor ty (band ty y z) x))
  ((bor (band (bxor ?x ?y) ?z) ?x)
   (bor (band ?y ?z) ?x))

  ;; ISLE: (rule (simplify (bor ty x (band ty (bxor ty x y) z))) (bor ty (band ty y z) x))
  ((bor ?x (band (bxor ?x ?y) ?z))
   (bor (band ?y ?z) ?x))

  ;; ISLE: (rule (simplify (bor ty (band ty z (bxor ty x y)) x)) (bor ty (band ty y z) x))
  ((bor (band ?z (bxor ?x ?y)) ?x)
   (bor (band ?y ?z) ?x))

  ;; ISLE: (rule (simplify (bor ty x (band ty z (bxor ty x y)))) (bor ty (band ty y z) x))
  ((bor ?x (band ?z (bxor ?x ?y)))
   (bor (band ?y ?z) ?x))

  ;; ISLE: (rule (simplify (bor ty (bor ty x y) (bxor ty x z))) (bor ty (bor ty x y) z))
  ((bor (bor ?x ?y) (bxor ?x ?z))
   (bor (bor ?x ?y) ?z))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x z) (bor ty x y))) (bor ty (bor ty x y) z))
  ((bor (bxor ?x ?z) (bor ?x ?y))
   (bor (bor ?x ?y) ?z))

  ;; ISLE: (rule (simplify (bor ty (bor ty x y) (bxor ty z x))) (bor ty (bor ty x y) z))
  ((bor (bor ?x ?y) (bxor ?z ?x))
   (bor (bor ?x ?y) ?z))

  ;; ISLE: (rule (simplify (bor ty (bxor ty z x) (bor ty x y))) (bor ty (bor ty x y) z))
  ((bor (bxor ?z ?x) (bor ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?z))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor (bor ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (bor ty (bor ty y x) (bxor ty x z))) (bor ty (bor ty x y) z))
  ((bor (bor ?y ?x) (bxor ?x ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor (bor ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x z) (bor ty y x))) (bor ty (bor ty x y) z))
  ((bor (bxor ?x ?z) (bor ?y ?x))
   (bor (bor ?x ?y) ?z))

  ;; ISLE: (rule (simplify (bor ty (bor ty y x) (bxor ty z x))) (bor ty (bor ty x y) z))
  ((bor (bor ?y ?x) (bxor ?z ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor (bor ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (bor ty (bxor ty z x) (bor ty y x))) (bor ty (bor ty x y) z))
  ((bor (bxor ?z ?x) (bor ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?z))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor (bor ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (ne ty (bxor cty x z) (bxor cty y z))) (ne ty x y))
  ((icmp ne (bxor ?x ?z) (bxor ?y ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (ne ty (bxor cty y z) (bxor cty x z))) (ne ty x y))
  ((icmp ne (bxor ?y ?z) (bxor ?x ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (ne ty (bxor cty x z) (bxor cty z y))) (ne ty x y))
  ((icmp ne (bxor ?x ?z) (bxor ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (ne ty (bxor cty z y) (bxor cty x z))) (ne ty x y))
  ((icmp ne (bxor ?z ?y) (bxor ?x ?z))
   (icmp ne ?x ?y))

  ;; ISLE: (rule (simplify (ne ty (bxor cty z x) (bxor cty y z))) (ne ty x y))
  ((icmp ne (bxor ?z ?x) (bxor ?y ?z))
   (icmp ne ?x ?y))

  ;; ISLE: (rule (simplify (ne ty (bxor cty y z) (bxor cty z x))) (ne ty x y))
  ((icmp ne (bxor ?y ?z) (bxor ?z ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (ne ty (bxor cty z x) (bxor cty z y))) (ne ty x y))
  ((icmp ne (bxor ?z ?x) (bxor ?z ?y))
   (icmp ne ?x ?y))

  ;; ISLE: (rule (simplify (ne ty (bxor cty z y) (bxor cty z x))) (ne ty x y))
  ((icmp ne (bxor ?z ?y) (bxor ?z ?x))
   (icmp ne ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (band ty x y) (band ty x (bnot ty y)))) x)
  ((bor (band ?x ?y) (band ?x (bnot ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)) (?ty1 (clif-type ?y))) (when (eql ?ty1 ?ty0) (yield-rewrite ?x))))

  ;; ISLE: (rule (simplify (bor ty (band ty x (bnot ty y)) (band ty x y))) x)
  ((bor (band ?x (bnot ?y)) (band ?x ?y))
   ?x)

  ;; ISLE: (rule (simplify (bor ty (band ty x y) (band ty (bnot ty y) x))) x)
  ((bor (band ?x ?y) (band (bnot ?y) ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0)) (yield-rewrite ?x))))

  ;; ISLE: (rule (simplify (bor ty (band ty (bnot ty y) x) (band ty x y))) x)
  ((bor (band (bnot ?y) ?x) (band ?x ?y))
   ?x)

  ;; ISLE: (rule (simplify (bor ty (band ty y x) (band ty x (bnot ty y)))) x)
  ((bor (band ?y ?x) (band ?x (bnot ?y)))
   ?x)

  ;; ISLE: (rule (simplify (bor ty (band ty x (bnot ty y)) (band ty y x))) x)
  ((bor (band ?x (bnot ?y)) (band ?y ?x))
   ?x)

  ;; ISLE: (rule (simplify (bor ty (band ty y x) (band ty (bnot ty y) x))) x)
  ((bor (band ?y ?x) (band (bnot ?y) ?x))
   ?x)

  ;; ISLE: (rule (simplify (bor ty (band ty (bnot ty y) x) (band ty y x))) x)
  ((bor (band (bnot ?y) ?x) (band ?y ?x))
   ?x)

  ;; ISLE: (rule (simplify (band ty (bor ty x y) (bor ty x (bnot ty y)))) x)
  ((band (bor ?x ?y) (bor ?x (bnot ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)) (?ty1 (clif-type ?y))) (when (eql ?ty1 ?ty0) (yield-rewrite ?x))))

  ;; ISLE: (rule (simplify (band ty (bor ty x (bnot ty y)) (bor ty x y))) x)
  ((band (bor ?x (bnot ?y)) (bor ?x ?y))
   ?x)

  ;; ISLE: (rule (simplify (band ty (bor ty x y) (bor ty (bnot ty y) x))) x)
  ((band (bor ?x ?y) (bor (bnot ?y) ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0)) (yield-rewrite ?x))))

  ;; ISLE: (rule (simplify (band ty (bor ty (bnot ty y) x) (bor ty x y))) x)
  ((band (bor (bnot ?y) ?x) (bor ?x ?y))
   ?x)

  ;; ISLE: (rule (simplify (band ty (bor ty y x) (bor ty x (bnot ty y)))) x)
  ((band (bor ?y ?x) (bor ?x (bnot ?y)))
   ?x)

  ;; ISLE: (rule (simplify (band ty (bor ty x (bnot ty y)) (bor ty y x))) x)
  ((band (bor ?x (bnot ?y)) (bor ?y ?x))
   ?x)

  ;; ISLE: (rule (simplify (band ty (bor ty y x) (bor ty (bnot ty y) x))) x)
  ((band (bor ?y ?x) (bor (bnot ?y) ?x))
   ?x)

  ;; ISLE: (rule (simplify (band ty (bor ty (bnot ty y) x) (bor ty y x))) x)
  ((band (bor (bnot ?y) ?x) (bor ?y ?x))
   ?x)

  ;; ISLE: (rule (simplify (bor ty (bxor ty y x) (bnot ty x))) (bnot ty (band ty y x)))
  ((bor (bxor ?y ?x) (bnot ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bnot (band ?y ?x))))))

  ;; ISLE: (rule (simplify (bor ty (bnot ty x) (bxor ty y x))) (bnot ty (band ty y x)))
  ((bor (bnot ?x) (bxor ?y ?x))
   (bnot (band ?y ?x)))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x y) (bnot ty x))) (bnot ty (band ty y x)))
  ((bor (bxor ?x ?y) (bnot ?x))
   (bnot (band ?y ?x)))

  ;; ISLE: (rule (simplify (bor ty (bnot ty x) (bxor ty x y))) (bnot ty (band ty y x)))
  ((bor (bnot ?x) (bxor ?x ?y))
   (bnot (band ?y ?x)))

  ;; ISLE: (rule (simplify (bxor ty (bxor ty x y) x)) y)
  ((bxor (bxor ?x ?y) ?x)
   ?y)

  ;; ISLE: (rule (simplify (bxor ty x (bxor ty x y))) y)
  ((bxor ?x (bxor ?x ?y))
   ?y)

  ;; ISLE: (rule (simplify (bxor ty (bxor ty y x) x)) y)
  ((bxor (bxor ?y ?x) ?x)
   ?y)

  ;; ISLE: (rule (simplify (bxor ty x (bxor ty y x))) y)
  ((bxor ?x (bxor ?y ?x))
   ?y)

  ;; ISLE: (rule (simplify (bor ty (band ty x (bor ty y z)) y)) (bor ty (band ty x z) y))
  ((bor (band ?x (bor ?y ?z)) ?y)
   (bor (band ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty y (band ty x (bor ty y z)))) (bor ty (band ty x z) y))
  ((bor ?y (band ?x (bor ?y ?z)))
   (bor (band ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (band ty (bor ty y z) x) y)) (bor ty (band ty x z) y))
  ((bor (band (bor ?y ?z) ?x) ?y)
   (bor (band ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty y (band ty (bor ty y z) x))) (bor ty (band ty x z) y))
  ((bor ?y (band (bor ?y ?z) ?x))
   (bor (band ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (band ty x (bor ty z y)) y)) (bor ty (band ty x z) y))
  ((bor (band ?x (bor ?z ?y)) ?y)
   (bor (band ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty y (band ty x (bor ty z y)))) (bor ty (band ty x z) y))
  ((bor ?y (band ?x (bor ?z ?y)))
   (bor (band ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (band ty (bor ty z y) x) y)) (bor ty (band ty x z) y))
  ((bor (band (bor ?z ?y) ?x) ?y)
   (bor (band ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty y (band ty (bor ty z y) x))) (bor ty (band ty x z) y))
  ((bor ?y (band (bor ?z ?y) ?x))
   (bor (band ?x ?z) ?y))

  ;; ISLE: (rule (simplify (band ty (bor ty x (band ty y z)) y)) (band ty (bor ty x z) y))
  ((band (bor ?x (band ?y ?z)) ?y)
   (band (bor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (band ty y (bor ty x (band ty y z)))) (band ty (bor ty x z) y))
  ((band ?y (bor ?x (band ?y ?z)))
   (band (bor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (band ty (bor ty (band ty y z) x) y)) (band ty (bor ty x z) y))
  ((band (bor (band ?y ?z) ?x) ?y)
   (band (bor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (band ty y (bor ty (band ty y z) x))) (band ty (bor ty x z) y))
  ((band ?y (bor (band ?y ?z) ?x))
   (band (bor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (band ty (bor ty x (band ty z y)) y)) (band ty (bor ty x z) y))
  ((band (bor ?x (band ?z ?y)) ?y)
   (band (bor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (band ty y (bor ty x (band ty z y)))) (band ty (bor ty x z) y))
  ((band ?y (bor ?x (band ?z ?y)))
   (band (bor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (band ty (bor ty (band ty z y) x) y)) (band ty (bor ty x z) y))
  ((band (bor (band ?z ?y) ?x) ?y)
   (band (bor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (band ty y (bor ty (band ty z y) x))) (band ty (bor ty x z) y))
  ((band ?y (bor (band ?z ?y) ?x))
   (band (bor ?x ?z) ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x (band ty y z)) y)) (bor ty x y))
  ((bor (bxor ?x (band ?y ?z)) ?y)
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty y (bxor ty x (band ty y z)))) (bor ty x y))
  ((bor ?y (bxor ?x (band ?y ?z)))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty (band ty y z) x) y)) (bor ty x y))
  ((bor (bxor (band ?y ?z) ?x) ?y)
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty y (bxor ty (band ty y z) x))) (bor ty x y))
  ((bor ?y (bxor (band ?y ?z) ?x))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x (band ty z y)) y)) (bor ty x y))
  ((bor (bxor ?x (band ?z ?y)) ?y)
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty y (bxor ty x (band ty z y)))) (bor ty x y))
  ((bor ?y (bxor ?x (band ?z ?y)))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty (band ty z y) x) y)) (bor ty x y))
  ((bor (bxor (band ?z ?y) ?x) ?y)
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty y (bxor ty (band ty z y) x))) (bor ty x y))
  ((bor ?y (bxor (band ?z ?y) ?x))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (band ty y (bor ty (bnot ty y) x))) (band ty y x))
  ((band ?y (bor (bnot ?y) ?x))
   (band ?y ?x))

  ;; ISLE: (rule (simplify (band ty (bor ty (bnot ty y) x) y)) (band ty y x))
  ((band (bor (bnot ?y) ?x) ?y)
   (band ?y ?x))

  ;; ISLE: (rule (simplify (band ty y (bor ty x (bnot ty y)))) (band ty y x))
  ((band ?y (bor ?x (bnot ?y)))
   (band ?y ?x))

  ;; ISLE: (rule (simplify (band ty (bor ty x (bnot ty y)) y)) (band ty y x))
  ((band (bor ?x (bnot ?y)) ?y)
   (band ?y ?x))

  ;; ISLE: (rule (simplify (bor ty y (band ty (bnot ty y) x))) (bor ty y x))
  ((bor ?y (band (bnot ?y) ?x))
   (bor ?y ?x))

  ;; ISLE: (rule (simplify (bor ty (band ty (bnot ty y) x) y)) (bor ty y x))
  ((bor (band (bnot ?y) ?x) ?y)
   (bor ?y ?x))

  ;; ISLE: (rule (simplify (bor ty y (band ty x (bnot ty y)))) (bor ty y x))
  ((bor ?y (band ?x (bnot ?y)))
   (bor ?y ?x))

  ;; ISLE: (rule (simplify (bor ty (band ty x (bnot ty y)) y)) (bor ty y x))
  ((bor (band ?x (bnot ?y)) ?y)
   (bor ?y ?x))

  ;; ISLE: (rule (simplify (isub ty (band ty x (bnot ty y)) (band ty x y))) (isub ty (bxor ty x y) y))
  ((isub (band ?x (bnot ?y)) (band ?x ?y))
   (isub (bxor ?x ?y) ?y))

  ;; ISLE: (rule (simplify (isub ty (band ty x (bnot ty y)) (band ty y x))) (isub ty (bxor ty x y) y))
  ((isub (band ?x (bnot ?y)) (band ?y ?x))
   (isub (bxor ?x ?y) ?y))

  ;; ISLE: (rule (simplify (isub ty (band ty (bnot ty y) x) (band ty x y))) (isub ty (bxor ty x y) y))
  ((isub (band (bnot ?y) ?x) (band ?x ?y))
   (isub (bxor ?x ?y) ?y))

  ;; ISLE: (rule (simplify (isub ty (band ty (bnot ty y) x) (band ty y x))) (isub ty (bxor ty x y) y))
  ((isub (band (bnot ?y) ?x) (band ?y ?x))
   (isub (bxor ?x ?y) ?y))

  ;; ISLE: (rule (simplify (isub ty (band ty x y) (band ty x (bnot ty y)))) (isub ty y (bxor ty x y)))
  ((isub (band ?x ?y) (band ?x (bnot ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (isub ?y (bxor ?x ?y))))))

  ;; ISLE: (rule (simplify (isub ty (band ty x y) (band ty (bnot ty y) x))) (isub ty y (bxor ty x y)))
  ((isub (band ?x ?y) (band (bnot ?y) ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0)) (yield-rewrite (isub ?y (bxor ?x ?y))))))

  ;; ISLE: (rule (simplify (isub ty (band ty y x) (band ty x (bnot ty y)))) (isub ty y (bxor ty x y)))
  ((isub (band ?y ?x) (band ?x (bnot ?y)))
   (isub ?y (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (isub ty (band ty y x) (band ty (bnot ty y) x))) (isub ty y (bxor ty x y)))
  ((isub (band ?y ?x) (band (bnot ?y) ?x))
   (isub ?y (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (band ty x (bnot ty y)) (band ty (bnot ty x) y))) (bxor ty x y))
  ((bor (band ?x (bnot ?y)) (band (bnot ?x) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0)) (yield-rewrite (bxor ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (band ty (bnot ty x) y) (band ty x (bnot ty y)))) (bxor ty x y))
  ((bor (band (bnot ?x) ?y) (band ?x (bnot ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bxor ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (band ty x (bnot ty y)) (band ty y (bnot ty x)))) (bxor ty x y))
  ((bor (band ?x (bnot ?y)) (band ?y (bnot ?x)))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bxor ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (band ty y (bnot ty x)) (band ty x (bnot ty y)))) (bxor ty x y))
  ((bor (band ?y (bnot ?x)) (band ?x (bnot ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bxor ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (band ty (bnot ty y) x) (band ty (bnot ty x) y))) (bxor ty x y))
  ((bor (band (bnot ?y) ?x) (band (bnot ?x) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0)) (yield-rewrite (bxor ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (band ty (bnot ty x) y) (band ty (bnot ty y) x))) (bxor ty x y))
  ((bor (band (bnot ?x) ?y) (band (bnot ?y) ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0)) (yield-rewrite (bxor ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (band ty (bnot ty y) x) (band ty y (bnot ty x)))) (bxor ty x y))
  ((bor (band (bnot ?y) ?x) (band ?y (bnot ?x)))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bxor ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (band ty y (bnot ty x)) (band ty (bnot ty y) x))) (bxor ty x y))
  ((bor (band ?y (bnot ?x)) (band (bnot ?y) ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0)) (yield-rewrite (bxor ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (band ty x (bnot ty y)) (bxor ty x y))) (bxor ty x y))
  ((bor (band ?x (bnot ?y)) (bxor ?x ?y))
   (bxor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x y) (band ty x (bnot ty y)))) (bxor ty x y))
  ((bor (bxor ?x ?y) (band ?x (bnot ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bxor ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (band ty x (bnot ty y)) (bxor ty y x))) (bxor ty x y))
  ((bor (band ?x (bnot ?y)) (bxor ?y ?x))
   (bxor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty y x) (band ty x (bnot ty y)))) (bxor ty x y))
  ((bor (bxor ?y ?x) (band ?x (bnot ?y)))
   (bxor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (band ty (bnot ty y) x) (bxor ty x y))) (bxor ty x y))
  ((bor (band (bnot ?y) ?x) (bxor ?x ?y))
   (bxor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x y) (band ty (bnot ty y) x))) (bxor ty x y))
  ((bor (bxor ?x ?y) (band (bnot ?y) ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0)) (yield-rewrite (bxor ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (band ty (bnot ty y) x) (bxor ty y x))) (bxor ty x y))
  ((bor (band (bnot ?y) ?x) (bxor ?y ?x))
   (bxor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty y x) (band ty (bnot ty y) x))) (bxor ty x y))
  ((bor (bxor ?y ?x) (band (bnot ?y) ?x))
   (bxor ?x ?y))

  ;; ISLE: (rule (simplify (bxor ty (bnot ty x) (bnot ty y))) (bxor ty x y))
  ((bxor (bnot ?x) (bnot ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bxor ?x ?y)))))

  ;; ISLE: (rule (simplify (band ty (bnot ty x) (bxor ty x y))) (band ty (bnot ty x) y))
  ((band (bnot ?x) (bxor ?x ?y))
   (band (bnot ?x) ?y))

  ;; ISLE: (rule (simplify (band ty (bnot ty x) (bxor ty y x))) (band ty (bnot ty x) y))
  ((band (bnot ?x) (bxor ?y ?x))
   (band (bnot ?x) ?y))

  ;; ISLE: (rule (simplify (band ty (bxor ty x y) (bnot ty x))) (band ty (bnot ty x) y))
  ((band (bxor ?x ?y) (bnot ?x))
   (band (bnot ?x) ?y))

  ;; ISLE: (rule (simplify (band ty (bxor ty y x) (bnot ty x))) (band ty (bnot ty x) y))
  ((band (bxor ?y ?x) (bnot ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band (bnot ?x) ?y)))))

  ;; ISLE: (rule (simplify (band ty x (bxor ty x y))) (band ty x (bnot ty y)))
  ((band ?x (bxor ?x ?y))
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (band ty x (bxor ty y x))) (band ty x (bnot ty y)))
  ((band ?x (bxor ?y ?x))
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (band ty (bxor ty x y) x)) (band ty x (bnot ty y)))
  ((band (bxor ?x ?y) ?x)
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (band ty (bxor ty y x) x)) (band ty x (bnot ty y)))
  ((band (bxor ?y ?x) ?x)
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bnot ty (bxor ty (bnot ty x) y))) (bxor ty x y))
  ((bnot (bxor (bnot ?x) ?y))
   (bxor ?x ?y))

  ;; ISLE: (rule (simplify (bnot ty (bxor ty y (bnot ty x)))) (bxor ty x y))
  ((bnot (bxor ?y (bnot ?x)))
   (bxor ?x ?y))

  ;; ISLE: (rule (simplify (bxor ty (band ty x (bnot ty y)) (bnot ty x))) (bnot ty (band ty x y)))
  ((bxor (band ?x (bnot ?y)) (bnot ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bnot (band ?x ?y))))))

  ;; ISLE: (rule (simplify (bxor ty (bnot ty x) (band ty x (bnot ty y)))) (bnot ty (band ty x y)))
  ((bxor (bnot ?x) (band ?x (bnot ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bnot (band ?x ?y))))))

  ;; ISLE: (rule (simplify (bxor ty (band ty (bnot ty y) x) (bnot ty x))) (bnot ty (band ty x y)))
  ((bxor (band (bnot ?y) ?x) (bnot ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bnot (band ?x ?y))))))

  ;; ISLE: (rule (simplify (bxor ty (bnot ty x) (band ty (bnot ty y) x))) (bnot ty (band ty x y)))
  ((bxor (bnot ?x) (band (bnot ?y) ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0)) (yield-rewrite (bnot (band ?x ?y))))))

  ;; ISLE: (rule (simplify (bxor ty (band ty (bnot ty x) y) x)) (bor ty x y))
  ((bxor (band (bnot ?x) ?y) ?x)
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bxor ty x (band ty (bnot ty x) y))) (bor ty x y))
  ((bxor ?x (band (bnot ?x) ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bxor ty (band ty y (bnot ty x)) x)) (bor ty x y))
  ((bxor (band ?y (bnot ?x)) ?x)
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bxor ty x (band ty y (bnot ty x)))) (bor ty x y))
  ((bxor ?x (band ?y (bnot ?x)))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bxor ty x (band ty x y))) (band ty x (bnot ty y)))
  ((bxor ?x (band ?x ?y))
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty x (band ty y x))) (band ty x (bnot ty y)))
  ((bxor ?x (band ?y ?x))
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty (band ty x y) x)) (band ty x (bnot ty y)))
  ((bxor (band ?x ?y) ?x)
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty (band ty y x) x)) (band ty x (bnot ty y)))
  ((bxor (band ?y ?x) ?x)
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty (bor ty x y) y)) (band ty x (bnot ty y)))
  ((bxor (bor ?x ?y) ?y)
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty (bor ty y x) y)) (band ty x (bnot ty y)))
  ((bxor (bor ?y ?x) ?y)
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty y (bor ty x y))) (band ty x (bnot ty y)))
  ((bxor ?y (bor ?x ?y))
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty y (bor ty y x))) (band ty x (bnot ty y)))
  ((bxor ?y (bor ?y ?x))
   (band ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (band ty (bor ty x y) (bnot ty (bxor ty x y)))) (band ty x y))
  ((band (bor ?x ?y) (bnot (bxor ?x ?y)))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bnot ty (bxor ty x y)) (bor ty x y))) (band ty x y))
  ((band (bnot (bxor ?x ?y)) (bor ?x ?y))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bor ty x y) (bnot ty (bxor ty y x)))) (band ty x y))
  ((band (bor ?x ?y) (bnot (bxor ?y ?x)))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bnot ty (bxor ty y x)) (bor ty x y))) (band ty x y))
  ((band (bnot (bxor ?y ?x)) (bor ?x ?y))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bor ty y x) (bnot ty (bxor ty x y)))) (band ty x y))
  ((band (bor ?y ?x) (bnot (bxor ?x ?y)))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bnot ty (bxor ty x y)) (bor ty y x))) (band ty x y))
  ((band (bnot (bxor ?x ?y)) (bor ?y ?x))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bor ty y x) (bnot ty (bxor ty y x)))) (band ty x y))
  ((band (bor ?y ?x) (bnot (bxor ?y ?x)))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bnot ty (bxor ty y x)) (bor ty y x))) (band ty x y))
  ((band (bnot (bxor ?y ?x)) (bor ?y ?x))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (bor ty x (bnot ty (bxor ty x y)))) (bor ty x (bnot ty y)))
  ((bor ?x (bnot (bxor ?x ?y)))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bxor ty x y)) x)) (bor ty x (bnot ty y)))
  ((bor (bnot (bxor ?x ?y)) ?x)
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bor ty x (bnot ty (bxor ty y x)))) (bor ty x (bnot ty y)))
  ((bor ?x (bnot (bxor ?y ?x)))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bxor ty y x)) x)) (bor ty x (bnot ty y)))
  ((bor (bnot (bxor ?y ?x)) ?x)
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bor ty x (bxor ty (bnot ty x) y))) (bor ty x (bnot ty y)))
  ((bor ?x (bxor (bnot ?x) ?y))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bor ty (bxor ty (bnot ty x) y) x)) (bor ty x (bnot ty y)))
  ((bor (bxor (bnot ?x) ?y) ?x)
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bor ty x (bxor ty y (bnot ty x)))) (bor ty x (bnot ty y)))
  ((bor ?x (bxor ?y (bnot ?x)))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bor ty (bxor ty y (bnot ty x)) x)) (bor ty x (bnot ty y)))
  ((bor (bxor ?y (bnot ?x)) ?x)
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (band ty x (bnot ty (bxor ty x y)))) (band ty x y))
  ((band ?x (bnot (bxor ?x ?y)))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bnot ty (bxor ty x y)) x)) (band ty x y))
  ((band (bnot (bxor ?x ?y)) ?x)
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty x (bnot ty (bxor ty y x)))) (band ty x y))
  ((band ?x (bnot (bxor ?y ?x)))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bnot ty (bxor ty y x)) x)) (band ty x y))
  ((band (bnot (bxor ?y ?x)) ?x)
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty x (bxor ty (bnot ty x) y))) (band ty x y))
  ((band ?x (bxor (bnot ?x) ?y))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bxor ty (bnot ty x) y) x)) (band ty x y))
  ((band (bxor (bnot ?x) ?y) ?x)
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty x (bxor ty y (bnot ty x)))) (band ty x y))
  ((band ?x (bxor ?y (bnot ?x)))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bxor ty y (bnot ty x)) x)) (band ty x y))
  ((band (bxor ?y (bnot ?x)) ?x)
   (band ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bor ty x y) (bxor ty x y))) (bor ty x y))
  ((bor (bor ?x ?y) (bxor ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x y) (bor ty x y))) (bor ty x y))
  ((bor (bxor ?x ?y) (bor ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bor ty x y) (bxor ty y x))) (bor ty x y))
  ((bor (bor ?x ?y) (bxor ?y ?x))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty y x) (bor ty x y))) (bor ty x y))
  ((bor (bxor ?y ?x) (bor ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bor ty y x) (bxor ty x y))) (bor ty x y))
  ((bor (bor ?y ?x) (bxor ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x y) (bor ty y x))) (bor ty x y))
  ((bor (bxor ?x ?y) (bor ?y ?x))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bor ty y x) (bxor ty y x))) (bor ty x y))
  ((bor (bor ?y ?x) (bxor ?y ?x))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty y x) (bor ty y x))) (bor ty x y))
  ((bor (bxor ?y ?x) (bor ?y ?x))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bxor ty x y) (bxor ty (bxor ty y z) x))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor ?x ?y) (bxor (bxor ?y ?z) ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0)) (yield-rewrite (band (bxor ?x ?y) (bnot ?z))))))

  ;; ISLE: (rule (simplify (band ty (bxor ty (bxor ty y z) x) (bxor ty x y))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor (bxor ?y ?z) ?x) (bxor ?x ?y))
   (band (bxor ?x ?y) (bnot ?z)))

  ;; ISLE: (rule (simplify (band ty (bxor ty x y) (bxor ty x (bxor ty y z)))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor ?x ?y) (bxor ?x (bxor ?y ?z)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band (bxor ?x ?y) (bnot ?z))))))

  ;; ISLE: (rule (simplify (band ty (bxor ty x (bxor ty y z)) (bxor ty x y))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor ?x (bxor ?y ?z)) (bxor ?x ?y))
   (band (bxor ?x ?y) (bnot ?z)))

  ;; ISLE: (rule (simplify (band ty (bxor ty x y) (bxor ty (bxor ty z y) x))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor ?x ?y) (bxor (bxor ?z ?y) ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0)) (yield-rewrite (band (bxor ?x ?y) (bnot ?z))))))

  ;; ISLE: (rule (simplify (band ty (bxor ty (bxor ty z y) x) (bxor ty x y))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor (bxor ?z ?y) ?x) (bxor ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?z))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band (bxor ?x ?y) (bnot ?z))))))

  ;; ISLE: (rule (simplify (band ty (bxor ty x y) (bxor ty x (bxor ty z y)))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor ?x ?y) (bxor ?x (bxor ?z ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band (bxor ?x ?y) (bnot ?z))))))

  ;; ISLE: (rule (simplify (band ty (bxor ty x (bxor ty z y)) (bxor ty x y))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor ?x (bxor ?z ?y)) (bxor ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?z))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band (bxor ?x ?y) (bnot ?z))))))

  ;; ISLE: (rule (simplify (band ty (bxor ty y x) (bxor ty (bxor ty y z) x))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor ?y ?x) (bxor (bxor ?y ?z) ?x))
   (band (bxor ?x ?y) (bnot ?z)))

  ;; ISLE: (rule (simplify (band ty (bxor ty (bxor ty y z) x) (bxor ty y x))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor (bxor ?y ?z) ?x) (bxor ?y ?x))
   (band (bxor ?x ?y) (bnot ?z)))

  ;; ISLE: (rule (simplify (band ty (bxor ty y x) (bxor ty x (bxor ty y z)))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor ?y ?x) (bxor ?x (bxor ?y ?z)))
   (band (bxor ?x ?y) (bnot ?z)))

  ;; ISLE: (rule (simplify (band ty (bxor ty x (bxor ty y z)) (bxor ty y x))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor ?x (bxor ?y ?z)) (bxor ?y ?x))
   (band (bxor ?x ?y) (bnot ?z)))

  ;; ISLE: (rule (simplify (band ty (bxor ty y x) (bxor ty (bxor ty z y) x))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor ?y ?x) (bxor (bxor ?z ?y) ?x))
   (band (bxor ?x ?y) (bnot ?z)))

  ;; ISLE: (rule (simplify (band ty (bxor ty (bxor ty z y) x) (bxor ty y x))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor (bxor ?z ?y) ?x) (bxor ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?z))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band (bxor ?x ?y) (bnot ?z))))))

  ;; ISLE: (rule (simplify (band ty (bxor ty y x) (bxor ty x (bxor ty z y)))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor ?y ?x) (bxor ?x (bxor ?z ?y)))
   (band (bxor ?x ?y) (bnot ?z)))

  ;; ISLE: (rule (simplify (band ty (bxor ty x (bxor ty z y)) (bxor ty y x))) (band ty (bxor ty x y) (bnot
  ;; ISLE:     ty z)))
  ((band (bxor ?x (bxor ?z ?y)) (bxor ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?z))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band (bxor ?x ?y) (bnot ?z))))))

  ;; ISLE: (rule (simplify (bxor ty (band ty (bnot ty x) y) z)) (bxor ty (band ty x y) (bxor ty z y)))
  ((bxor (band (bnot ?x) ?y) ?z)
   (bxor (band ?x ?y) (bxor ?z ?y)))

  ;; ISLE: (rule (simplify (bxor ty z (band ty (bnot ty x) y))) (bxor ty (band ty x y) (bxor ty z y)))
  ((bxor ?z (band (bnot ?x) ?y))
   (bxor (band ?x ?y) (bxor ?z ?y)))

  ;; ISLE: (rule (simplify (bxor ty (band ty y (bnot ty x)) z)) (bxor ty (band ty x y) (bxor ty z y)))
  ((bxor (band ?y (bnot ?x)) ?z)
   (bxor (band ?x ?y) (bxor ?z ?y)))

  ;; ISLE: (rule (simplify (bxor ty z (band ty y (bnot ty x)))) (bxor ty (band ty x y) (bxor ty z y)))
  ((bxor ?z (band ?y (bnot ?x)))
   (bxor (band ?x ?y) (bxor ?z ?y)))

  ;; ISLE: (rule (simplify (isub ty (bnot ty x) (bnot ty y))) (isub ty y x))
  ((isub (bnot ?x) (bnot ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (isub ?y ?x)))))

  ;; ISLE: (rule (simplify (bor ty (band ty (bnot ty x) y) (bnot ty (bor ty x y)))) (bnot ty x))
  ((bor (band (bnot ?x) ?y) (bnot (bor ?x ?y)))
   (bnot ?x))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bor ty x y)) (band ty (bnot ty x) y))) (bnot ty x))
  ((bor (bnot (bor ?x ?y)) (band (bnot ?x) ?y))
   (bnot ?x))

  ;; ISLE: (rule (simplify (bor ty (band ty (bnot ty x) y) (bnot ty (bor ty y x)))) (bnot ty x))
  ((bor (band (bnot ?x) ?y) (bnot (bor ?y ?x)))
   (bnot ?x))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bor ty y x)) (band ty (bnot ty x) y))) (bnot ty x))
  ((bor (bnot (bor ?y ?x)) (band (bnot ?x) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0)) (yield-rewrite (bnot ?x)))))

  ;; ISLE: (rule (simplify (bor ty (band ty y (bnot ty x)) (bnot ty (bor ty x y)))) (bnot ty x))
  ((bor (band ?y (bnot ?x)) (bnot (bor ?x ?y)))
   (bnot ?x))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bor ty x y)) (band ty y (bnot ty x)))) (bnot ty x))
  ((bor (bnot (bor ?x ?y)) (band ?y (bnot ?x)))
   (bnot ?x))

  ;; ISLE: (rule (simplify (bor ty (band ty y (bnot ty x)) (bnot ty (bor ty y x)))) (bnot ty x))
  ((bor (band ?y (bnot ?x)) (bnot (bor ?y ?x)))
   (bnot ?x))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bor ty y x)) (band ty y (bnot ty x)))) (bnot ty x))
  ((bor (bnot (bor ?y ?x)) (band ?y (bnot ?x)))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bnot ?x)))))

  ;; ISLE: (rule (simplify (band ty (bor ty (bnot ty x) y) (bnot ty (band ty x y)))) (bnot ty x))
  ((band (bor (bnot ?x) ?y) (bnot (band ?x ?y)))
   (bnot ?x))

  ;; ISLE: (rule (simplify (band ty (bnot ty (band ty x y)) (bor ty (bnot ty x) y))) (bnot ty x))
  ((band (bnot (band ?x ?y)) (bor (bnot ?x) ?y))
   (bnot ?x))

  ;; ISLE: (rule (simplify (band ty (bor ty (bnot ty x) y) (bnot ty (band ty y x)))) (bnot ty x))
  ((band (bor (bnot ?x) ?y) (bnot (band ?y ?x)))
   (bnot ?x))

  ;; ISLE: (rule (simplify (band ty (bnot ty (band ty y x)) (bor ty (bnot ty x) y))) (bnot ty x))
  ((band (bnot (band ?y ?x)) (bor (bnot ?x) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0)) (yield-rewrite (bnot ?x)))))

  ;; ISLE: (rule (simplify (band ty (bor ty y (bnot ty x)) (bnot ty (band ty x y)))) (bnot ty x))
  ((band (bor ?y (bnot ?x)) (bnot (band ?x ?y)))
   (bnot ?x))

  ;; ISLE: (rule (simplify (band ty (bnot ty (band ty x y)) (bor ty y (bnot ty x)))) (bnot ty x))
  ((band (bnot (band ?x ?y)) (bor ?y (bnot ?x)))
   (bnot ?x))

  ;; ISLE: (rule (simplify (band ty (bor ty y (bnot ty x)) (bnot ty (band ty y x)))) (bnot ty x))
  ((band (bor ?y (bnot ?x)) (bnot (band ?y ?x)))
   (bnot ?x))

  ;; ISLE: (rule (simplify (band ty (bnot ty (band ty y x)) (bor ty y (bnot ty x)))) (bnot ty x))
  ((band (bnot (band ?y ?x)) (bor ?y (bnot ?x)))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bnot ?x)))))

  ;; ISLE: (rule (simplify (bor ty (band ty x y) (bnot ty (bor ty x y)))) (bnot ty (bxor ty x y)))
  ((bor (band ?x ?y) (bnot (bor ?x ?y)))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bor ty x y)) (band ty x y))) (bnot ty (bxor ty x y)))
  ((bor (bnot (bor ?x ?y)) (band ?x ?y))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (band ty x y) (bnot ty (bor ty y x)))) (bnot ty (bxor ty x y)))
  ((bor (band ?x ?y) (bnot (bor ?y ?x)))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bor ty y x)) (band ty x y))) (bnot ty (bxor ty x y)))
  ((bor (bnot (bor ?y ?x)) (band ?x ?y))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (band ty y x) (bnot ty (bor ty x y)))) (bnot ty (bxor ty x y)))
  ((bor (band ?y ?x) (bnot (bor ?x ?y)))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bor ty x y)) (band ty y x))) (bnot ty (bxor ty x y)))
  ((bor (bnot (bor ?x ?y)) (band ?y ?x))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (band ty y x) (bnot ty (bor ty y x)))) (bnot ty (bxor ty x y)))
  ((bor (band ?y ?x) (bnot (bor ?y ?x)))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bor ty (bnot ty (bor ty y x)) (band ty y x))) (bnot ty (bxor ty x y)))
  ((bor (bnot (bor ?y ?x)) (band ?y ?x))
   (bnot (bxor ?x ?y)))

  ;; ISLE: (rule (simplify (bxor ty (bor ty (bnot ty x) y) (bxor ty x y))) (bor ty x (bnot ty y)))
  ((bxor (bor (bnot ?x) ?y) (bxor ?x ?y))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty (bxor ty x y) (bor ty (bnot ty x) y))) (bor ty x (bnot ty y)))
  ((bxor (bxor ?x ?y) (bor (bnot ?x) ?y))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty (bor ty (bnot ty x) y) (bxor ty y x))) (bor ty x (bnot ty y)))
  ((bxor (bor (bnot ?x) ?y) (bxor ?y ?x))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty (bxor ty y x) (bor ty (bnot ty x) y))) (bor ty x (bnot ty y)))
  ((bxor (bxor ?y ?x) (bor (bnot ?x) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0)) (yield-rewrite (bor ?x (bnot ?y))))))

  ;; ISLE: (rule (simplify (bxor ty (bor ty y (bnot ty x)) (bxor ty x y))) (bor ty x (bnot ty y)))
  ((bxor (bor ?y (bnot ?x)) (bxor ?x ?y))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty (bxor ty x y) (bor ty y (bnot ty x)))) (bor ty x (bnot ty y)))
  ((bxor (bxor ?x ?y) (bor ?y (bnot ?x)))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty (bor ty y (bnot ty x)) (bxor ty y x))) (bor ty x (bnot ty y)))
  ((bxor (bor ?y (bnot ?x)) (bxor ?y ?x))
   (bor ?x (bnot ?y)))

  ;; ISLE: (rule (simplify (bxor ty (bxor ty y x) (bor ty y (bnot ty x)))) (bor ty x (bnot ty y)))
  ((bxor (bxor ?y ?x) (bor ?y (bnot ?x)))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor ?x (bnot ?y))))))

  ;; ISLE: (rule (simplify (eq rty (band cty (bnot cty y) x) (bnot cty y))) (eq rty (bor cty y x) (iconst_s
  ;; ISLE:     cty -1)))
  ((icmp eq (band (bnot ?y) ?x) (bnot ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty0)))
         (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                  (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v4 (imm64 ?c_masked)))
                 (yield-rewrite (icmp eq (bor ?y ?x) (splat (?x2) (iconst (?x3) (?v4)))))))))
         (return-from c0))
       (when (eq ?ty0 'i128)
         (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax 'i64)))
                (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v5 (imm64 ?c_masked)))
               (yield-rewrite (icmp eq (bor ?y ?x) (sextend i128 (iconst i64 (?v5))))))))
         (return-from c0))
       (when-let* ((?x6 (match-ty-int ?ty0))
                   (?x7 (match-fits-in-64 ?x6)))
         (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x7)))
                (?c_reextended (i64-sextend-u64 ?x7 ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v8 (imm64 ?c_masked)))
               (yield-rewrite (icmp eq (bor ?y ?x) (iconst (?x7) (?v8)))))))))))

  ;; ISLE: (rule (simplify (eq rty (band cty x (bnot cty y)) (bnot cty y))) (eq rty (bor cty y x) (iconst_s
  ;; ISLE:     cty -1)))
  ((icmp eq (band ?x (bnot ?y)) (bnot ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty0)))
         (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                  (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v4 (imm64 ?c_masked)))
                 (yield-rewrite (icmp eq (bor ?y ?x) (splat (?x2) (iconst (?x3) (?v4)))))))))
         (return-from c0))
       (when (eq ?ty0 'i128)
         (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax 'i64)))
                (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v5 (imm64 ?c_masked)))
               (yield-rewrite (icmp eq (bor ?y ?x) (sextend i128 (iconst i64 (?v5))))))))
         (return-from c0))
       (when-let* ((?x6 (match-ty-int ?ty0))
                   (?x7 (match-fits-in-64 ?x6)))
         (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x7)))
                (?c_reextended (i64-sextend-u64 ?x7 ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v8 (imm64 ?c_masked)))
               (yield-rewrite (icmp eq (bor ?y ?x) (iconst (?x7) (?v8)))))))))))

  ;; ISLE: (rule (simplify (eq rty (bnot cty y) (band cty (bnot cty y) x))) (eq rty (bor cty y x) (iconst_s
  ;; ISLE:     cty -1)))
  ((icmp eq (bnot ?y) (band (bnot ?y) ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty0)))
         (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                  (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v4 (imm64 ?c_masked)))
                 (yield-rewrite (icmp eq (bor ?y ?x) (splat (?x2) (iconst (?x3) (?v4)))))))))
         (return-from c0))
       (when (eq ?ty0 'i128)
         (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax 'i64)))
                (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v5 (imm64 ?c_masked)))
               (yield-rewrite (icmp eq (bor ?y ?x) (sextend i128 (iconst i64 (?v5))))))))
         (return-from c0))
       (when-let* ((?x6 (match-ty-int ?ty0))
                   (?x7 (match-fits-in-64 ?x6)))
         (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x7)))
                (?c_reextended (i64-sextend-u64 ?x7 ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v8 (imm64 ?c_masked)))
               (yield-rewrite (icmp eq (bor ?y ?x) (iconst (?x7) (?v8)))))))))))

  ;; ISLE: (rule (simplify (eq rty (bnot cty y) (band cty x (bnot cty y)))) (eq rty (bor cty y x) (iconst_s
  ;; ISLE:     cty -1)))
  ((icmp eq (bnot ?y) (band ?x (bnot ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty0)))
         (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x3)))
                  (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v4 (imm64 ?c_masked)))
                 (yield-rewrite (icmp eq (bor ?y ?x) (splat (?x2) (iconst (?x3) (?v4)))))))))
         (return-from c0))
       (when (eq ?ty0 'i128)
         (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax 'i64)))
                (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v5 (imm64 ?c_masked)))
               (yield-rewrite (icmp eq (bor ?y ?x) (sextend i128 (iconst i64 (?v5))))))))
         (return-from c0))
       (when-let* ((?x6 (match-ty-int ?ty0))
                   (?x7 (match-fits-in-64 ?x6)))
         (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x7)))
                (?c_reextended (i64-sextend-u64 ?x7 ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v8 (imm64 ?c_masked)))
               (yield-rewrite (icmp eq (bor ?y ?x) (iconst (?x7) (?v8)))))))))))

  ;; ISLE: (rule (simplify (band ty (band ty (bnot ty x) y) x)) (subsume (all_zero ty)))
  ((band (band (bnot ?x) ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty0)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify (band ty (band ty x (bnot ty y)) y)) (subsume (all_zero ty)))
  ((band (band ?x (bnot ?y)) ?y)
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty0)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify (band ty x (band ty (bnot ty x) y))) (subsume (all_zero ty)))
  ((band ?x (band (bnot ?x) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty0)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify (band ty x (band ty y (bnot ty x)))) (subsume (all_zero ty)))
  ((band ?x (band ?y (bnot ?x)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty0)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify (band ty (bnot ty (bor ty x y)) x)) (subsume (all_zero ty)))
  ((band (bnot (bor ?x ?y)) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty0)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify (band ty (bnot ty (bor ty x y)) y)) (subsume (all_zero ty)))
  ((band (bnot (bor ?x ?y)) ?y)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty0)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify (band ty x (bnot ty (bor ty x y)))) (subsume (all_zero ty)))
  ((band ?x (bnot (bor ?x ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty0)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify (band ty x (bnot ty (bor ty y x)))) (subsume (all_zero ty)))
  ((band ?x (bnot (bor ?y ?x)))
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty0))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty0)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify (uge rty x (band ty x y))) (cmp_true rty))
  ((icmp uge ?x (band ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (uge rty x (band ty y x))) (cmp_true rty))
  ((icmp uge ?x (band ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (ule rty (band ty x y) x)) (cmp_true rty))
  ((icmp ule (band ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (ule rty (band ty y x) x)) (cmp_true rty))
  ((icmp ule (band ?y ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (ugt rty (band ty x y) x)) (subsume (all_zero rty)))
  ((icmp ugt (band ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (ugt rty (band ty y x) x)) (subsume (all_zero rty)))
  ((icmp ugt (band ?y ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (ult rty x (band ty x y))) (subsume (all_zero rty)))
  ((icmp ult ?x (band ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (ult rty x (band ty y x))) (subsume (all_zero rty)))
  ((icmp ult ?x (band ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (uge rty (bor ty x y) x)) (cmp_true rty))
  ((icmp uge (bor ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (uge rty (bor ty y x) x)) (cmp_true rty))
  ((icmp uge (bor ?y ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (ule rty x (bor ty x y))) (cmp_true rty))
  ((icmp ule ?x (bor ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (ule rty x (bor ty y x))) (cmp_true rty))
  ((icmp ule ?x (bor ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (ult rty (bor ty x y) x)) (subsume (all_zero rty)))
  ((icmp ult (bor ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (ult rty (bor ty y x) x)) (subsume (all_zero rty)))
  ((icmp ult (bor ?y ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (ugt rty x (bor ty x y))) (subsume (all_zero rty)))
  ((icmp ugt ?x (bor ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (ugt rty x (bor ty y x))) (subsume (all_zero rty)))
  ((icmp ugt ?x (bor ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (band ty (band ty x y) (band ty x z))) (band ty (band ty x y) z))
  ((band (band ?x ?y) (band ?x ?z))
   (band (band ?x ?y) ?z))

  ;; ISLE: (rule (simplify (band ty (band ty x y) (band ty y z))) (band ty (band ty y x) z))
  ((band (band ?x ?y) (band ?y ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band (band ?y ?x) ?z)))))

  ;; ISLE: (rule (simplify (band ty (band ty x y) (band ty z x))) (band ty (band ty x y) z))
  ((band (band ?x ?y) (band ?z ?x))
   (band (band ?x ?y) ?z))

  ;; ISLE: (rule (simplify (band ty (band ty x y) (band ty z y))) (band ty (band ty y x) z))
  ((band (band ?x ?y) (band ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band (band ?y ?x) ?z)))))

  ;; ISLE: (rule (simplify (popcnt ty (bswap ty x))) (popcnt ty x))
  ((popcnt (bswap ?x))
   (popcnt ?x))

  ;; ISLE: (rule (simplify (popcnt ty (bitrev ty x))) (popcnt ty x))
  ((popcnt (bitrev ?x))
   (popcnt ?x))

  ;; ISLE: (rule (simplify (bxor ty (bxor ty x y) (bxor ty x z))) (subsume (bxor ty y z)))
  ((bxor (bxor ?x ?y) (bxor ?x ?z))
   (bxor ?y ?z))

  ;; ISLE: (rule (simplify (bxor ty (bxor ty x y) (bxor ty z x))) (subsume (bxor ty y z)))
  ((bxor (bxor ?x ?y) (bxor ?z ?x))
   (bxor ?y ?z))

  ;; ISLE: (rule (simplify (bxor ty (bxor ty y x) (bxor ty x z))) (subsume (bxor ty y z)))
  ((bxor (bxor ?y ?x) (bxor ?x ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bxor ?y ?z)))))

  ;; ISLE: (rule (simplify (bxor ty (bxor ty y x) (bxor ty z x))) (subsume (bxor ty y z)))
  ((bxor (bxor ?y ?x) (bxor ?z ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bxor ?y ?z)))))

  ;; ISLE: (rule (simplify (band ty (ineg ty x) (iconst_u ty 1))) (band ty x (iconst_u ty 1)))
  ((band (ineg ?x) (iconst (?ty1) 1))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?ty1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
             (when (u64-lt-eq 1 (ty-umax ?x3))
               (yield-rewrite (band ?x (splat (?x2) (iconst (?x3) 1))))))
           (return-from c0))
         (when (eq ?ty0 'i128)
           (when (u64-lt-eq 1 (ty-umax 'i64)) (yield-rewrite (band ?x (uextend i128 (iconst i64 1)))))
           (return-from c0))
         (when-let* ((?x4 (match-ty-int ?ty0))
                     (?x5 (match-fits-in-64 ?x4)))
           (when (u64-lt-eq 1 (ty-umax ?x5)) (yield-rewrite (band ?x (iconst (?x5) 1)))))))))

  ;; ISLE: (rule (simplify (band ty (band ty x y) (bor ty x z))) (subsume (band ty x y)))
  ((band (band ?x ?y) (bor ?x ?z))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bor ty x z) (band ty x y))) (subsume (band ty x y)))
  ((band (bor ?x ?z) (band ?x ?y))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (band ty x y) (bor ty z x))) (subsume (band ty x y)))
  ((band (band ?x ?y) (bor ?z ?x))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bor ty z x) (band ty x y))) (subsume (band ty x y)))
  ((band (bor ?z ?x) (band ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?z))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band ?x ?y)))))

  ;; ISLE: (rule (simplify (band ty (band ty y x) (bor ty x z))) (subsume (band ty x y)))
  ((band (band ?y ?x) (bor ?x ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band ?x ?y)))))

  ;; ISLE: (rule (simplify (band ty (bor ty x z) (band ty y x))) (subsume (band ty x y)))
  ((band (bor ?x ?z) (band ?y ?x))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (band ty (band ty y x) (bor ty z x))) (subsume (band ty x y)))
  ((band (band ?y ?x) (bor ?z ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band ?x ?y)))))

  ;; ISLE: (rule (simplify (band ty (bor ty z x) (band ty y x))) (subsume (band ty x y)))
  ((band (bor ?z ?x) (band ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?z))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (band ty x y) (bor ty x z))) (subsume (bor ty x z)))
  ((bor (band ?x ?y) (bor ?x ?z))
   (bor ?x ?z))

  ;; ISLE: (rule (simplify (bor ty (bor ty x z) (band ty x y))) (subsume (bor ty x z)))
  ((bor (bor ?x ?z) (band ?x ?y))
   (bor ?x ?z))

  ;; ISLE: (rule (simplify (bor ty (band ty x y) (bor ty z x))) (subsume (bor ty x z)))
  ((bor (band ?x ?y) (bor ?z ?x))
   (bor ?x ?z))

  ;; ISLE: (rule (simplify (bor ty (bor ty z x) (band ty x y))) (subsume (bor ty x z)))
  ((bor (bor ?z ?x) (band ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?z))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor ?x ?z)))))

  ;; ISLE: (rule (simplify (bor ty (band ty y x) (bor ty x z))) (subsume (bor ty x z)))
  ((bor (band ?y ?x) (bor ?x ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?x)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor ?x ?z)))))

  ;; ISLE: (rule (simplify (bor ty (bor ty x z) (band ty y x))) (subsume (bor ty x z)))
  ((bor (bor ?x ?z) (band ?y ?x))
   (bor ?x ?z))

  ;; ISLE: (rule (simplify (bor ty (band ty y x) (bor ty z x))) (subsume (bor ty x z)))
  ((bor (band ?y ?x) (bor ?z ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor ?x ?z)))))

  ;; ISLE: (rule (simplify (bor ty (bor ty z x) (band ty y x))) (subsume (bor ty x z)))
  ((bor (bor ?z ?x) (band ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?z))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bor ?x ?z)))))

  ;; ISLE: (rule (simplify (bor ty (band ty x y) (bxor ty x y))) (bor ty x y))
  ((bor (band ?x ?y) (bxor ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty x y) (band ty x y))) (bor ty x y))
  ((bor (bxor ?x ?y) (band ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (band ty x y) (bxor ty y x))) (bor ty x y))
  ((bor (band ?x ?y) (bxor ?y ?x))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (bxor ty y x) (band ty x y))) (bor ty x y))
  ((bor (bxor ?y ?x) (band ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bnot ty (isub ty (bnot ty x) y))) (iadd ty x y))
  ((bnot (isub (bnot ?x) ?y))
   (iadd ?x ?y))

  ;; ISLE: (rule (simplify (bnot ty (sshr ty (bnot ty x) y))) (sshr ty x y))
  ((bnot (sshr (bnot ?x) ?y))
   (sshr ?x ?y))

  ;; ISLE: (rule (simplify (band ty (bnot ty x) (bor ty x y))) (band ty (bnot ty x) y))
  ((band (bnot ?x) (bor ?x ?y))
   (band (bnot ?x) ?y))

  ;; ISLE: (rule (simplify (band ty (bnot ty x) (bor ty y x))) (band ty (bnot ty x) y))
  ((band (bnot ?x) (bor ?y ?x))
   (band (bnot ?x) ?y))

  ;; ISLE: (rule (simplify (band ty (bor ty x y) (bnot ty x))) (band ty (bnot ty x) y))
  ((band (bor ?x ?y) (bnot ?x))
   (band (bnot ?x) ?y))

  ;; ISLE: (rule (simplify (band ty (bor ty x y) (bnot ty y))) (band ty (bnot ty y) x))
  ((band (bor ?x ?y) (bnot ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (band (bnot ?y) ?x)))))

  ;; ISLE: (rule (simplify (bxor (fits_in_64 (ty_int ty)) (bnot ty x) (iconst ty y))) (bxor ty x (iconst ty
  ;; ISLE:     (imm64_not ty y))))
  ((bxor (bnot ?x) (iconst (?ty1) (?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?ty1 ?ty0)
       (when-let* ((?x2 (match-fits-in-64 ?ty0))
                   (?x3 (match-ty-int ?x2)))
         (when (eql ?x3 ?ty0)
           (let ((?v4 (imm64-not ?ty0 ?y))) (yield-rewrite (bxor ?x (iconst (?ty0) (?v4))))))))))

  ;; ISLE: (rule (simplify (band ty (bnot ty (band ty x y)) (bor ty x y))) (bxor ty x y))
  ((band (bnot (band ?x ?y)) (bor ?x ?y))
   (bxor ?x ?y))

  ;; ISLE: (rule (simplify (bor (ty_int_vec128 ty) (bnot ty (band ty x y)) x)) (subsume (iconst_s ty -1)))
  ((bor (bnot (band ?x ?y)) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?x1 (match-ty-int-vec128 ?ty0)))
     (when (eql ?x1 ?ty0)
       (block c0
         (when-let* ((?x2 (match-ty-vec128 ?ty0)))
           (let* ((?ty (lane-type ?x2))
                  (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                  (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
           (return-from c0))
         (when (eq ?ty0 'i128)
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax 'i64)))
                  (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (sextend i128 (iconst i64 (?v4)))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0))
                     (?x6 (match-fits-in-64 ?x5)))
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x6)))
                  (?c_reextended (i64-sextend-u64 ?x6 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v7 (imm64 ?c_masked))) (yield-rewrite (iconst (?x6) (?v7))))))))))))


;;;; Translated from Cranelift's cranelift/codegen/src/opts/cprop.isle.

(defrw* cprop
  ;; ISLE: (rule (simplify (clz (fits_in_64 ty) (iconst ty kx))) (subsume (iconst ty (imm64_clz ty kx))))
  ((clz (iconst (?ty) (?kx)))
   :eval
   (when-let* ((?x0 (match-fits-in-64 ?ty)))
     (when (eql ?x0 ?ty) (let ((?v1 (imm64-clz ?ty ?kx))) (yield-rewrite (iconst (?ty) (?v1)))))))

  ;; ISLE: (rule (simplify (ctz (fits_in_64 ty) (iconst ty kx))) (subsume (iconst ty (imm64_ctz ty kx))))
  ((ctz (iconst (?ty) (?kx)))
   :eval
   (when-let* ((?x0 (match-fits-in-64 ?ty)))
     (when (eql ?x0 ?ty) (let ((?v1 (imm64-ctz ?ty ?kx))) (yield-rewrite (iconst (?ty) (?v1)))))))

  ;; ISLE: (rule (simplify (iadd (fits_in_64 ty) (iconst ty k1) (iconst ty k2))) (subsume (iconst ty
  ;; ISLE:     (imm64_add ty k1 k2))))
  ((iadd (iconst (?ty) (?k1)) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?x1 (match-fits-in-64 ?ty)))
       (when (eql ?x1 ?ty) (let ((?v2 (imm64-add ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?v2))))))))

  ;; ISLE: (rule (simplify (isub (fits_in_64 ty) (iconst ty k1) (iconst ty k2))) (subsume (iconst ty
  ;; ISLE:     (imm64_sub ty k1 k2))))
  ((isub (iconst (?ty) (?k1)) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?x1 (match-fits-in-64 ?ty)))
       (when (eql ?x1 ?ty) (let ((?v2 (imm64-sub ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?v2))))))))

  ;; ISLE: (rule (simplify (imul (fits_in_64 ty) (iconst ty k1) (iconst ty k2))) (subsume (iconst ty
  ;; ISLE:     (imm64_mul ty k1 k2))))
  ((imul (iconst (?ty) (?k1)) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?x1 (match-fits-in-64 ?ty)))
       (when (eql ?x1 ?ty) (let ((?v2 (imm64-mul ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?v2))))))))

  ;; ISLE: (rule (simplify_skeleton (sdiv (iconst ty k1) (iconst ty k2))) (if-let d (imm64_sdiv ty k1 k2))
  ;; ISLE:     (iconst ty d))
  ((sdiv (iconst (?ty) (?k1)) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?r1 (imm64-sdiv ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?r1))))))

  ;; ISLE: (rule (simplify_skeleton (srem (iconst ty k1) (iconst ty k2))) (if-let d (imm64_srem ty k1 k2))
  ;; ISLE:     (iconst ty d))
  ((srem (iconst (?ty) (?k1)) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?r1 (imm64-srem ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?r1))))))

  ;; ISLE: (rule (simplify_skeleton (udiv (iconst ty k1) (iconst ty k2))) (if-let d (imm64_udiv ty k1 k2))
  ;; ISLE:     (iconst ty d))
  ((udiv (iconst (?ty) (?k1)) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?r1 (imm64-udiv ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?r1))))))

  ;; ISLE: (rule (simplify_skeleton (urem (iconst ty k1) (iconst ty k2))) (if-let d (imm64_urem ty k1 k2))
  ;; ISLE:     (iconst ty d))
  ((urem (iconst (?ty) (?k1)) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?r1 (imm64-urem ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?r1))))))

  ;; ISLE: (rule (simplify (bor (fits_in_64 ty) (iconst ty k1) (iconst ty k2))) (subsume (iconst ty
  ;; ISLE:     (imm64_or ty k1 k2))))
  ((bor (iconst (?ty) (?k1)) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?x1 (match-fits-in-64 ?ty)))
       (when (eql ?x1 ?ty) (let ((?v2 (imm64-or ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?v2))))))))

  ;; ISLE: (rule (simplify (band (fits_in_64 ty) (iconst ty k1) (iconst ty k2))) (subsume (iconst ty
  ;; ISLE:     (imm64_and ty k1 k2))))
  ((band (iconst (?ty) (?k1)) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?x1 (match-fits-in-64 ?ty)))
       (when (eql ?x1 ?ty) (let ((?v2 (imm64-and ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?v2))))))))

  ;; ISLE: (rule (simplify (bxor (fits_in_64 ty) (iconst ty k1) (iconst ty k2))) (subsume (iconst ty
  ;; ISLE:     (imm64_xor ty k1 k2))))
  ((bxor (iconst (?ty) (?k1)) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?x1 (match-fits-in-64 ?ty)))
       (when (eql ?x1 ?ty) (let ((?v2 (imm64-xor ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?v2))))))))

  ;; ISLE: (rule (simplify (bnot (fits_in_64 ty) (iconst ty k))) (subsume (iconst ty (imm64_not ty k))))
  ((bnot (iconst (?ty) (?k)))
   :eval
   (when-let* ((?x0 (match-fits-in-64 ?ty)))
     (when (eql ?x0 ?ty) (let ((?v1 (imm64-not ?ty ?k))) (yield-rewrite (iconst (?ty) (?v1)))))))

  ;; ISLE: (rule (simplify (ishl (fits_in_64 ty) (iconst ty k1) (iconst _ k2))) (subsume (iconst ty
  ;; ISLE:     (imm64_shl ty k1 k2))))
  ((ishl (iconst (?ty) (?k1)) (iconst ?t0 (?k2)))
   :eval
   (when-let* ((?x1 (match-fits-in-64 ?ty)))
     (when (eql ?x1 ?ty) (let ((?v2 (imm64-shl ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?v2)))))))

  ;; ISLE: (rule (simplify (ushr (fits_in_64 ty) (iconst ty k1) (iconst _ k2))) (subsume (iconst ty
  ;; ISLE:     (imm64_ushr ty k1 k2))))
  ((ushr (iconst (?ty) (?k1)) (iconst ?t0 (?k2)))
   :eval
   (when-let* ((?x1 (match-fits-in-64 ?ty)))
     (when (eql ?x1 ?ty) (let ((?v2 (imm64-ushr ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?v2)))))))

  ;; ISLE: (rule (simplify (sshr (fits_in_64 ty) (iconst ty k1) (iconst _ k2))) (subsume (iconst ty
  ;; ISLE:     (imm64_sshr ty k1 k2))))
  ((sshr (iconst (?ty) (?k1)) (iconst ?t0 (?k2)))
   :eval
   (when-let* ((?x1 (match-fits-in-64 ?ty)))
     (when (eql ?x1 ?ty) (let ((?v2 (imm64-sshr ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?v2)))))))

  ;; ISLE: (rule (simplify (rotr (fits_in_64 ty) (iconst ty k1) (iconst _ k2))) (subsume (iconst ty
  ;; ISLE:     (imm64_rotr ty k1 k2))))
  ((rotr (iconst (?ty) (?k1)) (iconst ?t0 (?k2)))
   :eval
   (when-let* ((?x1 (match-fits-in-64 ?ty)))
     (when (eql ?x1 ?ty) (let ((?v2 (imm64-rotr ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?v2)))))))

  ;; ISLE: (rule (simplify (rotl (fits_in_64 ty) (iconst ty k1) (iconst _ k2))) (subsume (iconst ty
  ;; ISLE:     (imm64_rotl ty k1 k2))))
  ((rotl (iconst (?ty) (?k1)) (iconst ?t0 (?k2)))
   :eval
   (when-let* ((?x1 (match-fits-in-64 ?ty)))
     (when (eql ?x1 ?ty) (let ((?v2 (imm64-rotl ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?v2)))))))

  ;; ISLE: (rule (simplify (umin (fits_in_64 ty) (iconst ty k1) (iconst ty k2))) (subsume (iconst ty
  ;; ISLE:     (imm64_umin ty k1 k2))))
  ((umin (iconst (?ty) (?k1)) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?x1 (match-fits-in-64 ?ty)))
       (when (eql ?x1 ?ty)
         (let ((?v2 (imm64-umin ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?v2))))))))

  ;; ISLE: (rule (simplify (umax (fits_in_64 ty) (iconst ty k1) (iconst ty k2))) (subsume (iconst ty
  ;; ISLE:     (imm64_umax ty k1 k2))))
  ((umax (iconst (?ty) (?k1)) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?x1 (match-fits-in-64 ?ty)))
       (when (eql ?x1 ?ty)
         (let ((?v2 (imm64-umax ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?v2))))))))

  ;; ISLE: (rule (simplify (smin (fits_in_64 ty) (iconst ty k1) (iconst ty k2))) (subsume (iconst ty
  ;; ISLE:     (imm64_smin ty k1 k2))))
  ((smin (iconst (?ty) (?k1)) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?x1 (match-fits-in-64 ?ty)))
       (when (eql ?x1 ?ty)
         (let ((?v2 (imm64-smin ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?v2))))))))

  ;; ISLE: (rule (simplify (smax (fits_in_64 ty) (iconst ty k1) (iconst ty k2))) (subsume (iconst ty
  ;; ISLE:     (imm64_smax ty k1 k2))))
  ((smax (iconst (?ty) (?k1)) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?x1 (match-fits-in-64 ?ty)))
       (when (eql ?x1 ?ty)
         (let ((?v2 (imm64-smax ?ty ?k1 ?k2))) (yield-rewrite (iconst (?ty) (?v2))))))))

  ;; ISLE: (rule (simplify (ireduce narrow (iconst (fits_in_64 _) (u64_from_imm64 imm)))) (subsume (iconst
  ;; ISLE:     narrow (imm64_masked narrow imm))))
  ((ireduce (?narrow) (iconst (?k0) (?imm)))
   :eval
   (when-let* ((?x1 (match-fits-in-64 ?k0)))
     (let ((?v2 (imm64-masked ?narrow ?imm))) (yield-rewrite (iconst (?narrow) (?v2))))))

  ;; ISLE: (rule (simplify (uextend (fits_in_64 wide) (iconst_u narrow k))) (subsume (iconst_u wide k)))
  ((uextend (?k0) (iconst ?narrow (?k)))
   :eval
   (when-let* ((?x1 (match-fits-in-64 ?k0))
               (?x2 (match-ty-int ?x1)))
     (when (u64-lt-eq ?k (ty-umax ?x2)) (let ((?v3 (imm64 ?k))) (yield-rewrite (iconst (?x2) (?v3)))))))

  ;; ISLE: (rule (simplify (sextend (fits_in_64 wide) (iconst_s narrow k))) (subsume (iconst_s wide k)))
  ((sextend (?k0) (iconst (?narrow) (?imm2)))
   :eval
   (when-let* ((?x1 (match-fits-in-64 ?k0)))
     (let ((?k (i64-sextend-imm64 ?narrow ?imm2)))
       (when-let* ((?x3 (match-ty-int ?x1)))
         (let* ((?c_masked (u64-and (i64-cast-unsigned ?k) (ty-umax ?x3)))
                (?c_reextended (i64-sextend-u64 ?x3 ?c_masked)))
           (when (i64-eq ?k ?c_reextended)
             (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (iconst (?x3) (?v4))))))))))

  ;; ISLE: (rule (simplify (icmp result_ty cc (iconst ty k1) (iconst ty k2))) (subsume (iconst result_ty
  ;; ISLE:     (imm64_icmp ty cc k1 k2))))
  ((icmp (?cc) (iconst (?ty) (?k1)) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?ty1 (ty-as-truthy ?ty)))
       (let ((?v2 (imm64-icmp ?ty ?cc ?k1 ?k2))) (yield-rewrite (iconst (?ty1) (?v2)))))))

  ;; ISLE: (rule (simplify (iadd ty k @ (iconst ty _) x)) (iadd ty x k))
  ((iadd (iconst (?ty) ?_0) ?x)
   (iadd ?x (iconst (?ty) ?_0)))

  ;; ISLE: (rule (simplify (isub ty k @ (iconst ty _) x)) (ineg ty (isub ty x k)))
  ((isub (iconst (?ty) ?_0) ?x)
   (ineg (isub ?x (iconst (?ty) ?_0))))

  ;; ISLE: (rule (simplify (imul ty k @ (iconst ty _) x)) (imul ty x k))
  ((imul (iconst (?ty) ?_0) ?x)
   (imul ?x (iconst (?ty) ?_0)))

  ;; ISLE: (rule (simplify (bor ty k @ (iconst ty _) x)) (bor ty x k))
  ((bor (iconst (?ty) ?_0) ?x)
   (bor ?x (iconst (?ty) ?_0)))

  ;; ISLE: (rule (simplify (band ty k @ (iconst ty _) x)) (band ty x k))
  ((band (iconst (?ty) ?_0) ?x)
   (band ?x (iconst (?ty) ?_0)))

  ;; ISLE: (rule (simplify (bxor ty k @ (iconst ty _) x)) (bxor ty x k))
  ((bxor (iconst (?ty) ?_0) ?x)
   (bxor ?x (iconst (?ty) ?_0)))

  ;; ISLE: (rule (simplify (smin ty k @ (iconst ty _) x)) (smin ty x k))
  ((smin (iconst (?ty) ?_0) ?x)
   (smin ?x (iconst (?ty) ?_0)))

  ;; ISLE: (rule (simplify (umin ty k @ (iconst ty _) x)) (umin ty x k))
  ((umin (iconst (?ty) ?_0) ?x)
   (umin ?x (iconst (?ty) ?_0)))

  ;; ISLE: (rule (simplify (smax ty k @ (iconst ty _) x)) (smax ty x k))
  ((smax (iconst (?ty) ?_0) ?x)
   (smax ?x (iconst (?ty) ?_0)))

  ;; ISLE: (rule (simplify (umax ty k @ (iconst ty _) x)) (umax ty x k))
  ((umax (iconst (?ty) ?_0) ?x)
   (umax ?x (iconst (?ty) ?_0)))

  ;; ISLE: (rule (simplify (icmp ty cc k @ (iconst _ _) x)) (icmp ty (intcc_swap_args cc) x k))
  ((icmp (?cc) (iconst (?t0) ?_1) ?x)
   :eval
   (let ((?v3 (intcc-swap-args ?cc))) (yield-rewrite (icmp (?v3) ?x (iconst (?t0) ?_1)))))

  ;; ISLE: (rule (simplify (iadd ty (iadd ty x k1 @ (iconst ty _)) k2 @ (iconst ty _))) (iadd ty x (iadd ty
  ;; ISLE:     k1 k2)))
  ((iadd (iadd ?x (iconst (?ty) ?_0)) (iconst (?ty1) ?_2))
   (iadd ?x (iadd (iconst (?ty) ?_0) (iconst (?ty1) ?_2)))
   :guard (eql ?ty1 ?ty))

  ;; ISLE: (rule (simplify (isub ty (isub ty x (iconst ty k1)) (iconst ty k2))) (isub ty x (iconst ty
  ;; ISLE:     (imm64_add ty k1 k2))))
  ((isub (isub ?x (iconst (?ty) (?k1))) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (let ((?v1 (imm64-add ?ty ?k1 ?k2))) (yield-rewrite (isub ?x (iconst (?ty) (?v1)))))))

  ;; ISLE: (rule (simplify (isub ty (isub ty (iconst ty k1) x) (iconst ty k2))) (isub ty (iconst ty
  ;; ISLE:     (imm64_sub ty k1 k2)) x))
  ((isub (isub (iconst (?ty) (?k1)) ?x) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (let ((?v1 (imm64-sub ?ty ?k1 ?k2))) (yield-rewrite (isub (iconst (?ty) (?v1)) ?x)))))

  ;; ISLE: (rule (simplify (isub ty (iadd ty x (iconst ty k1)) (iconst ty k2))) (isub ty x (iconst ty
  ;; ISLE:     (imm64_sub ty k2 k1))))
  ((isub (iadd ?x (iconst (?ty) (?k1))) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (let ((?v1 (imm64-sub ?ty ?k2 ?k1))) (yield-rewrite (isub ?x (iconst (?ty) (?v1)))))))

  ;; ISLE: (rule (simplify (iadd ty (isub ty x (iconst ty k1)) (iconst ty k2))) (iadd ty x (iconst ty
  ;; ISLE:     (imm64_sub ty k2 k1))))
  ((iadd (isub ?x (iconst (?ty) (?k1))) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (let ((?v1 (imm64-sub ?ty ?k2 ?k1))) (yield-rewrite (iadd ?x (iconst (?ty) (?v1)))))))

  ;; ISLE: (rule (simplify (iadd ty (isub ty (iconst ty k1) x) (iconst ty k2))) (isub ty (iconst ty
  ;; ISLE:     (imm64_add ty k1 k2)) x))
  ((iadd (isub (iconst (?ty) (?k1)) ?x) (iconst (?ty0) (?k2)))
   :eval
   (when (eql ?ty0 ?ty)
     (let ((?v1 (imm64-add ?ty ?k1 ?k2))) (yield-rewrite (isub (iconst (?ty) (?v1)) ?x)))))

  ;; ISLE: (rule (simplify (imul ty (imul ty x k1 @ (iconst ty _)) k2 @ (iconst ty _))) (imul ty x (imul ty
  ;; ISLE:     k1 k2)))
  ((imul (imul ?x (iconst (?ty) ?_0)) (iconst (?ty1) ?_2))
   (imul ?x (imul (iconst (?ty) ?_0) (iconst (?ty1) ?_2)))
   :guard (eql ?ty1 ?ty))

  ;; ISLE: (rule (simplify (bor ty (bor ty x k1 @ (iconst ty _)) k2 @ (iconst ty _))) (bor ty x (bor ty k1
  ;; ISLE:     k2)))
  ((bor (bor ?x (iconst (?ty) ?_0)) (iconst (?ty1) ?_2))
   (bor ?x (bor (iconst (?ty) ?_0) (iconst (?ty1) ?_2)))
   :guard (eql ?ty1 ?ty))

  ;; ISLE: (rule (simplify (band ty (band ty x k1 @ (iconst ty _)) k2 @ (iconst ty _))) (band ty x (band ty
  ;; ISLE:     k1 k2)))
  ((band (band ?x (iconst (?ty) ?_0)) (iconst (?ty1) ?_2))
   (band ?x (band (iconst (?ty) ?_0) (iconst (?ty1) ?_2)))
   :guard (eql ?ty1 ?ty))

  ;; ISLE: (rule (simplify (bxor ty (bxor ty x k1 @ (iconst ty _)) k2 @ (iconst ty _))) (bxor ty x (bxor ty
  ;; ISLE:     k1 k2)))
  ((bxor (bxor ?x (iconst (?ty) ?_0)) (iconst (?ty1) ?_2))
   (bxor ?x (bxor (iconst (?ty) ?_0) (iconst (?ty1) ?_2)))
   :guard (eql ?ty1 ?ty))

  ;; ISLE: (rule (simplify (select ty (iconst_u _ (u64_when_non_zero)) x _)) (subsume x))
  ((select (iconst ?t0 (?k1)) ?x ?_3)
   :eval
   (when-let* ((?x2 (match-u64-matches-non-zero ?k1))) (yield-rewrite ?x)))

  ;; ISLE: (rule (simplify (select ty (all_zero _) _ y)) (subsume y))
  ((select (?op1 ?t0 0) ?_2 ?y)
   ?y
   :guard (member ?op1 '(iconst vconst)))
  ((select (?op3 0) ?_5 ?y)
   ?y
   :guard (member ?op3 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (umin ty (umin ty x k1 @ (iconst ty _)) k2 @ (iconst ty _))) (umin ty x (umin ty
  ;; ISLE:     k1 k2)))
  ((umin (umin ?x (iconst (?ty) ?_0)) (iconst (?ty1) ?_2))
   (umin ?x (umin (iconst (?ty) ?_0) (iconst (?ty1) ?_2)))
   :guard (eql ?ty1 ?ty))

  ;; ISLE: (rule (simplify (umax ty (umax ty x k1 @ (iconst ty _)) k2 @ (iconst ty _))) (umax ty x (umax ty
  ;; ISLE:     k1 k2)))
  ((umax (umax ?x (iconst (?ty) ?_0)) (iconst (?ty1) ?_2))
   (umax ?x (umax (iconst (?ty) ?_0) (iconst (?ty1) ?_2)))
   :guard (eql ?ty1 ?ty))

  ;; ISLE: (rule (simplify (smin ty (smin ty x k1 @ (iconst ty _)) k2 @ (iconst ty _))) (smin ty x (smin ty
  ;; ISLE:     k1 k2)))
  ((smin (smin ?x (iconst (?ty) ?_0)) (iconst (?ty1) ?_2))
   (smin ?x (smin (iconst (?ty) ?_0) (iconst (?ty1) ?_2)))
   :guard (eql ?ty1 ?ty))

  ;; ISLE: (rule (simplify (smax ty (smax ty x k1 @ (iconst ty _)) k2 @ (iconst ty _))) (smax ty x (smax ty
  ;; ISLE:     k1 k2)))
  ((smax (smax ?x (iconst (?ty) ?_0)) (iconst (?ty1) ?_2))
   (smax ?x (smax (iconst (?ty) ?_0) (iconst (?ty1) ?_2)))
   :guard (eql ?ty1 ?ty))

  ;; ISLE: (rule (simplify (eq ty1 (iadd ty2 x k1 @ (iconst _ _)) k2 @ (iconst _ _))) (eq ty1 x (isub ty2
  ;; ISLE:     k2 k1)))
  ((icmp eq (iadd ?x (iconst (?t0) ?_1)) (iconst (?t2) ?_3))
   (icmp eq ?x (isub (iconst (?t2) ?_3) (iconst (?t0) ?_1))))

  ;; ISLE: (rule (simplify (ne ty1 (iadd ty2 x k1 @ (iconst _ _)) k2 @ (iconst _ _))) (ne ty1 x (isub ty2
  ;; ISLE:     k2 k1)))
  ((icmp ne (iadd ?x (iconst (?t0) ?_1)) (iconst (?t2) ?_3))
   (icmp ne ?x (isub (iconst (?t2) ?_3) (iconst (?t0) ?_1))))

  ;; ISLE: (rule (simplify (eq ty1 (isub ty2 x k1 @ (iconst _ _)) k2 @ (iconst _ _))) (eq ty1 x (iadd ty2
  ;; ISLE:     k2 k1)))
  ((icmp eq (isub ?x (iconst (?t0) ?_1)) (iconst (?t2) ?_3))
   (icmp eq ?x (iadd (iconst (?t2) ?_3) (iconst (?t0) ?_1))))

  ;; ISLE: (rule (simplify (ne ty1 (isub ty2 x k1 @ (iconst _ _)) k2 @ (iconst _ _))) (ne ty1 x (iadd ty2
  ;; ISLE:     k2 k1)))
  ((icmp ne (isub ?x (iconst (?t0) ?_1)) (iconst (?t2) ?_3))
   (icmp ne ?x (iadd (iconst (?t2) ?_3) (iconst (?t0) ?_1))))

  ;; ISLE: (rule (simplify (eq ty1 (iadd ty2 x k1 @ (iconst _ _)) (iadd ty3 y k2 @ (iconst _ _)))) (eq ty1
  ;; ISLE:     x (iadd ty2 y (isub ty3 k2 k1))))
  ((icmp eq (iadd ?x (iconst (?t0) ?_1)) (iadd ?y (iconst (?t2) ?_3)))
   (icmp eq ?x (iadd ?y (isub (iconst (?t2) ?_3) (iconst (?t0) ?_1)))))

  ;; ISLE: (rule (simplify (ne ty1 (iadd ty2 x k1 @ (iconst _ _)) (iadd ty3 y k2 @ (iconst _ _)))) (ne ty1
  ;; ISLE:     x (iadd ty2 y (isub ty3 k2 k1))))
  ((icmp ne (iadd ?x (iconst (?t0) ?_1)) (iadd ?y (iconst (?t2) ?_3)))
   (icmp ne ?x (iadd ?y (isub (iconst (?t2) ?_3) (iconst (?t0) ?_1)))))

  ;; ISLE: (rule (simplify (isub ty x (iconst_s ty k))) (if-let true (u64_lt (i64_cast_unsigned
  ;; ISLE:     (i64_wrapping_neg k)) (i64_cast_unsigned k))) (iadd ty x (iconst ty (imm64_neg ty (imm64
  ;; ISLE:     (i64_cast_unsigned k))))))
  ((isub ?x (iconst (?ty) (?imm0)))
   :eval
   (let ((?k (i64-sextend-imm64 ?ty ?imm0)))
     (when (u64-lt (i64-cast-unsigned (i64-wrapping-neg ?k)) (i64-cast-unsigned ?k))
       (let ((?v1 (imm64-neg ?ty (imm64 (i64-cast-unsigned ?k)))))
         (yield-rewrite (iadd ?x (iconst (?ty) (?v1))))))))

  ;; ISLE: (rule (simplify (splat (ty_vec128 dst) (iconst $I8 n))) (vconst dst (splat8 (u64_uextend_imm64
  ;; ISLE:     $I8 n))))
  ((splat (?k0) (iconst i8 (?n)))
   :eval
   (when-let* ((?x1 (match-ty-vec128 ?k0)))
     (let ((?v2 (splat8 (u64-uextend-imm64 'i8 ?n)))) (yield-rewrite (vconst (?x1) (?v2))))))

  ;; ISLE: (rule (simplify (splat (ty_vec128 dst) (iconst $I16 n))) (vconst dst (splat16 (u64_uextend_imm64
  ;; ISLE:     $I16 n))))
  ((splat (?k0) (iconst i16 (?n)))
   :eval
   (when-let* ((?x1 (match-ty-vec128 ?k0)))
     (let ((?v2 (splat16 (u64-uextend-imm64 'i16 ?n)))) (yield-rewrite (vconst (?x1) (?v2))))))

  ;; ISLE: (rule (simplify (splat (ty_vec128 dst) (iconst $I32 n))) (vconst dst (splat32 (u64_uextend_imm64
  ;; ISLE:     $I32 n))))
  ((splat (?k0) (iconst i32 (?n)))
   :eval
   (when-let* ((?x1 (match-ty-vec128 ?k0)))
     (let ((?v2 (splat32 (u64-uextend-imm64 'i32 ?n)))) (yield-rewrite (vconst (?x1) (?v2))))))

  ;; ISLE: (rule (simplify (splat (ty_vec128 dst) (iconst $I64 n))) (vconst dst (splat64 (u64_uextend_imm64
  ;; ISLE:     $I64 n))))
  ((splat (?k0) (iconst i64 (?n)))
   :eval
   (when-let* ((?x1 (match-ty-vec128 ?k0)))
     (let ((?v2 (splat64 (u64-uextend-imm64 'i64 ?n)))) (yield-rewrite (vconst (?x1) (?v2))))))

  ;; ISLE: (rule (simplify (splat (ty_vec128 dst) (f32const _ (u32_from_ieee32 n)))) (vconst dst (splat32
  ;; ISLE:     n)))
  ((splat (?k0) (f32const (?n)))
   :eval
   (when-let* ((?x1 (match-ty-vec128 ?k0)))
     (let ((?v2 (splat32 ?n))) (yield-rewrite (vconst (?x1) (?v2))))))

  ;; ISLE: (rule (simplify (splat (ty_vec128 dst) (f64const _ (u64_from_ieee64 n)))) (vconst dst (splat64
  ;; ISLE:     n)))
  ((splat (?k0) (f64const (?n)))
   :eval
   (when-let* ((?x1 (match-ty-vec128 ?k0)))
     (let ((?v2 (splat64 ?n))) (yield-rewrite (vconst (?x1) (?v2))))))

  ;; ISLE: (rule (simplify (scalar_to_vector (ty_vec128_int dst) (iconst ty n))) (vconst dst
  ;; ISLE:     (scalar_to_vector_const64 (u64_uextend_imm64 ty n))))
  ((scalar_to_vector (?k0) (iconst (?ty) (?n)))
   :eval
   (when-let* ((?x1 (match-ty-vec128-int ?k0)))
     (let ((?v2 (scalar-to-vector-const64 (u64-uextend-imm64 ?ty ?n))))
       (yield-rewrite (vconst (?x1) (?v2))))))

  ;; ISLE: (rule (simplify (scalar_to_vector (ty_vec128 dst) (f16const _ (u16_from_ieee16 n)))) (vconst dst
  ;; ISLE:     (scalar_to_vector_const64 (u16_into_u64 n))))
  ((scalar_to_vector (?k0) (f16const (?n)))
   :eval
   (when-let* ((?x1 (match-ty-vec128 ?k0)))
     (let ((?v2 (scalar-to-vector-const64 (u16-into-u64 ?n)))) (yield-rewrite (vconst (?x1) (?v2))))))

  ;; ISLE: (rule (simplify (scalar_to_vector (ty_vec128 dst) (f32const _ (u32_from_ieee32 n)))) (vconst dst
  ;; ISLE:     (scalar_to_vector_const64 (u32_into_u64 n))))
  ((scalar_to_vector (?k0) (f32const (?n)))
   :eval
   (when-let* ((?x1 (match-ty-vec128 ?k0)))
     (let ((?v2 (scalar-to-vector-const64 (u32-into-u64 ?n)))) (yield-rewrite (vconst (?x1) (?v2))))))

  ;; ISLE: (rule (simplify (scalar_to_vector (ty_vec128 dst) (f64const _ (u64_from_ieee64 n)))) (vconst dst
  ;; ISLE:     (scalar_to_vector_const64 n)))
  ((scalar_to_vector (?k0) (f64const (?n)))
   :eval
   (when-let* ((?x1 (match-ty-vec128 ?k0)))
     (let ((?v2 (scalar-to-vector-const64 ?n))) (yield-rewrite (vconst (?x1) (?v2))))))

  ;; ISLE: (rule (simplify (ishl ty (ishl ty a @ (iconst _ _) b) c @ (iconst _ _))) (ishl ty (ishl ty a c)
  ;; ISLE:     b))
  ((ishl (ishl (iconst (?t0) ?_1) ?b) (iconst (?t2) ?_3))
   (ishl (ishl (iconst (?t0) ?_1) (iconst (?t2) ?_3)) ?b))

  ;; ISLE: (rule (simplify (ushr ty (ushr ty a @ (iconst _ _) b) c @ (iconst _ _))) (ushr ty (ushr ty a c)
  ;; ISLE:     b))
  ((ushr (ushr (iconst (?t0) ?_1) ?b) (iconst (?t2) ?_3))
   (ushr (ushr (iconst (?t0) ?_1) (iconst (?t2) ?_3)) ?b))

  ;; ISLE: (rule (simplify (sshr ty (sshr ty a @ (iconst _ _) b) c @ (iconst _ _))) (sshr ty (sshr ty a c)
  ;; ISLE:     b))
  ((sshr (sshr (iconst (?t0) ?_1) ?b) (iconst (?t2) ?_3))
   (sshr (sshr (iconst (?t0) ?_1) (iconst (?t2) ?_3)) ?b))

  ;; ISLE: (rule (simplify (iadd ty (iadd ty a b @ (iconst _ _)) (iadd ty c d @ (iconst _ _)))) (iadd ty
  ;; ISLE:     (iadd ty a c) (iadd ty b d)))
  ((iadd (iadd ?a (iconst (?t0) ?_1)) (iadd ?c (iconst (?t2) ?_3)))
   (iadd (iadd ?a ?c) (iadd (iconst (?t0) ?_1) (iconst (?t2) ?_3)))
   :guard (eql ?t2 ?t0))

  ;; ISLE: (rule (simplify (imul ty (imul ty a b @ (iconst _ _)) (imul ty c d @ (iconst _ _)))) (imul ty
  ;; ISLE:     (imul ty a c) (imul ty b d)))
  ((imul (imul ?a (iconst (?t0) ?_1)) (imul ?c (iconst (?t2) ?_3)))
   (imul (imul ?a ?c) (imul (iconst (?t0) ?_1) (iconst (?t2) ?_3)))
   :guard (eql ?t2 ?t0))

  ;; ISLE: (rule (simplify (band ty (band ty a b @ (iconst _ _)) (band ty c d @ (iconst _ _)))) (band ty
  ;; ISLE:     (band ty a c) (band ty b d)))
  ((band (band ?a (iconst (?t0) ?_1)) (band ?c (iconst (?t2) ?_3)))
   (band (band ?a ?c) (band (iconst (?t0) ?_1) (iconst (?t2) ?_3)))
   :guard (eql ?t2 ?t0))

  ;; ISLE: (rule (simplify (bor ty (bor ty a b @ (iconst _ _)) (bor ty c d @ (iconst _ _)))) (bor ty (bor
  ;; ISLE:     ty a c) (bor ty b d)))
  ((bor (bor ?a (iconst (?t0) ?_1)) (bor ?c (iconst (?t2) ?_3)))
   (bor (bor ?a ?c) (bor (iconst (?t0) ?_1) (iconst (?t2) ?_3)))
   :guard (eql ?t2 ?t0))

  ;; ISLE: (rule (simplify (bxor ty (bxor ty a b @ (iconst _ _)) (bxor ty c d @ (iconst _ _)))) (bxor ty
  ;; ISLE:     (bxor ty a c) (bxor ty b d)))
  ((bxor (bxor ?a (iconst (?t0) ?_1)) (bxor ?c (iconst (?t2) ?_3)))
   (bxor (bxor ?a ?c) (bxor (iconst (?t0) ?_1) (iconst (?t2) ?_3)))
   :guard (eql ?t2 ?t0))

  ;; ISLE: (rule (simplify (fcvt_from_uint $F32 (iconst_u _ n))) (f32const $F32 (f32_from_uint n)))
  ((fcvt_from_uint f32 (iconst ?t0 (?n)))
   :eval
   (let ((?v1 (f32-from-uint ?n))) (yield-rewrite (f32const (?v1)))))

  ;; ISLE: (rule (simplify (fcvt_from_uint $F64 (iconst_u _ n))) (f64const $F64 (f64_from_uint n)))
  ((fcvt_from_uint f64 (iconst ?t0 (?n)))
   :eval
   (let ((?v1 (f64-from-uint ?n))) (yield-rewrite (f64const (?v1)))))

  ;; ISLE: (rule (simplify (fcvt_from_sint $F32 (iconst_s _ n))) (f32const $F32 (f32_from_sint n)))
  ((fcvt_from_sint f32 (iconst (?t0) (?imm1)))
   :eval
   (let* ((?n (i64-sextend-imm64 ?t0 ?imm1))
          (?v2 (f32-from-sint ?n)))
     (yield-rewrite (f32const (?v2)))))

  ;; ISLE: (rule (simplify (fcvt_from_sint $F64 (iconst_s _ n))) (f64const $F64 (f64_from_sint n)))
  ((fcvt_from_sint f64 (iconst (?t0) (?imm1)))
   :eval
   (let* ((?n (i64-sextend-imm64 ?t0 ?imm1))
          (?v2 (f64-from-sint ?n)))
     (yield-rewrite (f64const (?v2)))))

  ;; ISLE: (rule (simplify (bswap $I16 (iconst ty (u64_from_imm64 n)))) (subsume (iconst $I16 (imm64
  ;; ISLE:     (u64_bswap16 n)))))
  ((bswap (iconst (?ty) (?n)))
   :eval
   (when (eq ?ty 'i16) (let ((?v0 (imm64 (u64-bswap16 ?n)))) (yield-rewrite (iconst i16 (?v0))))))

  ;; ISLE: (rule (simplify (bswap $I32 (iconst ty (u64_from_imm64 n)))) (subsume (iconst $I32 (imm64
  ;; ISLE:     (u64_bswap32 n)))))
  ((bswap (iconst (?ty) (?n)))
   :eval
   (when (eq ?ty 'i32) (let ((?v0 (imm64 (u64-bswap32 ?n)))) (yield-rewrite (iconst i32 (?v0))))))

  ;; ISLE: (rule (simplify (bswap $I64 (iconst ty (u64_from_imm64 n)))) (subsume (iconst $I64 (imm64
  ;; ISLE:     (u64_bswap64 n)))))
  ((bswap (iconst (?ty) (?n)))
   :eval
   (when (eq ?ty 'i64) (let ((?v0 (imm64 (u64-bswap64 ?n)))) (yield-rewrite (iconst i64 (?v0))))))

  ;; ISLE: (rule (simplify (fadd $F32 (f32const $F32 lhs) (f32const $F32 rhs))) (if-let r (f32_add lhs
  ;; ISLE:     rhs)) (subsume (f32const $F32 r)))
  ((fadd (f32const (?lhs)) (f32const (?rhs)))
   :eval
   (when-let* ((?r0 (f32-add ?lhs ?rhs))) (yield-rewrite (f32const (?r0)))))

  ;; ISLE: (rule (simplify (fadd $F64 (f64const $F64 lhs) (f64const $F64 rhs))) (if-let r (f64_add lhs
  ;; ISLE:     rhs)) (subsume (f64const $F64 r)))
  ((fadd (f64const (?lhs)) (f64const (?rhs)))
   :eval
   (when-let* ((?r0 (f64-add ?lhs ?rhs))) (yield-rewrite (f64const (?r0)))))

  ;; ISLE: (rule (simplify (fsub $F32 (f32const $F32 lhs) (f32const $F32 rhs))) (if-let r (f32_sub lhs
  ;; ISLE:     rhs)) (subsume (f32const $F32 r)))
  ((fsub (f32const (?lhs)) (f32const (?rhs)))
   :eval
   (when-let* ((?r0 (f32-sub ?lhs ?rhs))) (yield-rewrite (f32const (?r0)))))

  ;; ISLE: (rule (simplify (fsub $F64 (f64const $F64 lhs) (f64const $F64 rhs))) (if-let r (f64_sub lhs
  ;; ISLE:     rhs)) (subsume (f64const $F64 r)))
  ((fsub (f64const (?lhs)) (f64const (?rhs)))
   :eval
   (when-let* ((?r0 (f64-sub ?lhs ?rhs))) (yield-rewrite (f64const (?r0)))))

  ;; ISLE: (rule (simplify (fmul $F32 (f32const $F32 lhs) (f32const $F32 rhs))) (if-let r (f32_mul lhs
  ;; ISLE:     rhs)) (subsume (f32const $F32 r)))
  ((fmul (f32const (?lhs)) (f32const (?rhs)))
   :eval
   (when-let* ((?r0 (f32-mul ?lhs ?rhs))) (yield-rewrite (f32const (?r0)))))

  ;; ISLE: (rule (simplify (fmul $F64 (f64const $F64 lhs) (f64const $F64 rhs))) (if-let r (f64_mul lhs
  ;; ISLE:     rhs)) (subsume (f64const $F64 r)))
  ((fmul (f64const (?lhs)) (f64const (?rhs)))
   :eval
   (when-let* ((?r0 (f64-mul ?lhs ?rhs))) (yield-rewrite (f64const (?r0)))))

  ;; ISLE: (rule (simplify (fdiv $F32 (f32const $F32 lhs) (f32const $F32 rhs))) (if-let r (f32_div lhs
  ;; ISLE:     rhs)) (subsume (f32const $F32 r)))
  ((fdiv (f32const (?lhs)) (f32const (?rhs)))
   :eval
   (when-let* ((?r0 (f32-div ?lhs ?rhs))) (yield-rewrite (f32const (?r0)))))

  ;; ISLE: (rule (simplify (fdiv $F64 (f64const $F64 lhs) (f64const $F64 rhs))) (if-let r (f64_div lhs
  ;; ISLE:     rhs)) (subsume (f64const $F64 r)))
  ((fdiv (f64const (?lhs)) (f64const (?rhs)))
   :eval
   (when-let* ((?r0 (f64-div ?lhs ?rhs))) (yield-rewrite (f64const (?r0)))))

  ;; ISLE: (rule (simplify (sqrt $F32 (f32const $F32 n))) (if-let r (f32_sqrt n)) (subsume (f32const $F32
  ;; ISLE:     r)))
  ((sqrt (f32const (?n)))
   :eval
   (when-let* ((?r0 (f32-sqrt ?n))) (yield-rewrite (f32const (?r0)))))

  ;; ISLE: (rule (simplify (sqrt $F64 (f64const $F64 n))) (if-let r (f64_sqrt n)) (subsume (f64const $F64
  ;; ISLE:     r)))
  ((sqrt (f64const (?n)))
   :eval
   (when-let* ((?r0 (f64-sqrt ?n))) (yield-rewrite (f64const (?r0)))))

  ;; ISLE: (rule (simplify (ceil $F32 (f32const $F32 n))) (if-let r (f32_ceil n)) (subsume (f32const $F32
  ;; ISLE:     r)))
  ((ceil (f32const (?n)))
   :eval
   (when-let* ((?r0 (f32-ceil ?n))) (yield-rewrite (f32const (?r0)))))

  ;; ISLE: (rule (simplify (ceil $F64 (f64const $F64 n))) (if-let r (f64_ceil n)) (subsume (f64const $F64
  ;; ISLE:     r)))
  ((ceil (f64const (?n)))
   :eval
   (when-let* ((?r0 (f64-ceil ?n))) (yield-rewrite (f64const (?r0)))))

  ;; ISLE: (rule (simplify (floor $F32 (f32const $F32 n))) (if-let r (f32_floor n)) (subsume (f32const $F32
  ;; ISLE:     r)))
  ((floor (f32const (?n)))
   :eval
   (when-let* ((?r0 (f32-floor ?n))) (yield-rewrite (f32const (?r0)))))

  ;; ISLE: (rule (simplify (floor $F64 (f64const $F64 n))) (if-let r (f64_floor n)) (subsume (f64const $F64
  ;; ISLE:     r)))
  ((floor (f64const (?n)))
   :eval
   (when-let* ((?r0 (f64-floor ?n))) (yield-rewrite (f64const (?r0)))))

  ;; ISLE: (rule (simplify (trunc $F32 (f32const $F32 n))) (if-let r (f32_trunc n)) (subsume (f32const $F32
  ;; ISLE:     r)))
  ((trunc (f32const (?n)))
   :eval
   (when-let* ((?r0 (f32-trunc ?n))) (yield-rewrite (f32const (?r0)))))

  ;; ISLE: (rule (simplify (trunc $F64 (f64const $F64 n))) (if-let r (f64_trunc n)) (subsume (f64const $F64
  ;; ISLE:     r)))
  ((trunc (f64const (?n)))
   :eval
   (when-let* ((?r0 (f64-trunc ?n))) (yield-rewrite (f64const (?r0)))))

  ;; ISLE: (rule (simplify (nearest $F32 (f32const $F32 n))) (if-let r (f32_nearest n)) (subsume (f32const
  ;; ISLE:     $F32 r)))
  ((nearest (f32const (?n)))
   :eval
   (when-let* ((?r0 (f32-nearest ?n))) (yield-rewrite (f32const (?r0)))))

  ;; ISLE: (rule (simplify (nearest $F64 (f64const $F64 n))) (if-let r (f64_nearest n)) (subsume (f64const
  ;; ISLE:     $F64 r)))
  ((nearest (f64const (?n)))
   :eval
   (when-let* ((?r0 (f64-nearest ?n))) (yield-rewrite (f64const (?r0)))))

  ;; ISLE: (rule (simplify (fmin $F16 (f16const $F16 n) (f16const $F16 m))) (if-let r (f16_min n m))
  ;; ISLE:     (subsume (f16const $F16 r)))
  ((fmin (f16const (?n)) (f16const (?m)))
   :eval
   (when-let* ((?r0 (f16-min ?n ?m))) (yield-rewrite (f16const (?r0)))))

  ;; ISLE: (rule (simplify (fmin $F32 (f32const $F32 n) (f32const $F32 m))) (if-let r (f32_min n m))
  ;; ISLE:     (subsume (f32const $F32 r)))
  ((fmin (f32const (?n)) (f32const (?m)))
   :eval
   (when-let* ((?r0 (f32-min ?n ?m))) (yield-rewrite (f32const (?r0)))))

  ;; ISLE: (rule (simplify (fmin $F64 (f64const $F64 n) (f64const $F64 m))) (if-let r (f64_min n m))
  ;; ISLE:     (subsume (f64const $F64 r)))
  ((fmin (f64const (?n)) (f64const (?m)))
   :eval
   (when-let* ((?r0 (f64-min ?n ?m))) (yield-rewrite (f64const (?r0)))))

  ;; ISLE: (rule (simplify (fmin $F128 (f128const $F128 (ieee128_constant n)) (f128const $F128
  ;; ISLE:     (ieee128_constant m)))) (if-let r (f128_min n m)) (subsume (f128const $F128
  ;; ISLE:     (ieee128_constant r))))
  ((fmin (f128const (?n)) (f128const (?m)))
   :eval
   (when-let* ((?r0 (f128-min ?n ?m)))
     (let ((?v1 (ieee128-constant ?r0))) (yield-rewrite (f128const (?v1))))))

  ;; ISLE: (rule (simplify (fmax $F16 (f16const $F16 n) (f16const $F16 m))) (if-let r (f16_max n m))
  ;; ISLE:     (subsume (f16const $F16 r)))
  ((fmax (f16const (?n)) (f16const (?m)))
   :eval
   (when-let* ((?r0 (f16-max ?n ?m))) (yield-rewrite (f16const (?r0)))))

  ;; ISLE: (rule (simplify (fmax $F32 (f32const $F32 n) (f32const $F32 m))) (if-let r (f32_max n m))
  ;; ISLE:     (subsume (f32const $F32 r)))
  ((fmax (f32const (?n)) (f32const (?m)))
   :eval
   (when-let* ((?r0 (f32-max ?n ?m))) (yield-rewrite (f32const (?r0)))))

  ;; ISLE: (rule (simplify (fmax $F64 (f64const $F64 n) (f64const $F64 m))) (if-let r (f64_max n m))
  ;; ISLE:     (subsume (f64const $F64 r)))
  ((fmax (f64const (?n)) (f64const (?m)))
   :eval
   (when-let* ((?r0 (f64-max ?n ?m))) (yield-rewrite (f64const (?r0)))))

  ;; ISLE: (rule (simplify (fmax $F128 (f128const $F128 (ieee128_constant n)) (f128const $F128
  ;; ISLE:     (ieee128_constant m)))) (if-let r (f128_max n m)) (subsume (f128const $F128
  ;; ISLE:     (ieee128_constant r))))
  ((fmax (f128const (?n)) (f128const (?m)))
   :eval
   (when-let* ((?r0 (f128-max ?n ?m)))
     (let ((?v1 (ieee128-constant ?r0))) (yield-rewrite (f128const (?v1))))))

  ;; ISLE: (rule (simplify (fneg $F16 (f16const $F16 n))) (subsume (f16const $F16 (f16_neg n))))
  ((fneg (f16const (?n)))
   :eval
   (let ((?v0 (f16-neg ?n))) (yield-rewrite (f16const (?v0)))))

  ;; ISLE: (rule (simplify (fneg $F32 (f32const $F32 n))) (subsume (f32const $F32 (f32_neg n))))
  ((fneg (f32const (?n)))
   :eval
   (let ((?v0 (f32-neg ?n))) (yield-rewrite (f32const (?v0)))))

  ;; ISLE: (rule (simplify (fneg $F64 (f64const $F64 n))) (subsume (f64const $F64 (f64_neg n))))
  ((fneg (f64const (?n)))
   :eval
   (let ((?v0 (f64-neg ?n))) (yield-rewrite (f64const (?v0)))))

  ;; ISLE: (rule (simplify (fneg $F128 (f128const $F128 (ieee128_constant n)))) (subsume (f128const $F128
  ;; ISLE:     (ieee128_constant (f128_neg n)))))
  ((fneg (f128const (?n)))
   :eval
   (let ((?v0 (ieee128-constant (f128-neg ?n)))) (yield-rewrite (f128const (?v0)))))

  ;; ISLE: (rule (simplify (fabs $F16 (f16const $F16 n))) (subsume (f16const $F16 (f16_abs n))))
  ((fabs (f16const (?n)))
   :eval
   (let ((?v0 (f16-abs ?n))) (yield-rewrite (f16const (?v0)))))

  ;; ISLE: (rule (simplify (fabs $F32 (f32const $F32 n))) (subsume (f32const $F32 (f32_abs n))))
  ((fabs (f32const (?n)))
   :eval
   (let ((?v0 (f32-abs ?n))) (yield-rewrite (f32const (?v0)))))

  ;; ISLE: (rule (simplify (fabs $F64 (f64const $F64 n))) (subsume (f64const $F64 (f64_abs n))))
  ((fabs (f64const (?n)))
   :eval
   (let ((?v0 (f64-abs ?n))) (yield-rewrite (f64const (?v0)))))

  ;; ISLE: (rule (simplify (fabs $F128 (f128const $F128 (ieee128_constant n)))) (subsume (f128const $F128
  ;; ISLE:     (ieee128_constant (f128_abs n)))))
  ((fabs (f128const (?n)))
   :eval
   (let ((?v0 (ieee128-constant (f128-abs ?n)))) (yield-rewrite (f128const (?v0)))))

  ;; ISLE: (rule (simplify (fcopysign $F16 (f16const $F16 n) (f16const $F16 m))) (subsume (f16const $F16
  ;; ISLE:     (f16_copysign n m))))
  ((fcopysign (f16const (?n)) (f16const (?m)))
   :eval
   (let ((?v0 (f16-copysign ?n ?m))) (yield-rewrite (f16const (?v0)))))

  ;; ISLE: (rule (simplify (fcopysign $F32 (f32const $F32 n) (f32const $F32 m))) (subsume (f32const $F32
  ;; ISLE:     (f32_copysign n m))))
  ((fcopysign (f32const (?n)) (f32const (?m)))
   :eval
   (let ((?v0 (f32-copysign ?n ?m))) (yield-rewrite (f32const (?v0)))))

  ;; ISLE: (rule (simplify (fcopysign $F64 (f64const $F64 n) (f64const $F64 m))) (subsume (f64const $F64
  ;; ISLE:     (f64_copysign n m))))
  ((fcopysign (f64const (?n)) (f64const (?m)))
   :eval
   (let ((?v0 (f64-copysign ?n ?m))) (yield-rewrite (f64const (?v0)))))

  ;; ISLE: (rule (simplify (fcopysign $F128 (f128const $F128 (ieee128_constant n)) (f128const $F128
  ;; ISLE:     (ieee128_constant m)))) (subsume (f128const $F128 (ieee128_constant (f128_copysign n m)))))
  ((fcopysign (f128const (?n)) (f128const (?m)))
   :eval
   (let ((?v0 (ieee128-constant (f128-copysign ?n ?m)))) (yield-rewrite (f128const (?v0)))))

  ;; ISLE: (rule (simplify (bnot (fits_in_64 ty) (iadd ty x (iconst ty y)))) (iadd ty (bnot ty x) (iconst
  ;; ISLE:     ty (imm64_neg ty y))))
  ((bnot (iadd ?x (iconst (?ty) (?y))))
   :eval
   (when-let* ((?x0 (match-fits-in-64 ?ty)))
     (when (eql ?x0 ?ty)
       (let ((?v1 (imm64-neg ?ty ?y))) (yield-rewrite (iadd (bnot ?x) (iconst (?ty) (?v1)))))))))


;;;; Translated from Cranelift's cranelift/codegen/src/opts/extends.isle.

(defrw* extends
  ;; ISLE: (rule (simplify (uextend ty (uextend _intermediate_ty x))) (uextend ty x))
  ((uextend ?ty (uextend ?t0 ?x))
   (uextend ?ty ?x))

  ;; ISLE: (rule (simplify (sextend ty (sextend _intermediate_ty x))) (sextend ty x))
  ((sextend ?ty (sextend ?t0 ?x))
   (sextend ?ty ?x))

  ;; ISLE: (rule (simplify (sextend ty (uextend _intermediate_ty x))) (uextend ty x))
  ((sextend ?ty (uextend ?t0 ?x))
   (uextend ?ty ?x))

  ;; ISLE: (rule (simplify (sextend ty x @ (icmp _ _ _ _))) (uextend ty x))
  ((sextend ?ty (icmp ?_0 ?_1 ?_2))
   (uextend ?ty (icmp ?_0 ?_1 ?_2)))

  ;; ISLE: (rule (simplify (band wide x @ (uextend _ (value_type narrow)) (iconst_u _ mask))) (if-let true
  ;; ISLE:     (let ((narrow_mask u64 (ty_mask narrow))) (u64_eq narrow_mask (u64_and mask narrow_mask))))
  ;; ISLE:     x)
  ((band (uextend ?t0 ?val1) (iconst ?t3 (?mask)))
   :eval
   (when-let* ((?ty2 (clif-type ?val1)))
     (let ((?narrow_mask (ty-mask ?ty2)))
       (when (u64-eq ?narrow_mask (u64-and ?mask ?narrow_mask)) (yield-rewrite (uextend ?t0 ?val1))))))

  ;; ISLE: (rule (simplify (band wide (sextend _ x @ (value_type narrow)) (iconst_u _ mask))) (if-let true
  ;; ISLE:     (u64_eq mask (ty_mask narrow))) (uextend wide x))
  ((band (sextend (?t0) ?x) (iconst (?t2) (?mask)))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (u64-eq ?mask (ty-mask ?ty1)) (yield-rewrite (uextend (?t0) ?x)))))

  ;; ISLE: (rule (simplify (slt ty (uextend $I64 x @ (value_type $I32)) (all_zero _))) (subsume (all_zero
  ;; ISLE:     ty)))
  ((icmp slt (uextend i64 ?x) (?op2 ?t1 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eq ?ty0 'i32) (member ?op2 '(iconst vconst))) (yield-rewrite (iconst i8 0)))))
  ((icmp slt (uextend i64 ?x) (?op3 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eq ?ty0 'i32) (member ?op3 '(f16const f32const f64const f128const)))
       (yield-rewrite (iconst i8 0)))))

  ;; ISLE: (rule (simplify (sge ty (uextend $I64 x @ (value_type $I32)) (all_zero _))) (subsume (iconst_u
  ;; ISLE:     ty 1)))
  ((icmp sge (uextend i64 ?x) (?op2 ?t1 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eq ?ty0 'i32) (member ?op2 '(iconst vconst)) (u64-lt-eq 1 (ty-umax 'i8)))
       (yield-rewrite (iconst i8 1)))))
  ((icmp sge (uextend i64 ?x) (?op3 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eq ?ty0 'i32) (member ?op3 '(f16const f32const f64const f128const)) (u64-lt-eq 1 (ty-umax 'i8)))
       (yield-rewrite (iconst i8 1)))))

  ;; ISLE: (rule (simplify (eq _ (sextend _ x @ (value_type ty)) (all_zero _))) (eq ty x (all_zero ty)))
  ((icmp eq (sextend ?t0 ?x) (?op3 ?t2 0))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (member ?op3 '(iconst vconst))
       (block c0
         (when-let* ((?x4 (match-ty-vector ?ty1)))
           (yield-rewrite (icmp eq ?x (vconst (?x4) 0)))
           (return-from c0))
         (when (eq ?ty1 'f128) (yield-rewrite (icmp eq ?x (f128const 0))) (return-from c0))
         (when (eq ?ty1 'f64) (yield-rewrite (icmp eq ?x (f64const 0))) (return-from c0))
         (when (eq ?ty1 'f32) (yield-rewrite (icmp eq ?x (f32const 0))) (return-from c0))
         (when (eq ?ty1 'f16) (yield-rewrite (icmp eq ?x (f16const 0))) (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty1)))
           (block c6
             (when (eq ?x5 'i128)
               (yield-rewrite (icmp eq ?x (uextend i128 (iconst i64 0))))
               (return-from c6))
             (when-let* ((?x6 (match-fits-in-64 ?x5))) (yield-rewrite (icmp eq ?x (iconst (?x6) 0))))))))))
  ((icmp eq (sextend ?t0 ?x) (?op7 0))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (member ?op7 '(f16const f32const f64const f128const))
       (block c10
         (when-let* ((?x9 (match-ty-vector ?ty1)))
           (yield-rewrite (icmp eq ?x (vconst (?x9) 0)))
           (return-from c10))
         (when (eq ?ty1 'f128) (yield-rewrite (icmp eq ?x (f128const 0))) (return-from c10))
         (when (eq ?ty1 'f64) (yield-rewrite (icmp eq ?x (f64const 0))) (return-from c10))
         (when (eq ?ty1 'f32) (yield-rewrite (icmp eq ?x (f32const 0))) (return-from c10))
         (when (eq ?ty1 'f16) (yield-rewrite (icmp eq ?x (f16const 0))) (return-from c10))
         (when-let* ((?x10 (match-ty-int ?ty1)))
           (block c16
             (when (eq ?x10 'i128)
               (yield-rewrite (icmp eq ?x (uextend i128 (iconst i64 0))))
               (return-from c16))
             (when-let* ((?x11 (match-fits-in-64 ?x10)))
               (yield-rewrite (icmp eq ?x (iconst (?x11) 0))))))))))

  ;; ISLE: (rule (simplify (ne _ (sextend _ x @ (value_type ty)) (all_zero _))) (ne ty x (all_zero ty)))
  ((icmp ne (sextend ?t0 ?x) (?op3 ?t2 0))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (member ?op3 '(iconst vconst))
       (block c0
         (when-let* ((?x4 (match-ty-vector ?ty1)))
           (yield-rewrite (icmp ne ?x (vconst (?x4) 0)))
           (return-from c0))
         (when (eq ?ty1 'f128) (yield-rewrite (icmp ne ?x (f128const 0))) (return-from c0))
         (when (eq ?ty1 'f64) (yield-rewrite (icmp ne ?x (f64const 0))) (return-from c0))
         (when (eq ?ty1 'f32) (yield-rewrite (icmp ne ?x (f32const 0))) (return-from c0))
         (when (eq ?ty1 'f16) (yield-rewrite (icmp ne ?x (f16const 0))) (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty1)))
           (block c6
             (when (eq ?x5 'i128)
               (yield-rewrite (icmp ne ?x (uextend i128 (iconst i64 0))))
               (return-from c6))
             (when-let* ((?x6 (match-fits-in-64 ?x5))) (yield-rewrite (icmp ne ?x (iconst (?x6) 0))))))))))
  ((icmp ne (sextend ?t0 ?x) (?op7 0))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (member ?op7 '(f16const f32const f64const f128const))
       (block c10
         (when-let* ((?x9 (match-ty-vector ?ty1)))
           (yield-rewrite (icmp ne ?x (vconst (?x9) 0)))
           (return-from c10))
         (when (eq ?ty1 'f128) (yield-rewrite (icmp ne ?x (f128const 0))) (return-from c10))
         (when (eq ?ty1 'f64) (yield-rewrite (icmp ne ?x (f64const 0))) (return-from c10))
         (when (eq ?ty1 'f32) (yield-rewrite (icmp ne ?x (f32const 0))) (return-from c10))
         (when (eq ?ty1 'f16) (yield-rewrite (icmp ne ?x (f16const 0))) (return-from c10))
         (when-let* ((?x10 (match-ty-int ?ty1)))
           (block c16
             (when (eq ?x10 'i128)
               (yield-rewrite (icmp ne ?x (uextend i128 (iconst i64 0))))
               (return-from c16))
             (when-let* ((?x11 (match-fits-in-64 ?x10)))
               (yield-rewrite (icmp ne ?x (iconst (?x11) 0))))))))))

  ;; ISLE: (rule (simplify (icmp _ cc (sextend _ x @ (value_type ty)) (all_zero _))) (if (signed_cond_code
  ;; ISLE:     cc)) (icmp ty cc x (all_zero ty)))
  ((icmp (?cc) (sextend ?t0 ?x) (?op3 ?t2 0))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (member ?op3 '(iconst vconst))
       (when-let* ((?r4 (signed-cond-code ?cc)))
         (block c0
           (when-let* ((?x5 (match-ty-vector ?ty1)))
             (yield-rewrite (icmp (?cc) ?x (vconst (?x5) 0)))
             (return-from c0))
           (when (eq ?ty1 'f128) (yield-rewrite (icmp (?cc) ?x (f128const 0))) (return-from c0))
           (when (eq ?ty1 'f64) (yield-rewrite (icmp (?cc) ?x (f64const 0))) (return-from c0))
           (when (eq ?ty1 'f32) (yield-rewrite (icmp (?cc) ?x (f32const 0))) (return-from c0))
           (when (eq ?ty1 'f16) (yield-rewrite (icmp (?cc) ?x (f16const 0))) (return-from c0))
           (when-let* ((?x6 (match-ty-int ?ty1)))
             (block c1
               (when (eq ?x6 'i128)
                 (yield-rewrite (icmp (?cc) ?x (uextend i128 (iconst i64 0))))
                 (return-from c1))
               (when-let* ((?x7 (match-fits-in-64 ?x6)))
                 (yield-rewrite (icmp (?cc) ?x (iconst (?x7) 0)))))))))))
  ((icmp (?cc) (sextend ?t0 ?x) (?op8 0))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (member ?op8 '(f16const f32const f64const f128const))
       (when-let* ((?r10 (signed-cond-code ?cc)))
         (block c3
           (when-let* ((?x11 (match-ty-vector ?ty1)))
             (yield-rewrite (icmp (?cc) ?x (vconst (?x11) 0)))
             (return-from c3))
           (when (eq ?ty1 'f128) (yield-rewrite (icmp (?cc) ?x (f128const 0))) (return-from c3))
           (when (eq ?ty1 'f64) (yield-rewrite (icmp (?cc) ?x (f64const 0))) (return-from c3))
           (when (eq ?ty1 'f32) (yield-rewrite (icmp (?cc) ?x (f32const 0))) (return-from c3))
           (when (eq ?ty1 'f16) (yield-rewrite (icmp (?cc) ?x (f16const 0))) (return-from c3))
           (when-let* ((?x12 (match-ty-int ?ty1)))
             (block c4
               (when (eq ?x12 'i128)
                 (yield-rewrite (icmp (?cc) ?x (uextend i128 (iconst i64 0))))
                 (return-from c4))
               (when-let* ((?x13 (match-fits-in-64 ?x12)))
                 (yield-rewrite (icmp (?cc) ?x (iconst (?x13) 0)))))))))))

  ;; ISLE: (rule (simplify (ireduce ty (sextend _ x @ (value_type ty)))) (subsume x))
  ((ireduce (?ty) (sextend ?t0 ?x))
   :eval
   (when-let* ((?ty1 (clif-type ?x))) (when (eql ?ty1 ?ty) (yield-rewrite ?x))))

  ;; ISLE: (rule (simplify (ireduce ty (uextend _ x @ (value_type ty)))) (subsume x))
  ((ireduce (?ty) (uextend ?t0 ?x))
   :eval
   (when-let* ((?ty1 (clif-type ?x))) (when (eql ?ty1 ?ty) (yield-rewrite ?x))))

  ;; ISLE: (rule (simplify (ireduce (ty_int ty_final) (sextend _ inner @ (value_type ty_initial)))) (if-let
  ;; ISLE:     true (u64_lt (ty_bits_u64 ty_final) (ty_bits_u64 ty_initial))) (ireduce ty_final inner))
  ((ireduce (?k0) (sextend ?t2 ?inner))
   :eval
   (when-let* ((?x1 (match-ty-int ?k0))
               (?ty3 (clif-type ?inner)))
     (when (u64-lt (ty-bits-u64 ?x1) (ty-bits-u64 ?ty3)) (yield-rewrite (ireduce (?x1) ?inner)))))

  ;; ISLE: (rule (simplify (ireduce (ty_int ty_final) (uextend _ inner @ (value_type ty_initial)))) (if-let
  ;; ISLE:     true (u64_lt (ty_bits_u64 ty_final) (ty_bits_u64 ty_initial))) (ireduce ty_final inner))
  ((ireduce (?k0) (uextend ?t2 ?inner))
   :eval
   (when-let* ((?x1 (match-ty-int ?k0))
               (?ty3 (clif-type ?inner)))
     (when (u64-lt (ty-bits-u64 ?x1) (ty-bits-u64 ?ty3)) (yield-rewrite (ireduce (?x1) ?inner)))))

  ;; ISLE: (rule (simplify (ireduce (ty_int ty_final) (sextend _ inner @ (value_type ty_initial)))) (if-let
  ;; ISLE:     true (u64_lt (ty_bits_u64 ty_initial) (ty_bits_u64 ty_final))) (sextend ty_final inner))
  ((ireduce (?k0) (sextend ?t2 ?inner))
   :eval
   (when-let* ((?x1 (match-ty-int ?k0))
               (?ty3 (clif-type ?inner)))
     (when (u64-lt (ty-bits-u64 ?ty3) (ty-bits-u64 ?x1)) (yield-rewrite (sextend (?x1) ?inner)))))

  ;; ISLE: (rule (simplify (ireduce (ty_int ty_final) (uextend _ inner @ (value_type ty_initial)))) (if-let
  ;; ISLE:     true (u64_lt (ty_bits_u64 ty_initial) (ty_bits_u64 ty_final))) (uextend ty_final inner))
  ((ireduce (?k0) (uextend ?t2 ?inner))
   :eval
   (when-let* ((?x1 (match-ty-int ?k0))
               (?ty3 (clif-type ?inner)))
     (when (u64-lt (ty-bits-u64 ?ty3) (ty-bits-u64 ?x1)) (yield-rewrite (uextend (?x1) ?inner)))))

  ;; ISLE: (rule (simplify (band bigty (uextend _ x @ (value_type smallty)) (uextend _ y @ (value_type
  ;; ISLE:     smallty)))) (uextend bigty (band smallty x y)))
  ((band (uextend (?t0) ?x) (uextend (?t2) ?y))
   :eval
   (when-let* ((?ty1 (clif-type ?x))
               (?ty3 (clif-type ?y)))
     (when (eql ?ty3 ?ty1) (yield-rewrite (uextend (?t0) (band ?x ?y))))))

  ;; ISLE: (rule (simplify (bor bigty (uextend _ x @ (value_type smallty)) (uextend _ y @ (value_type
  ;; ISLE:     smallty)))) (uextend bigty (bor smallty x y)))
  ((bor (uextend (?t0) ?x) (uextend (?t2) ?y))
   :eval
   (when-let* ((?ty1 (clif-type ?x))
               (?ty3 (clif-type ?y)))
     (when (eql ?ty3 ?ty1) (yield-rewrite (uextend (?t0) (bor ?x ?y))))))

  ;; ISLE: (rule (simplify (bxor bigty (uextend _ x @ (value_type smallty)) (uextend _ y @ (value_type
  ;; ISLE:     smallty)))) (uextend bigty (bxor smallty x y)))
  ((bxor (uextend (?t0) ?x) (uextend (?t2) ?y))
   :eval
   (when-let* ((?ty1 (clif-type ?x))
               (?ty3 (clif-type ?y)))
     (when (eql ?ty3 ?ty1) (yield-rewrite (uextend (?t0) (bxor ?x ?y))))))

  ;; ISLE: (rule (simplify (ireduce ty (ineg _ x))) (ineg ty (ireduce ty x)))
  ((ireduce ?ty (ineg ?x))
   (ineg (ireduce ?ty ?x)))

  ;; ISLE: (rule (simplify (ireduce ty (bnot _ x))) (bnot ty (ireduce ty x)))
  ((ireduce ?ty (bnot ?x))
   (bnot (ireduce ?ty ?x)))

  ;; ISLE: (rule (simplify (ireduce ty (iadd _ x y))) (iadd ty (ireduce ty x) (ireduce ty y)))
  ((ireduce ?ty (iadd ?x ?y))
   (iadd (ireduce ?ty ?x) (ireduce ?ty ?y)))

  ;; ISLE: (rule (simplify (ireduce ty (isub _ x y))) (isub ty (ireduce ty x) (ireduce ty y)))
  ((ireduce ?ty (isub ?x ?y))
   (isub (ireduce ?ty ?x) (ireduce ?ty ?y)))

  ;; ISLE: (rule (simplify (ireduce ty (imul _ x y))) (imul ty (ireduce ty x) (ireduce ty y)))
  ((ireduce ?ty (imul ?x ?y))
   (imul (ireduce ?ty ?x) (ireduce ?ty ?y)))

  ;; ISLE: (rule (simplify (ireduce ty (bor _ x y))) (bor ty (ireduce ty x) (ireduce ty y)))
  ((ireduce ?ty (bor ?x ?y))
   (bor (ireduce ?ty ?x) (ireduce ?ty ?y)))

  ;; ISLE: (rule (simplify (ireduce ty (bxor _ x y))) (bxor ty (ireduce ty x) (ireduce ty y)))
  ((ireduce ?ty (bxor ?x ?y))
   (bxor (ireduce ?ty ?x) (ireduce ?ty ?y)))

  ;; ISLE: (rule (simplify (ireduce ty (band _ x y))) (band ty (ireduce ty x) (ireduce ty y)))
  ((ireduce ?ty (band ?x ?y))
   (band (ireduce ?ty ?x) (ireduce ?ty ?y)))

  ;; ISLE: (rule (simplify (iconcat $I128 x (all_zero _))) (uextend $I128 x))
  ((iconcat ?x (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?ty2 (ty-double-width ?t0)))
       (when (eq ?ty2 'i128) (yield-rewrite (uextend i128 ?x))))))
  ((iconcat ?x (?op3 0))
   :eval
   (when (member ?op3 '(f16const f32const f64const f128const))
     (let ((?ty4 (fixed-clif-type ?op3)))
       (when-let* ((?ty5 (ty-double-width ?ty4)))
         (when (eq ?ty5 'i128) (yield-rewrite (uextend i128 ?x)))))))

  ;; ISLE: (rule (simplify (iconcat $I128 x (sshr _ x (iconst_u _ 63)))) (sextend $I128 x))
  ((iconcat ?x (sshr ?x (iconst ?t0 63)))
   :eval
   (when-let* ((?ty1 (clif-type ?x))
               (?ty2 (ty-double-width ?ty1)))
     (when (eq ?ty2 'i128) (yield-rewrite (sextend i128 ?x)))))

  ;; ISLE: (rule (simplify (ireduce ty (ireduce cty x))) (ireduce ty x))
  ((ireduce ?ty (ireduce ?cty ?x))
   (ireduce ?ty ?x))

  ;; ISLE: (rule (simplify (ult ty (uextend cty x @ (value_type ty1)) (uextend cty y @ (value_type ty1))))
  ;; ISLE:     (ult ty x y))
  ((icmp ult (uextend (?cty) ?x) (uextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp ult ?x ?y)))))))

  ;; ISLE: (rule (simplify (eq ty (uextend ty1 x @ (value_type cty)) (iconst_u ty1 0))) (eq ty x (iconst_u
  ;; ISLE:     cty 0)))
  ((icmp eq (uextend (?ty1) ?x) (iconst (?ty11) 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?ty11 ?ty1)
       (block c0
         (when-let* ((?x3 (match-ty-vec128 ?ty0)))
           (when-let* ((?x4 (match-ty-int (lane-type ?x3))))
             (yield-rewrite (icmp eq ?x (splat (?x3) (iconst (?x4) 0)))))
           (return-from c0))
         (when (eq ?ty0 'i128)
           (yield-rewrite (icmp eq ?x (uextend i128 (iconst i64 0))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0))
                     (?x6 (match-fits-in-64 ?x5)))
           (yield-rewrite (icmp eq ?x (iconst (?x6) 0))))))))

  ;; ISLE: (rule (simplify (eq ty (uextend cty x @ (value_type ty1)) (uextend cty y @ (value_type ty1))))
  ;; ISLE:     (eq ty x y))
  ((icmp eq (uextend (?cty) ?x) (uextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))))

  ;; ISLE: (rule (simplify (eq ty (sextend cty x @ (value_type ty1)) (sextend cty y @ (value_type ty1))))
  ;; ISLE:     (eq ty x y))
  ((icmp eq (sextend (?cty) ?x) (sextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))))

  ;; ISLE: (rule (simplify (slt ty (sextend cty x @ (value_type ty1)) (sextend cty y @ (value_type ty1))))
  ;; ISLE:     (slt ty x y))
  ((icmp slt (sextend (?cty) ?x) (sextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp slt ?x ?y)))))))

  ;; ISLE: (rule (simplify (ne ty (sextend cty x @ (value_type ty1)) (sextend cty y @ (value_type ty1))))
  ;; ISLE:     (ne ty x y))
  ((icmp ne (sextend (?cty) ?x) (sextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp ne ?x ?y)))))))

  ;; ISLE: (rule (simplify (ne ty (uextend cty x @ (value_type ty1)) (uextend cty y @ (value_type ty1))))
  ;; ISLE:     (ne ty x y))
  ((icmp ne (uextend (?cty) ?x) (uextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp ne ?x ?y)))))))

  ;; ISLE: (rule (simplify (sge ty (sextend cty x @ (value_type ty1)) (sextend cty y @ (value_type ty1))))
  ;; ISLE:     (sge ty x y))
  ((icmp sge (sextend (?cty) ?x) (sextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp sge ?x ?y)))))))

  ;; ISLE: (rule (simplify (sle ty (sextend cty x @ (value_type ty1)) (sextend cty y @ (value_type ty1))))
  ;; ISLE:     (sge ty y x))
  ((icmp sle (sextend (?cty) ?x) (sextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp sge ?y ?x)))))))

  ;; ISLE: (rule (simplify (sge ty (uextend cty x @ (value_type ty1)) (uextend cty y @ (value_type ty1))))
  ;; ISLE:     (uge ty x y))
  ((icmp sge (uextend (?cty) ?x) (uextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp uge ?x ?y)))))))

  ;; ISLE: (rule (simplify (sgt ty (uextend cty x @ (value_type ty1)) (uextend cty y @ (value_type ty1))))
  ;; ISLE:     (ugt ty x y))
  ((icmp sgt (uextend (?cty) ?x) (uextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp ugt ?x ?y)))))))

  ;; ISLE: (rule (simplify (sle ty (uextend cty x @ (value_type ty1)) (uextend cty y @ (value_type ty1))))
  ;; ISLE:     (ule ty x y))
  ((icmp sle (uextend (?cty) ?x) (uextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp ule ?x ?y)))))))

  ;; ISLE: (rule (simplify (slt ty (uextend cty x @ (value_type ty1)) (uextend cty y @ (value_type ty1))))
  ;; ISLE:     (ult ty x y))
  ((icmp slt (uextend (?cty) ?x) (uextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp ult ?x ?y)))))))

  ;; ISLE: (rule (simplify (uge ty (sextend cty x @ (value_type ty1)) (sextend cty y @ (value_type ty1))))
  ;; ISLE:     (uge ty x y))
  ((icmp uge (sextend (?cty) ?x) (sextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp uge ?x ?y)))))))

  ;; ISLE: (rule (simplify (ugt ty (sextend cty x @ (value_type ty1)) (sextend cty y @ (value_type ty1))))
  ;; ISLE:     (ugt ty x y))
  ((icmp ugt (sextend (?cty) ?x) (sextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp ugt ?x ?y)))))))

  ;; ISLE: (rule (simplify (ule ty (sextend cty x @ (value_type ty1)) (sextend cty y @ (value_type ty1))))
  ;; ISLE:     (ule ty x y))
  ((icmp ule (sextend (?cty) ?x) (sextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp ule ?x ?y)))))))

  ;; ISLE: (rule (simplify (ult ty (sextend cty x @ (value_type ty1)) (sextend cty y @ (value_type ty1))))
  ;; ISLE:     (ult ty x y))
  ((icmp ult (sextend (?cty) ?x) (sextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp ult ?x ?y)))))))

  ;; ISLE: (rule (simplify (uge ty (uextend cty x @ (value_type ty1)) (uextend cty y @ (value_type ty1))))
  ;; ISLE:     (uge ty x y))
  ((icmp uge (uextend (?cty) ?x) (uextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp uge ?x ?y)))))))

  ;; ISLE: (rule (simplify (ule ty (uextend cty x @ (value_type ty1)) (uextend cty y @ (value_type ty1))))
  ;; ISLE:     (ule ty x y))
  ((icmp ule (uextend (?cty) ?x) (uextend (?cty1) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (clif-type ?y))) (when (eql ?ty2 ?ty0) (yield-rewrite (icmp ule ?x ?y))))))))


;;;; Translated from Cranelift's cranelift/codegen/src/opts/icmp.isle.

(defrw* icmp
  ;; ISLE: (rule (simplify (eq ty x x)) (subsume (cmp_true ty)))
  ((icmp eq ?x ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (ne ty x x)) (subsume (all_zero ty)))
  ((icmp ne ?x ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (ugt ty x x)) (subsume (all_zero ty)))
  ((icmp ugt ?x ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (uge ty x x)) (subsume (cmp_true ty)))
  ((icmp uge ?x ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (sgt ty x x)) (subsume (all_zero ty)))
  ((icmp sgt ?x ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (sge ty x x)) (subsume (cmp_true ty)))
  ((icmp sge ?x ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (ult ty x x)) (subsume (all_zero ty)))
  ((icmp ult ?x ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (ule ty x x)) (subsume (cmp_true ty)))
  ((icmp ule ?x ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (slt ty x x)) (subsume (all_zero ty)))
  ((icmp slt ?x ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (sle ty x x)) (subsume (cmp_true ty)))
  ((icmp sle ?x ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (eq ty (iadd _ a k) (iadd _ b k))) (subsume (eq ty a b)))
  ((icmp eq (iadd ?a ?k) (iadd ?b ?k))
   (icmp eq ?a ?b))

  ;; ISLE: (rule (simplify (eq ty (iadd _ a k) (iadd _ k b))) (subsume (eq ty a b)))
  ((icmp eq (iadd ?a ?k) (iadd ?k ?b))
   (icmp eq ?a ?b))

  ;; ISLE: (rule (simplify (eq ty (iadd _ k a) (iadd _ b k))) (subsume (eq ty a b)))
  ((icmp eq (iadd ?k ?a) (iadd ?b ?k))
   (icmp eq ?a ?b))

  ;; ISLE: (rule (simplify (eq ty (iadd _ k a) (iadd _ k b))) (subsume (eq ty a b)))
  ((icmp eq (iadd ?k ?a) (iadd ?k ?b))
   (icmp eq ?a ?b))

  ;; ISLE: (rule (simplify (ne ty (iadd _ a k) (iadd _ b k))) (subsume (ne ty a b)))
  ((icmp ne (iadd ?a ?k) (iadd ?b ?k))
   (icmp ne ?a ?b))

  ;; ISLE: (rule (simplify (ne ty (iadd _ a k) (iadd _ k b))) (subsume (ne ty a b)))
  ((icmp ne (iadd ?a ?k) (iadd ?k ?b))
   (icmp ne ?a ?b))

  ;; ISLE: (rule (simplify (ne ty (iadd _ k a) (iadd _ b k))) (subsume (ne ty a b)))
  ((icmp ne (iadd ?k ?a) (iadd ?b ?k))
   (icmp ne ?a ?b))

  ;; ISLE: (rule (simplify (ne ty (iadd _ k a) (iadd _ k b))) (subsume (ne ty a b)))
  ((icmp ne (iadd ?k ?a) (iadd ?k ?b))
   (icmp ne ?a ?b))

  ;; ISLE: (rule (simplify (eq ty1 (isub ty2 a b) (isub ty3 c d))) (eq ty1 (iadd ty2 a d) (iadd ty3 c b)))
  ((icmp eq (isub ?a ?b) (isub ?c ?d))
   (icmp eq (iadd ?a ?d) (iadd ?c ?b)))

  ;; ISLE: (rule (simplify (ne ty1 (isub ty2 a b) (isub ty3 c d))) (ne ty1 (iadd ty2 a d) (iadd ty3 c b)))
  ((icmp ne (isub ?a ?b) (isub ?c ?d))
   (icmp ne (iadd ?a ?d) (iadd ?c ?b)))

  ;; ISLE: (rule (simplify (ne ty (uextend_maybe _ inner @ (icmp ty _ _ _)) (all_zero _))) (subsume inner))
  ((icmp ne (uextend (?t0) (icmp ?_1 ?_2 ?_3)) (?op7 ?t6 0))
   :eval
   (when-let* ((?ty4 (clif-type ?_2))
               (?ty5 (ty-as-truthy ?ty4)))
     (when (member ?op7 '(iconst vconst))
       (when-let* ((?ty8 (ty-as-truthy ?t0)))
         (when (eql ?ty8 ?ty5) (yield-rewrite (icmp ?_1 ?_2 ?_3)))))))
  ((icmp ne (uextend (?t0) (icmp ?_1 ?_2 ?_3)) (?op9 0))
   :eval
   (when-let* ((?ty4 (clif-type ?_2))
               (?ty5 (ty-as-truthy ?ty4)))
     (when (member ?op9 '(f16const f32const f64const f128const))
       (when-let* ((?ty11 (ty-as-truthy ?t0)))
         (when (eql ?ty11 ?ty5) (yield-rewrite (icmp ?_1 ?_2 ?_3)))))))
  ((icmp ne (icmp ?_12 ?_13 ?_14) (?op18 ?t17 0))
   :eval
   (when-let* ((?ty15 (clif-type ?_13))
               (?ty16 (ty-as-truthy ?ty15)))
     (when (member ?op18 '(iconst vconst))
       (when-let* ((?ty19 (ty-as-truthy ?ty16)))
         (when (eql ?ty19 ?ty16) (yield-rewrite (icmp ?_12 ?_13 ?_14)))))))
  ((icmp ne (icmp ?_12 ?_13 ?_14) (?op20 0))
   :eval
   (when-let* ((?ty15 (clif-type ?_13))
               (?ty16 (ty-as-truthy ?ty15)))
     (when (member ?op20 '(f16const f32const f64const f128const))
       (when-let* ((?ty22 (ty-as-truthy ?ty16)))
         (when (eql ?ty22 ?ty16) (yield-rewrite (icmp ?_12 ?_13 ?_14)))))))

  ;; ISLE: (rule (simplify (ne ty (uextend_maybe _ inner @ (fcmp ty _ _ _)) (all_zero _))) (subsume inner))
  ((icmp ne (uextend (?t0) (fcmp ?_1 ?_2 ?_3)) (?op7 ?t6 0))
   :eval
   (when-let* ((?ty4 (clif-type ?_2))
               (?ty5 (ty-as-truthy ?ty4)))
     (when (member ?op7 '(iconst vconst))
       (when-let* ((?ty8 (ty-as-truthy ?t0)))
         (when (eql ?ty8 ?ty5) (yield-rewrite (fcmp ?_1 ?_2 ?_3)))))))
  ((icmp ne (uextend (?t0) (fcmp ?_1 ?_2 ?_3)) (?op9 0))
   :eval
   (when-let* ((?ty4 (clif-type ?_2))
               (?ty5 (ty-as-truthy ?ty4)))
     (when (member ?op9 '(f16const f32const f64const f128const))
       (when-let* ((?ty11 (ty-as-truthy ?t0)))
         (when (eql ?ty11 ?ty5) (yield-rewrite (fcmp ?_1 ?_2 ?_3)))))))
  ((icmp ne (fcmp ?_12 ?_13 ?_14) (?op18 ?t17 0))
   :eval
   (when-let* ((?ty15 (clif-type ?_13))
               (?ty16 (ty-as-truthy ?ty15)))
     (when (member ?op18 '(iconst vconst))
       (when-let* ((?ty19 (ty-as-truthy ?ty16)))
         (when (eql ?ty19 ?ty16) (yield-rewrite (fcmp ?_12 ?_13 ?_14)))))))
  ((icmp ne (fcmp ?_12 ?_13 ?_14) (?op20 0))
   :eval
   (when-let* ((?ty15 (clif-type ?_13))
               (?ty16 (ty-as-truthy ?ty15)))
     (when (member ?op20 '(f16const f32const f64const f128const))
       (when-let* ((?ty22 (ty-as-truthy ?ty16)))
         (when (eql ?ty22 ?ty16) (yield-rewrite (fcmp ?_12 ?_13 ?_14)))))))

  ;; ISLE: (rule (simplify (eq ty (uextend_maybe _ (icmp ty cc x y)) (all_zero _))) (subsume (icmp ty
  ;; ISLE:     (intcc_complement cc) x y)))
  ((icmp eq (uextend (?t0) (icmp (?cc) ?x ?y)) (?op4 ?t3 0))
   :eval
   (when-let* ((?ty1 (clif-type ?x))
               (?ty2 (ty-as-truthy ?ty1)))
     (when (member ?op4 '(iconst vconst))
       (when-let* ((?ty5 (ty-as-truthy ?t0)))
         (when (eql ?ty5 ?ty2)
           (let ((?v6 (intcc-complement ?cc))) (yield-rewrite (icmp (?v6) ?x ?y))))))))
  ((icmp eq (uextend (?t0) (icmp (?cc) ?x ?y)) (?op7 0))
   :eval
   (when-let* ((?ty1 (clif-type ?x))
               (?ty2 (ty-as-truthy ?ty1)))
     (when (member ?op7 '(f16const f32const f64const f128const))
       (when-let* ((?ty9 (ty-as-truthy ?t0)))
         (when (eql ?ty9 ?ty2)
           (let ((?v10 (intcc-complement ?cc))) (yield-rewrite (icmp (?v10) ?x ?y))))))))
  ((icmp eq (icmp (?cc) ?x ?y) (?op14 ?t13 0))
   :eval
   (when-let* ((?ty11 (clif-type ?x))
               (?ty12 (ty-as-truthy ?ty11)))
     (when (member ?op14 '(iconst vconst))
       (when-let* ((?ty15 (ty-as-truthy ?ty12)))
         (when (eql ?ty15 ?ty12)
           (let ((?v16 (intcc-complement ?cc))) (yield-rewrite (icmp (?v16) ?x ?y))))))))
  ((icmp eq (icmp (?cc) ?x ?y) (?op17 0))
   :eval
   (when-let* ((?ty11 (clif-type ?x))
               (?ty12 (ty-as-truthy ?ty11)))
     (when (member ?op17 '(f16const f32const f64const f128const))
       (when-let* ((?ty19 (ty-as-truthy ?ty12)))
         (when (eql ?ty19 ?ty12)
           (let ((?v20 (intcc-complement ?cc))) (yield-rewrite (icmp (?v20) ?x ?y))))))))

  ;; ISLE: (rule (simplify (ne ty (uextend_maybe _ (icmp ty cc x y)) (iconst_u _ 1))) (subsume (icmp ty
  ;; ISLE:     (intcc_complement cc) x y)))
  ((icmp ne (uextend (?t0) (icmp (?cc) ?x ?y)) (iconst ?t3 1))
   :eval
   (when-let* ((?ty1 (clif-type ?x))
               (?ty2 (ty-as-truthy ?ty1))
               (?ty4 (ty-as-truthy ?t0)))
     (when (eql ?ty4 ?ty2) (let ((?v5 (intcc-complement ?cc))) (yield-rewrite (icmp (?v5) ?x ?y))))))
  ((icmp ne (icmp (?cc) ?x ?y) (iconst ?t8 1))
   :eval
   (when-let* ((?ty6 (clif-type ?x))
               (?ty7 (ty-as-truthy ?ty6))
               (?ty9 (ty-as-truthy ?ty7)))
     (when (eql ?ty9 ?ty7) (let ((?v10 (intcc-complement ?cc))) (yield-rewrite (icmp (?v10) ?x ?y))))))

  ;; ISLE: (rule (simplify (eq ty (uextend_maybe _ inner @ (icmp _ _ _ _)) (iconst_u _ 1))) (subsume
  ;; ISLE:     inner))
  ((icmp eq (uextend (?t0) (icmp ?_1 ?_2 ?_3)) (iconst (?t4) 1))
   (icmp ?_1 ?_2 ?_3))
  ((icmp eq (icmp ?_6 ?_7 ?_8) (iconst (?t11) 1))
   (icmp ?_6 ?_7 ?_8))

  ;; ISLE: (rule (simplify (select ty (uextend _ c @ (icmp _ _ _ _)) x y)) (select ty c x y))
  ((select (uextend ?t0 (icmp ?_1 ?_2 ?_3)) ?x ?y)
   (select (icmp ?_1 ?_2 ?_3) ?x ?y))

  ;; ISLE: (rule (simplify (band (ty_int _) cmp @ (icmp _ _ _ _) (iconst_u _ 1))) cmp)
  ((band (icmp ?_0 ?_1 ?_2) (iconst (?t3) 1))
   :eval
   (when-let* ((?x4 (match-ty-int ?t3))) (yield-rewrite (icmp ?_0 ?_1 ?_2))))

  ;; ISLE: (rule (simplify (band (ty_int _) extend @ (uextend _ (icmp _ _ _ _)) (iconst_u _ 1))) extend)
  ((band (uextend (?t0) (icmp ?_1 ?_2 ?_3)) (iconst ?t4 1))
   :eval
   (when-let* ((?x5 (match-ty-int ?t0))) (yield-rewrite (uextend (?t0) (icmp ?_1 ?_2 ?_3)))))

  ;; ISLE: (rule (simplify (ult bty x zero @ (all_zero _))) (subsume (all_zero bty)))
  ((icmp ult ?x (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?ty2 (ty-as-truthy ?t0)))
       (block c0
         (when-let* ((?x3 (match-ty-vector ?ty2))) (yield-rewrite (vconst (?x3) 0)) (return-from c0))
         (when-let* ((?x4 (match-ty-int ?ty2))) (yield-rewrite (iconst (?x4) 0)))))))
  ((icmp ult ?x (?op5 0))
   :eval
   (when (member ?op5 '(f16const f32const f64const f128const))
     (let ((?ty6 (fixed-clif-type ?op5)))
       (when-let* ((?ty7 (ty-as-truthy ?ty6)))
         (block c2
           (when-let* ((?x8 (match-ty-vector ?ty7)))
             (yield-rewrite (vconst (?x8) 0))
             (return-from c2))
           (when-let* ((?x9 (match-ty-int ?ty7))) (yield-rewrite (iconst (?x9) 0))))))))

  ;; ISLE: (rule (simplify (ule (fits_in_64 (ty_int bty)) x zero @ (all_zero _))) (eq bty x zero))
  ((icmp ule ?x (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?ty2 (ty-as-truthy ?t0))
                 (?x3 (match-fits-in-64 ?ty2))
                 (?x4 (match-ty-int ?x3)))
       (yield-rewrite (icmp eq ?x (?op1 (?t0) 0))))))
  ((icmp ule ?x (?op5 0))
   :eval
   (when (member ?op5 '(f16const f32const f64const f128const))
     (let ((?ty6 (fixed-clif-type ?op5)))
       (when-let* ((?ty7 (ty-as-truthy ?ty6))
                   (?x8 (match-fits-in-64 ?ty7))
                   (?x9 (match-ty-int ?x8)))
         (yield-rewrite (icmp eq ?x (?op5 0)))))))

  ;; ISLE: (rule (simplify (ugt (fits_in_64 (ty_int bty)) x zero @ (all_zero _))) (ne bty x zero))
  ((icmp ugt ?x (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?ty2 (ty-as-truthy ?t0))
                 (?x3 (match-fits-in-64 ?ty2))
                 (?x4 (match-ty-int ?x3)))
       (yield-rewrite (icmp ne ?x (?op1 (?t0) 0))))))
  ((icmp ugt ?x (?op5 0))
   :eval
   (when (member ?op5 '(f16const f32const f64const f128const))
     (let ((?ty6 (fixed-clif-type ?op5)))
       (when-let* ((?ty7 (ty-as-truthy ?ty6))
                   (?x8 (match-fits-in-64 ?ty7))
                   (?x9 (match-ty-int ?x8)))
         (yield-rewrite (icmp ne ?x (?op5 0)))))))

  ;; ISLE: (rule (simplify (uge bty x zero @ (all_zero _))) (subsume (cmp_true bty)))
  ((icmp uge ?x (?op1 (?t0) 0))
   :eval
   (when (member ?op1 '(iconst vconst))
     (when-let* ((?ty2 (ty-as-truthy ?t0)))
       (block c0
         (when-let* ((?x3 (match-ty-vec128 ?ty2)))
           (let* ((?ty (lane-type ?x3))
                  (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                  (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (splat (?x3) (iconst (?ty) (?v4)))))))
           (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty2)))
           (when (u64-lt-eq 1 (ty-umax ?x5)) (yield-rewrite (iconst (?x5) 1))))))))
  ((icmp uge ?x (?op6 0))
   :eval
   (when (member ?op6 '(f16const f32const f64const f128const))
     (let ((?ty7 (fixed-clif-type ?op6)))
       (when-let* ((?ty8 (ty-as-truthy ?ty7)))
         (block c4
           (when-let* ((?x9 (match-ty-vec128 ?ty8)))
             (let* ((?ty (lane-type ?x9))
                    (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                    (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
               (when (i64-eq -1 ?c_reextended)
                 (let ((?v10 (imm64 ?c_masked))) (yield-rewrite (splat (?x9) (iconst (?ty) (?v10)))))))
             (return-from c4))
           (when-let* ((?x11 (match-ty-int ?ty8)))
             (when (u64-lt-eq 1 (ty-umax ?x11)) (yield-rewrite (iconst (?x11) 1)))))))))

  ;; ISLE: (rule (simplify (ult (fits_in_64 (ty_int bty)) x umax @ (iconst_u cty y))) (if-let true (u64_eq
  ;; ISLE:     y (ty_umax cty))) (ne bty x umax))
  ((icmp ult ?x (iconst (?cty) (?y)))
   :eval
   (when-let* ((?ty0 (ty-as-truthy ?cty))
               (?x1 (match-fits-in-64 ?ty0))
               (?x2 (match-ty-int ?x1)))
     (when (u64-eq ?y (ty-umax ?cty)) (yield-rewrite (icmp ne ?x (iconst (?cty) (?y)))))))

  ;; ISLE: (rule (simplify (ule (fits_in_64 (ty_int bty)) x umax @ (iconst_u cty y))) (if-let true (u64_eq
  ;; ISLE:     y (ty_umax cty))) (subsume (iconst_u bty 1)))
  ((icmp ule ?x (iconst (?cty) (?y)))
   :eval
   (when-let* ((?ty0 (ty-as-truthy ?cty))
               (?x1 (match-fits-in-64 ?ty0))
               (?x2 (match-ty-int ?x1)))
     (when (and (u64-eq ?y (ty-umax ?cty)) (u64-lt-eq 1 (ty-umax ?x2)))
       (yield-rewrite (iconst (?x2) 1)))))

  ;; ISLE: (rule (simplify (ugt (fits_in_64 (ty_int bty)) x umax @ (iconst_u cty y))) (if-let true (u64_eq
  ;; ISLE:     y (ty_umax cty))) (subsume (all_zero bty)))
  ((icmp ugt ?x (iconst (?cty) (?y)))
   :eval
   (when-let* ((?ty0 (ty-as-truthy ?cty))
               (?x1 (match-fits-in-64 ?ty0))
               (?x2 (match-ty-int ?x1)))
     (when (u64-eq ?y (ty-umax ?cty)) (yield-rewrite (iconst (?x2) 0)))))

  ;; ISLE: (rule (simplify (uge (fits_in_64 (ty_int bty)) x umax @ (iconst_u cty y))) (if-let true (u64_eq
  ;; ISLE:     y (ty_umax cty))) (eq bty x umax))
  ((icmp uge ?x (iconst (?cty) (?y)))
   :eval
   (when-let* ((?ty0 (ty-as-truthy ?cty))
               (?x1 (match-fits-in-64 ?ty0))
               (?x2 (match-ty-int ?x1)))
     (when (u64-eq ?y (ty-umax ?cty)) (yield-rewrite (icmp eq ?x (iconst (?cty) (?y)))))))

  ;; ISLE: (rule (simplify (slt (fits_in_64 (ty_int bty)) x smin @ (iconst_u cty y))) (if-let true (u64_eq
  ;; ISLE:     y (ty_smin cty))) (subsume (all_zero bty)))
  ((icmp slt ?x (iconst (?cty) (?y)))
   :eval
   (when-let* ((?ty0 (ty-as-truthy ?cty))
               (?x1 (match-fits-in-64 ?ty0))
               (?x2 (match-ty-int ?x1)))
     (when (u64-eq ?y (ty-smin ?cty)) (yield-rewrite (iconst (?x2) 0)))))

  ;; ISLE: (rule (simplify (sle (fits_in_64 (ty_int bty)) x smin @ (iconst_u cty y))) (if-let true (u64_eq
  ;; ISLE:     y (ty_smin cty))) (eq bty x smin))
  ((icmp sle ?x (iconst (?cty) (?y)))
   :eval
   (when-let* ((?ty0 (ty-as-truthy ?cty))
               (?x1 (match-fits-in-64 ?ty0))
               (?x2 (match-ty-int ?x1)))
     (when (u64-eq ?y (ty-smin ?cty)) (yield-rewrite (icmp eq ?x (iconst (?cty) (?y)))))))

  ;; ISLE: (rule (simplify (sgt (fits_in_64 (ty_int bty)) x smin @ (iconst_u cty y))) (if-let true (u64_eq
  ;; ISLE:     y (ty_smin cty))) (ne bty x smin))
  ((icmp sgt ?x (iconst (?cty) (?y)))
   :eval
   (when-let* ((?ty0 (ty-as-truthy ?cty))
               (?x1 (match-fits-in-64 ?ty0))
               (?x2 (match-ty-int ?x1)))
     (when (u64-eq ?y (ty-smin ?cty)) (yield-rewrite (icmp ne ?x (iconst (?cty) (?y)))))))

  ;; ISLE: (rule (simplify (sge (fits_in_64 (ty_int bty)) x smin @ (iconst_u cty y))) (if-let true (u64_eq
  ;; ISLE:     y (ty_smin cty))) (subsume (iconst_u bty 1)))
  ((icmp sge ?x (iconst (?cty) (?y)))
   :eval
   (when-let* ((?ty0 (ty-as-truthy ?cty))
               (?x1 (match-fits-in-64 ?ty0))
               (?x2 (match-ty-int ?x1)))
     (when (and (u64-eq ?y (ty-smin ?cty)) (u64-lt-eq 1 (ty-umax ?x2)))
       (yield-rewrite (iconst (?x2) 1)))))

  ;; ISLE: (rule (simplify (slt (fits_in_64 (ty_int bty)) x smax @ (iconst_u cty y))) (if-let true (u64_eq
  ;; ISLE:     y (ty_smax cty))) (ne bty x smax))
  ((icmp slt ?x (iconst (?cty) (?y)))
   :eval
   (when-let* ((?ty0 (ty-as-truthy ?cty))
               (?x1 (match-fits-in-64 ?ty0))
               (?x2 (match-ty-int ?x1)))
     (when (u64-eq ?y (ty-smax ?cty)) (yield-rewrite (icmp ne ?x (iconst (?cty) (?y)))))))

  ;; ISLE: (rule (simplify (sle (fits_in_64 (ty_int bty)) x smax @ (iconst_u cty y))) (if-let true (u64_eq
  ;; ISLE:     y (ty_smax cty))) (subsume (iconst_u bty 1)))
  ((icmp sle ?x (iconst (?cty) (?y)))
   :eval
   (when-let* ((?ty0 (ty-as-truthy ?cty))
               (?x1 (match-fits-in-64 ?ty0))
               (?x2 (match-ty-int ?x1)))
     (when (and (u64-eq ?y (ty-smax ?cty)) (u64-lt-eq 1 (ty-umax ?x2)))
       (yield-rewrite (iconst (?x2) 1)))))

  ;; ISLE: (rule (simplify (sgt (fits_in_64 (ty_int bty)) x smax @ (iconst_u cty y))) (if-let true (u64_eq
  ;; ISLE:     y (ty_smax cty))) (subsume (all_zero bty)))
  ((icmp sgt ?x (iconst (?cty) (?y)))
   :eval
   (when-let* ((?ty0 (ty-as-truthy ?cty))
               (?x1 (match-fits-in-64 ?ty0))
               (?x2 (match-ty-int ?x1)))
     (when (u64-eq ?y (ty-smax ?cty)) (yield-rewrite (iconst (?x2) 0)))))

  ;; ISLE: (rule (simplify (sge (fits_in_64 (ty_int bty)) x smax @ (iconst_u cty y))) (if-let true (u64_eq
  ;; ISLE:     y (ty_smax cty))) (eq bty x smax))
  ((icmp sge ?x (iconst (?cty) (?y)))
   :eval
   (when-let* ((?ty0 (ty-as-truthy ?cty))
               (?x1 (match-fits-in-64 ?ty0))
               (?x2 (match-ty-int ?x1)))
     (when (u64-eq ?y (ty-smax ?cty)) (yield-rewrite (icmp eq ?x (iconst (?cty) (?y)))))))

  ;; ISLE: (rule (simplify (band (fits_in_64 ty) (icmp ty cc1 x y) (icmp ty cc2 x y))) (if-let signed
  ;; ISLE:     (intcc_comparable cc1 cc2)) (compose_icmp ty (u64_and (decompose_intcc cc1) (decompose_intcc
  ;; ISLE:     cc2)) signed x y))
  ((band (icmp (?cc1) ?x ?y) (icmp (?cc2) ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1)
       (when-let* ((?x3 (match-fits-in-64 ?ty1)))
         (when (eql ?x3 ?ty1)
           (multiple-value-bind (?r4 ?ok5) (intcc-comparable ?cc1 ?cc2)
             (declare (ignorable ?r4 ?ok5))
             (when ?ok5
               (cond ((eql (u64-and (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 0)
                      (block c1
                        (when-let* ((?x6 (match-ty-vector ?ty1)))
                          (yield-rewrite (vconst (?x6) 0))
                          (return-from c1))
                        (when-let* ((?x7 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x7) 0)))))
                     ((eql (u64-and (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 1)
                      (yield-rewrite (icmp eq ?x ?y)))
                     ((and (eql (u64-and (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 2) (not ?r4))
                      (yield-rewrite (icmp ult ?x ?y)))
                     ((and (eql (u64-and (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 2) ?r4)
                      (yield-rewrite (icmp slt ?x ?y)))
                     ((and (eql (u64-and (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 3) (not ?r4))
                      (yield-rewrite (icmp ule ?x ?y)))
                     ((and (eql (u64-and (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 3) ?r4)
                      (yield-rewrite (icmp sle ?x ?y)))
                     ((and (eql (u64-and (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 4) (not ?r4))
                      (yield-rewrite (icmp ugt ?x ?y)))
                     ((and (eql (u64-and (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 4) ?r4)
                      (yield-rewrite (icmp sgt ?x ?y)))
                     ((and (eql (u64-and (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 5) (not ?r4))
                      (yield-rewrite (icmp uge ?x ?y)))
                     ((and (eql (u64-and (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 5) ?r4)
                      (yield-rewrite (icmp sge ?x ?y)))
                     ((eql (u64-and (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 6)
                      (yield-rewrite (icmp ne ?x ?y)))
                     ((eql (u64-and (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 7)
                      (when-let* ((?x8 (match-ty-int ?ty1)))
                        (when (u64-lt-eq 1 (ty-umax ?x8)) (yield-rewrite (iconst (?x8) 1)))))))))))))

  ;; ISLE: (rule (simplify (bor (fits_in_64 ty) (icmp ty cc1 x y) (icmp ty cc2 x y))) (if-let signed
  ;; ISLE:     (intcc_comparable cc1 cc2)) (compose_icmp ty (u64_or (decompose_intcc cc1) (decompose_intcc
  ;; ISLE:     cc2)) signed x y))
  ((bor (icmp (?cc1) ?x ?y) (icmp (?cc2) ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1)
       (when-let* ((?x3 (match-fits-in-64 ?ty1)))
         (when (eql ?x3 ?ty1)
           (multiple-value-bind (?r4 ?ok5) (intcc-comparable ?cc1 ?cc2)
             (declare (ignorable ?r4 ?ok5))
             (when ?ok5
               (cond ((eql (u64-or (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 0)
                      (block c1
                        (when-let* ((?x6 (match-ty-vector ?ty1)))
                          (yield-rewrite (vconst (?x6) 0))
                          (return-from c1))
                        (when-let* ((?x7 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x7) 0)))))
                     ((eql (u64-or (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 1)
                      (yield-rewrite (icmp eq ?x ?y)))
                     ((and (eql (u64-or (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 2) (not ?r4))
                      (yield-rewrite (icmp ult ?x ?y)))
                     ((and (eql (u64-or (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 2) ?r4)
                      (yield-rewrite (icmp slt ?x ?y)))
                     ((and (eql (u64-or (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 3) (not ?r4))
                      (yield-rewrite (icmp ule ?x ?y)))
                     ((and (eql (u64-or (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 3) ?r4)
                      (yield-rewrite (icmp sle ?x ?y)))
                     ((and (eql (u64-or (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 4) (not ?r4))
                      (yield-rewrite (icmp ugt ?x ?y)))
                     ((and (eql (u64-or (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 4) ?r4)
                      (yield-rewrite (icmp sgt ?x ?y)))
                     ((and (eql (u64-or (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 5) (not ?r4))
                      (yield-rewrite (icmp uge ?x ?y)))
                     ((and (eql (u64-or (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 5) ?r4)
                      (yield-rewrite (icmp sge ?x ?y)))
                     ((eql (u64-or (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 6)
                      (yield-rewrite (icmp ne ?x ?y)))
                     ((eql (u64-or (decompose-intcc ?cc1) (decompose-intcc ?cc2)) 7)
                      (when-let* ((?x8 (match-ty-int ?ty1)))
                        (when (u64-lt-eq 1 (ty-umax ?x8)) (yield-rewrite (iconst (?x8) 1)))))))))))))

  ;; ISLE: (rule (simplify (uge ty x (iconst_u cty 1))) (ne ty x (all_zero cty)))
  ((icmp uge ?x (iconst (?cty) 1))
   :eval
   (block c0
     (when-let* ((?x1 (match-ty-vector ?cty)))
       (yield-rewrite (icmp ne ?x (vconst (?x1) 0)))
       (return-from c0))
     (when (eq ?cty 'f128) (yield-rewrite (icmp ne ?x (f128const 0))) (return-from c0))
     (when (eq ?cty 'f64) (yield-rewrite (icmp ne ?x (f64const 0))) (return-from c0))
     (when (eq ?cty 'f32) (yield-rewrite (icmp ne ?x (f32const 0))) (return-from c0))
     (when (eq ?cty 'f16) (yield-rewrite (icmp ne ?x (f16const 0))) (return-from c0))
     (when-let* ((?x2 (match-ty-int ?cty)))
       (block c6
         (when (eq ?x2 'i128)
           (yield-rewrite (icmp ne ?x (uextend i128 (iconst i64 0))))
           (return-from c6))
         (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (icmp ne ?x (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify (ult ty x (iconst_u cty 1))) (eq ty x (all_zero cty)))
  ((icmp ult ?x (iconst (?cty) 1))
   :eval
   (block c0
     (when-let* ((?x1 (match-ty-vector ?cty)))
       (yield-rewrite (icmp eq ?x (vconst (?x1) 0)))
       (return-from c0))
     (when (eq ?cty 'f128) (yield-rewrite (icmp eq ?x (f128const 0))) (return-from c0))
     (when (eq ?cty 'f64) (yield-rewrite (icmp eq ?x (f64const 0))) (return-from c0))
     (when (eq ?cty 'f32) (yield-rewrite (icmp eq ?x (f32const 0))) (return-from c0))
     (when (eq ?cty 'f16) (yield-rewrite (icmp eq ?x (f16const 0))) (return-from c0))
     (when-let* ((?x2 (match-ty-int ?cty)))
       (block c6
         (when (eq ?x2 'i128)
           (yield-rewrite (icmp eq ?x (uextend i128 (iconst i64 0))))
           (return-from c6))
         (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (icmp eq ?x (iconst (?x3) 0))))))))

  ;; ISLE: (rule (simplify (sge ty x (iconst_s cty 1))) (sgt ty x (all_zero cty)))
  ((icmp sge ?x (iconst (?cty) (?imm0)))
   :eval
   (when (eql (i64-sextend-imm64 ?cty ?imm0) 1)
     (block c0
       (when-let* ((?x2 (match-ty-vector ?cty)))
         (yield-rewrite (icmp sgt ?x (vconst (?x2) 0)))
         (return-from c0))
       (when (eq ?cty 'f128) (yield-rewrite (icmp sgt ?x (f128const 0))) (return-from c0))
       (when (eq ?cty 'f64) (yield-rewrite (icmp sgt ?x (f64const 0))) (return-from c0))
       (when (eq ?cty 'f32) (yield-rewrite (icmp sgt ?x (f32const 0))) (return-from c0))
       (when (eq ?cty 'f16) (yield-rewrite (icmp sgt ?x (f16const 0))) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?cty)))
         (block c6
           (when (eq ?x3 'i128)
             (yield-rewrite (icmp sgt ?x (uextend i128 (iconst i64 0))))
             (return-from c6))
           (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (icmp sgt ?x (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (slt ty x (iconst_s cty 1))) (sle ty x (all_zero cty)))
  ((icmp slt ?x (iconst (?cty) (?imm0)))
   :eval
   (when (eql (i64-sextend-imm64 ?cty ?imm0) 1)
     (block c0
       (when-let* ((?x2 (match-ty-vector ?cty)))
         (yield-rewrite (icmp sle ?x (vconst (?x2) 0)))
         (return-from c0))
       (when (eq ?cty 'f128) (yield-rewrite (icmp sle ?x (f128const 0))) (return-from c0))
       (when (eq ?cty 'f64) (yield-rewrite (icmp sle ?x (f64const 0))) (return-from c0))
       (when (eq ?cty 'f32) (yield-rewrite (icmp sle ?x (f32const 0))) (return-from c0))
       (when (eq ?cty 'f16) (yield-rewrite (icmp sle ?x (f16const 0))) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?cty)))
         (block c6
           (when (eq ?x3 'i128)
             (yield-rewrite (icmp sle ?x (uextend i128 (iconst i64 0))))
             (return-from c6))
           (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (icmp sle ?x (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (sgt ty x (iconst_s cty -1))) (sge ty x (all_zero cty)))
  ((icmp sgt ?x (iconst (?cty) (?imm0)))
   :eval
   (when (eql (i64-sextend-imm64 ?cty ?imm0) -1)
     (block c0
       (when-let* ((?x2 (match-ty-vector ?cty)))
         (yield-rewrite (icmp sge ?x (vconst (?x2) 0)))
         (return-from c0))
       (when (eq ?cty 'f128) (yield-rewrite (icmp sge ?x (f128const 0))) (return-from c0))
       (when (eq ?cty 'f64) (yield-rewrite (icmp sge ?x (f64const 0))) (return-from c0))
       (when (eq ?cty 'f32) (yield-rewrite (icmp sge ?x (f32const 0))) (return-from c0))
       (when (eq ?cty 'f16) (yield-rewrite (icmp sge ?x (f16const 0))) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?cty)))
         (block c6
           (when (eq ?x3 'i128)
             (yield-rewrite (icmp sge ?x (uextend i128 (iconst i64 0))))
             (return-from c6))
           (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (icmp sge ?x (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (sle ty x (iconst_s cty -1))) (slt ty x (all_zero cty)))
  ((icmp sle ?x (iconst (?cty) (?imm0)))
   :eval
   (when (eql (i64-sextend-imm64 ?cty ?imm0) -1)
     (block c0
       (when-let* ((?x2 (match-ty-vector ?cty)))
         (yield-rewrite (icmp slt ?x (vconst (?x2) 0)))
         (return-from c0))
       (when (eq ?cty 'f128) (yield-rewrite (icmp slt ?x (f128const 0))) (return-from c0))
       (when (eq ?cty 'f64) (yield-rewrite (icmp slt ?x (f64const 0))) (return-from c0))
       (when (eq ?cty 'f32) (yield-rewrite (icmp slt ?x (f32const 0))) (return-from c0))
       (when (eq ?cty 'f16) (yield-rewrite (icmp slt ?x (f16const 0))) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?cty)))
         (block c6
           (when (eq ?x3 'i128)
             (yield-rewrite (icmp slt ?x (uextend i128 (iconst i64 0))))
             (return-from c6))
           (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (icmp slt ?x (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (select ty (eq _ a_hi @ (value_type $I64) b_hi @ (value_type $I64)) (uge ty a_lo
  ;; ISLE:     @ (value_type $I64) b_lo @ (value_type $I64)) (uge ty a_hi b_hi))) (uge ty (iconcat $I64
  ;; ISLE:     a_lo a_hi) (iconcat $I64 b_lo b_hi)))
  ((select (icmp eq ?a_hi ?b_hi) (icmp uge ?a_lo ?b_lo) (icmp uge ?a_hi ?b_hi))
   :eval
   (when-let* ((?ty0 (clif-type ?a_hi)))
     (when (eq ?ty0 'i64)
       (when-let* ((?ty1 (clif-type ?b_hi)))
         (when (eq ?ty1 'i64)
           (when-let* ((?ty2 (clif-type ?a_lo)))
             (when (eq ?ty2 'i64)
               (when-let* ((?ty3 (clif-type ?b_lo)))
                 (when (eq ?ty3 'i64)
                   (when-let* ((?ty4 (ty-as-truthy ?ty2))
                               (?ty5 (ty-as-truthy ?ty0)))
                     (when (eql ?ty5 ?ty4)
                       (yield-rewrite (icmp uge (iconcat ?a_lo ?a_hi) (iconcat ?b_lo ?b_hi))))))))))))))

  ;; ISLE: (rule (simplify (select ty (eq _ a_hi @ (value_type $I64) b_hi @ (value_type $I64)) (uge ty a_lo
  ;; ISLE:     @ (value_type $I64) b_lo @ (value_type $I64)) (sge ty a_hi b_hi))) (sge ty (iconcat $I64
  ;; ISLE:     a_lo a_hi) (iconcat $I64 b_lo b_hi)))
  ((select (icmp eq ?a_hi ?b_hi) (icmp uge ?a_lo ?b_lo) (icmp sge ?a_hi ?b_hi))
   :eval
   (when-let* ((?ty0 (clif-type ?a_hi)))
     (when (eq ?ty0 'i64)
       (when-let* ((?ty1 (clif-type ?b_hi)))
         (when (eq ?ty1 'i64)
           (when-let* ((?ty2 (clif-type ?a_lo)))
             (when (eq ?ty2 'i64)
               (when-let* ((?ty3 (clif-type ?b_lo)))
                 (when (eq ?ty3 'i64)
                   (when-let* ((?ty4 (ty-as-truthy ?ty2))
                               (?ty5 (ty-as-truthy ?ty0)))
                     (when (eql ?ty5 ?ty4)
                       (yield-rewrite (icmp sge (iconcat ?a_lo ?a_hi) (iconcat ?b_lo ?b_hi))))))))))))))

  ;; ISLE: (rule (simplify (select ty (eq _ a_hi @ (value_type $I64) b_hi @ (value_type $I64)) (ugt ty a_lo
  ;; ISLE:     @ (value_type $I64) b_lo @ (value_type $I64)) (ugt ty a_hi b_hi))) (ugt ty (iconcat $I64
  ;; ISLE:     a_lo a_hi) (iconcat $I64 b_lo b_hi)))
  ((select (icmp eq ?a_hi ?b_hi) (icmp ugt ?a_lo ?b_lo) (icmp ugt ?a_hi ?b_hi))
   :eval
   (when-let* ((?ty0 (clif-type ?a_hi)))
     (when (eq ?ty0 'i64)
       (when-let* ((?ty1 (clif-type ?b_hi)))
         (when (eq ?ty1 'i64)
           (when-let* ((?ty2 (clif-type ?a_lo)))
             (when (eq ?ty2 'i64)
               (when-let* ((?ty3 (clif-type ?b_lo)))
                 (when (eq ?ty3 'i64)
                   (when-let* ((?ty4 (ty-as-truthy ?ty2))
                               (?ty5 (ty-as-truthy ?ty0)))
                     (when (eql ?ty5 ?ty4)
                       (yield-rewrite (icmp ugt (iconcat ?a_lo ?a_hi) (iconcat ?b_lo ?b_hi))))))))))))))

  ;; ISLE: (rule (simplify (select ty (eq _ a_hi @ (value_type $I64) b_hi @ (value_type $I64)) (ugt ty a_lo
  ;; ISLE:     @ (value_type $I64) b_lo @ (value_type $I64)) (sgt ty a_hi b_hi))) (sgt ty (iconcat $I64
  ;; ISLE:     a_lo a_hi) (iconcat $I64 b_lo b_hi)))
  ((select (icmp eq ?a_hi ?b_hi) (icmp ugt ?a_lo ?b_lo) (icmp sgt ?a_hi ?b_hi))
   :eval
   (when-let* ((?ty0 (clif-type ?a_hi)))
     (when (eq ?ty0 'i64)
       (when-let* ((?ty1 (clif-type ?b_hi)))
         (when (eq ?ty1 'i64)
           (when-let* ((?ty2 (clif-type ?a_lo)))
             (when (eq ?ty2 'i64)
               (when-let* ((?ty3 (clif-type ?b_lo)))
                 (when (eq ?ty3 'i64)
                   (when-let* ((?ty4 (ty-as-truthy ?ty2))
                               (?ty5 (ty-as-truthy ?ty0)))
                     (when (eql ?ty5 ?ty4)
                       (yield-rewrite (icmp sgt (iconcat ?a_lo ?a_hi) (iconcat ?b_lo ?b_hi))))))))))))))

  ;; ISLE: (rule (simplify (select ty (eq _ a_hi @ (value_type $I64) b_hi @ (value_type $I64)) (ule ty a_lo
  ;; ISLE:     @ (value_type $I64) b_lo @ (value_type $I64)) (ule ty a_hi b_hi))) (ule ty (iconcat $I64
  ;; ISLE:     a_lo a_hi) (iconcat $I64 b_lo b_hi)))
  ((select (icmp eq ?a_hi ?b_hi) (icmp ule ?a_lo ?b_lo) (icmp ule ?a_hi ?b_hi))
   :eval
   (when-let* ((?ty0 (clif-type ?a_hi)))
     (when (eq ?ty0 'i64)
       (when-let* ((?ty1 (clif-type ?b_hi)))
         (when (eq ?ty1 'i64)
           (when-let* ((?ty2 (clif-type ?a_lo)))
             (when (eq ?ty2 'i64)
               (when-let* ((?ty3 (clif-type ?b_lo)))
                 (when (eq ?ty3 'i64)
                   (when-let* ((?ty4 (ty-as-truthy ?ty2))
                               (?ty5 (ty-as-truthy ?ty0)))
                     (when (eql ?ty5 ?ty4)
                       (yield-rewrite (icmp ule (iconcat ?a_lo ?a_hi) (iconcat ?b_lo ?b_hi))))))))))))))

  ;; ISLE: (rule (simplify (select ty (eq _ a_hi @ (value_type $I64) b_hi @ (value_type $I64)) (ule ty a_lo
  ;; ISLE:     @ (value_type $I64) b_lo @ (value_type $I64)) (sle ty a_hi b_hi))) (sle ty (iconcat $I64
  ;; ISLE:     a_lo a_hi) (iconcat $I64 b_lo b_hi)))
  ((select (icmp eq ?a_hi ?b_hi) (icmp ule ?a_lo ?b_lo) (icmp sle ?a_hi ?b_hi))
   :eval
   (when-let* ((?ty0 (clif-type ?a_hi)))
     (when (eq ?ty0 'i64)
       (when-let* ((?ty1 (clif-type ?b_hi)))
         (when (eq ?ty1 'i64)
           (when-let* ((?ty2 (clif-type ?a_lo)))
             (when (eq ?ty2 'i64)
               (when-let* ((?ty3 (clif-type ?b_lo)))
                 (when (eq ?ty3 'i64)
                   (when-let* ((?ty4 (ty-as-truthy ?ty2))
                               (?ty5 (ty-as-truthy ?ty0)))
                     (when (eql ?ty5 ?ty4)
                       (yield-rewrite (icmp sle (iconcat ?a_lo ?a_hi) (iconcat ?b_lo ?b_hi))))))))))))))

  ;; ISLE: (rule (simplify (select ty (eq _ a_hi @ (value_type $I64) b_hi @ (value_type $I64)) (ult ty a_lo
  ;; ISLE:     @ (value_type $I64) b_lo @ (value_type $I64)) (ult ty a_hi b_hi))) (ult ty (iconcat $I64
  ;; ISLE:     a_lo a_hi) (iconcat $I64 b_lo b_hi)))
  ((select (icmp eq ?a_hi ?b_hi) (icmp ult ?a_lo ?b_lo) (icmp ult ?a_hi ?b_hi))
   :eval
   (when-let* ((?ty0 (clif-type ?a_hi)))
     (when (eq ?ty0 'i64)
       (when-let* ((?ty1 (clif-type ?b_hi)))
         (when (eq ?ty1 'i64)
           (when-let* ((?ty2 (clif-type ?a_lo)))
             (when (eq ?ty2 'i64)
               (when-let* ((?ty3 (clif-type ?b_lo)))
                 (when (eq ?ty3 'i64)
                   (when-let* ((?ty4 (ty-as-truthy ?ty2))
                               (?ty5 (ty-as-truthy ?ty0)))
                     (when (eql ?ty5 ?ty4)
                       (yield-rewrite (icmp ult (iconcat ?a_lo ?a_hi) (iconcat ?b_lo ?b_hi))))))))))))))

  ;; ISLE: (rule (simplify (select ty (eq _ a_hi @ (value_type $I64) b_hi @ (value_type $I64)) (ult ty a_lo
  ;; ISLE:     @ (value_type $I64) b_lo @ (value_type $I64)) (slt ty a_hi b_hi))) (slt ty (iconcat $I64
  ;; ISLE:     a_lo a_hi) (iconcat $I64 b_lo b_hi)))
  ((select (icmp eq ?a_hi ?b_hi) (icmp ult ?a_lo ?b_lo) (icmp slt ?a_hi ?b_hi))
   :eval
   (when-let* ((?ty0 (clif-type ?a_hi)))
     (when (eq ?ty0 'i64)
       (when-let* ((?ty1 (clif-type ?b_hi)))
         (when (eq ?ty1 'i64)
           (when-let* ((?ty2 (clif-type ?a_lo)))
             (when (eq ?ty2 'i64)
               (when-let* ((?ty3 (clif-type ?b_lo)))
                 (when (eq ?ty3 'i64)
                   (when-let* ((?ty4 (ty-as-truthy ?ty2))
                               (?ty5 (ty-as-truthy ?ty0)))
                     (when (eql ?ty5 ?ty4)
                       (yield-rewrite (icmp slt (iconcat ?a_lo ?a_hi) (iconcat ?b_lo ?b_hi))))))))))))))

  ;; ISLE: (rule (simplify (eq cty x (bxor (ty_int bty) x y))) (subsume (eq cty y (all_zero bty))))
  ((icmp eq ?x (bxor ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?x1 (match-ty-int ?ty0)))
     (block c1
       (when (eq ?x1 'i128)
         (yield-rewrite (icmp eq ?y (uextend i128 (iconst i64 0))))
         (return-from c1))
       (when-let* ((?x3 (match-fits-in-64 ?x1))) (yield-rewrite (icmp eq ?y (iconst (?x3) 0)))))))

  ;; ISLE: (rule (simplify (ne cty x (bxor (ty_int bty) x y))) (subsume (ne cty y (all_zero bty))))
  ((icmp ne ?x (bxor ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?x1 (match-ty-int ?ty0)))
     (block c1
       (when (eq ?x1 'i128)
         (yield-rewrite (icmp ne ?y (uextend i128 (iconst i64 0))))
         (return-from c1))
       (when-let* ((?x3 (match-fits-in-64 ?x1))) (yield-rewrite (icmp ne ?y (iconst (?x3) 0)))))))

  ;; ISLE: (rule (simplify (ugt cty (isub ty x y) x)) (ugt cty y x))
  ((icmp ugt (isub ?x ?y) ?x)
   (icmp ugt ?y ?x))

  ;; ISLE: (rule (simplify (ule cty (isub ty x y) x)) (ule cty y x))
  ((icmp ule (isub ?x ?y) ?x)
   (icmp ule ?y ?x))

  ;; ISLE: (rule (simplify (ne cty (select ty (slt cty x y) x y) x)) (sgt cty x y))
  ((icmp ne (select (icmp slt ?x ?y) ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp sgt ?x ?y)))))

  ;; ISLE: (rule (simplify (ne cty (select ty (ult cty x y) x y) x)) (ugt cty x y))
  ((icmp ne (select (icmp ult ?x ?y) ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ugt ?x ?y)))))

  ;; ISLE: (rule (simplify (ult cty (bnot ty x) (bnot ty y))) (ugt cty x y))
  ((icmp ult (bnot ?x) (bnot ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (icmp ugt ?x ?y)))))

  ;; ISLE: (rule (simplify (slt cty (bnot ty x) (bnot ty y))) (sgt cty x y))
  ((icmp slt (bnot ?x) (bnot ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (icmp sgt ?x ?y)))))

  ;; ISLE: (rule (simplify (bxor ty (sgt ty x y) (sgt ty y x))) (ne ty x y))
  ((bxor (icmp sgt ?x ?y) (icmp sgt ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bxor ty (sgt ty x y) (slt ty x y))) (ne ty x y))
  ((bxor (icmp sgt ?x ?y) (icmp slt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bxor ty (slt ty x y) (sgt ty x y))) (ne ty x y))
  ((bxor (icmp slt ?x ?y) (icmp sgt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bxor ty (slt ty x y) (slt ty y x))) (ne ty x y))
  ((bxor (icmp slt ?x ?y) (icmp slt ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bxor ty (ugt ty x y) (ugt ty y x))) (ne ty x y))
  ((bxor (icmp ugt ?x ?y) (icmp ugt ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bxor ty (ugt ty x y) (ult ty x y))) (ne ty x y))
  ((bxor (icmp ugt ?x ?y) (icmp ult ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bxor ty (ult ty x y) (ugt ty x y))) (ne ty x y))
  ((bxor (icmp ult ?x ?y) (icmp ugt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (bxor ty (ult ty x y) (ult ty y x))) (ne ty x y))
  ((bxor (icmp ult ?x ?y) (icmp ult ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (band (ty_int_vec128 ty) (sgt ty x y) (slt ty x y))) (all_zero ty))
  ((band (icmp sgt ?x ?y) (icmp slt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1)
       (when-let* ((?x3 (match-ty-int-vec128 ?ty1)))
         (when (eql ?x3 ?ty1)
           (block c0
             (when-let* ((?x4 (match-ty-vector ?ty1)))
               (yield-rewrite (vconst (?x4) 0))
               (return-from c0))
             (when-let* ((?x5 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x5) 0)))))))))

  ;; ISLE: (rule (simplify (band (ty_int_vec128 ty) (slt ty x y) (sgt ty x y))) (all_zero ty))
  ((band (icmp slt ?x ?y) (icmp sgt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1)
       (when-let* ((?x3 (match-ty-int-vec128 ?ty1)))
         (when (eql ?x3 ?ty1)
           (block c0
             (when-let* ((?x4 (match-ty-vector ?ty1)))
               (yield-rewrite (vconst (?x4) 0))
               (return-from c0))
             (when-let* ((?x5 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x5) 0)))))))))

  ;; ISLE: (rule (simplify (band (ty_int_vec128 ty) (ugt ty x y) (ult ty x y))) (all_zero ty))
  ((band (icmp ugt ?x ?y) (icmp ult ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1)
       (when-let* ((?x3 (match-ty-int-vec128 ?ty1)))
         (when (eql ?x3 ?ty1)
           (block c0
             (when-let* ((?x4 (match-ty-vector ?ty1)))
               (yield-rewrite (vconst (?x4) 0))
               (return-from c0))
             (when-let* ((?x5 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x5) 0)))))))))

  ;; ISLE: (rule (simplify (band (ty_int_vec128 ty) (ult ty x y) (ugt ty x y))) (all_zero ty))
  ((band (icmp ult ?x ?y) (icmp ugt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1)
       (when-let* ((?x3 (match-ty-int-vec128 ?ty1)))
         (when (eql ?x3 ?ty1)
           (block c0
             (when-let* ((?x4 (match-ty-vector ?ty1)))
               (yield-rewrite (vconst (?x4) 0))
               (return-from c0))
             (when-let* ((?x5 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x5) 0)))))))))

  ;; ISLE: (rule (simplify (band ty (sgt ty x (iconst_s _ y)) (ult ty x (iconst_s _ y)))) (if-let true
  ;; ISLE:     (i64_gt_eq y 0)) (all_zero ty))
  ((band (icmp sgt ?x (iconst (?t0) (?imm1))) (icmp ult ?x (iconst (?t3) (?imm4))))
   :eval
   (let ((?y (i64-sextend-imm64 ?t0 ?imm1)))
     (when-let* ((?ty2 (ty-as-truthy ?t0)))
       (when (eql (i64-sextend-imm64 ?t3 ?imm4) ?y)
         (when-let* ((?ty5 (ty-as-truthy ?t3)))
           (when (and (eql ?ty5 ?ty2) (i64-gt-eq ?y 0))
             (block c0
               (when-let* ((?x6 (match-ty-vector ?ty2)))
                 (yield-rewrite (vconst (?x6) 0))
                 (return-from c0))
               (when-let* ((?x7 (match-ty-int ?ty2))) (yield-rewrite (iconst (?x7) 0))))))))))

  ;; ISLE: (rule (simplify (band ty (sgt ty (iconst_s _ x) y) (ult ty (iconst_s _ x) y))) (if-let true
  ;; ISLE:     (i64_lt x 0)) (all_zero ty))
  ((band (icmp sgt (iconst (?t0) (?imm1)) ?y) (icmp ult (iconst (?t3) (?imm4)) ?y))
   :eval
   (let ((?x (i64-sextend-imm64 ?t0 ?imm1)))
     (when-let* ((?ty2 (ty-as-truthy ?t0)))
       (when (eql (i64-sextend-imm64 ?t3 ?imm4) ?x)
         (when-let* ((?ty5 (ty-as-truthy ?t3)))
           (when (and (eql ?ty5 ?ty2) (i64-lt ?x 0))
             (block c0
               (when-let* ((?x6 (match-ty-vector ?ty2)))
                 (yield-rewrite (vconst (?x6) 0))
                 (return-from c0))
               (when-let* ((?x7 (match-ty-int ?ty2))) (yield-rewrite (iconst (?x7) 0))))))))))

  ;; ISLE: (rule (simplify (band ty (slt ty x (iconst_s _ y)) (ugt ty x (iconst_s _ y)))) (if-let true
  ;; ISLE:     (i64_lt y 0)) (all_zero ty))
  ((band (icmp slt ?x (iconst (?t0) (?imm1))) (icmp ugt ?x (iconst (?t3) (?imm4))))
   :eval
   (let ((?y (i64-sextend-imm64 ?t0 ?imm1)))
     (when-let* ((?ty2 (ty-as-truthy ?t0)))
       (when (eql (i64-sextend-imm64 ?t3 ?imm4) ?y)
         (when-let* ((?ty5 (ty-as-truthy ?t3)))
           (when (and (eql ?ty5 ?ty2) (i64-lt ?y 0))
             (block c0
               (when-let* ((?x6 (match-ty-vector ?ty2)))
                 (yield-rewrite (vconst (?x6) 0))
                 (return-from c0))
               (when-let* ((?x7 (match-ty-int ?ty2))) (yield-rewrite (iconst (?x7) 0))))))))))

  ;; ISLE: (rule (simplify (band ty (slt ty (iconst_s _ x) y) (ugt ty (iconst_s _ x) y))) (if-let true
  ;; ISLE:     (i64_gt_eq x 0)) (all_zero ty))
  ((band (icmp slt (iconst (?t0) (?imm1)) ?y) (icmp ugt (iconst (?t3) (?imm4)) ?y))
   :eval
   (let ((?x (i64-sextend-imm64 ?t0 ?imm1)))
     (when-let* ((?ty2 (ty-as-truthy ?t0)))
       (when (eql (i64-sextend-imm64 ?t3 ?imm4) ?x)
         (when-let* ((?ty5 (ty-as-truthy ?t3)))
           (when (and (eql ?ty5 ?ty2) (i64-gt-eq ?x 0))
             (block c0
               (when-let* ((?x6 (match-ty-vector ?ty2)))
                 (yield-rewrite (vconst (?x6) 0))
                 (return-from c0))
               (when-let* ((?x7 (match-ty-int ?ty2))) (yield-rewrite (iconst (?x7) 0))))))))))

  ;; ISLE: (rule (simplify (band ty (ugt ty x (iconst_s _ y)) (slt ty x (iconst_s _ y)))) (if-let true
  ;; ISLE:     (i64_lt y 0)) (all_zero ty))
  ((band (icmp ugt ?x (iconst (?t0) (?imm1))) (icmp slt ?x (iconst (?t3) (?imm4))))
   :eval
   (let ((?y (i64-sextend-imm64 ?t0 ?imm1)))
     (when-let* ((?ty2 (ty-as-truthy ?t0)))
       (when (eql (i64-sextend-imm64 ?t3 ?imm4) ?y)
         (when-let* ((?ty5 (ty-as-truthy ?t3)))
           (when (and (eql ?ty5 ?ty2) (i64-lt ?y 0))
             (block c0
               (when-let* ((?x6 (match-ty-vector ?ty2)))
                 (yield-rewrite (vconst (?x6) 0))
                 (return-from c0))
               (when-let* ((?x7 (match-ty-int ?ty2))) (yield-rewrite (iconst (?x7) 0))))))))))

  ;; ISLE: (rule (simplify (band ty (ugt ty (iconst_s _ x) y) (slt ty (iconst_s _ x) y))) (if-let true
  ;; ISLE:     (i64_gt_eq x 0)) (all_zero ty))
  ((band (icmp ugt (iconst (?t0) (?imm1)) ?y) (icmp slt (iconst (?t3) (?imm4)) ?y))
   :eval
   (let ((?x (i64-sextend-imm64 ?t0 ?imm1)))
     (when-let* ((?ty2 (ty-as-truthy ?t0)))
       (when (eql (i64-sextend-imm64 ?t3 ?imm4) ?x)
         (when-let* ((?ty5 (ty-as-truthy ?t3)))
           (when (and (eql ?ty5 ?ty2) (i64-gt-eq ?x 0))
             (block c0
               (when-let* ((?x6 (match-ty-vector ?ty2)))
                 (yield-rewrite (vconst (?x6) 0))
                 (return-from c0))
               (when-let* ((?x7 (match-ty-int ?ty2))) (yield-rewrite (iconst (?x7) 0))))))))))

  ;; ISLE: (rule (simplify (band ty (ult ty x (iconst_s _ y)) (sgt ty x (iconst_s _ y)))) (if-let true
  ;; ISLE:     (i64_gt_eq y 0)) (all_zero ty))
  ((band (icmp ult ?x (iconst (?t0) (?imm1))) (icmp sgt ?x (iconst (?t3) (?imm4))))
   :eval
   (let ((?y (i64-sextend-imm64 ?t0 ?imm1)))
     (when-let* ((?ty2 (ty-as-truthy ?t0)))
       (when (eql (i64-sextend-imm64 ?t3 ?imm4) ?y)
         (when-let* ((?ty5 (ty-as-truthy ?t3)))
           (when (and (eql ?ty5 ?ty2) (i64-gt-eq ?y 0))
             (block c0
               (when-let* ((?x6 (match-ty-vector ?ty2)))
                 (yield-rewrite (vconst (?x6) 0))
                 (return-from c0))
               (when-let* ((?x7 (match-ty-int ?ty2))) (yield-rewrite (iconst (?x7) 0))))))))))

  ;; ISLE: (rule (simplify (band ty (ult ty (iconst_s _ x) y) (sgt ty (iconst_s _ x) y))) (if-let true
  ;; ISLE:     (i64_lt x 0)) (all_zero ty))
  ((band (icmp ult (iconst (?t0) (?imm1)) ?y) (icmp sgt (iconst (?t3) (?imm4)) ?y))
   :eval
   (let ((?x (i64-sextend-imm64 ?t0 ?imm1)))
     (when-let* ((?ty2 (ty-as-truthy ?t0)))
       (when (eql (i64-sextend-imm64 ?t3 ?imm4) ?x)
         (when-let* ((?ty5 (ty-as-truthy ?t3)))
           (when (and (eql ?ty5 ?ty2) (i64-lt ?x 0))
             (block c0
               (when-let* ((?x6 (match-ty-vector ?ty2)))
                 (yield-rewrite (vconst (?x6) 0))
                 (return-from c0))
               (when-let* ((?x7 (match-ty-int ?ty2))) (yield-rewrite (iconst (?x7) 0))))))))))

  ;; ISLE: (rule (simplify (band ty (ne ty x (iconst_s _ -1)) (ugt ty y x))) (ult ty x y))
  ((band (icmp ne ?x (iconst (?t0) (?imm1))) (icmp ugt ?y ?x))
   :eval
   (when (eql (i64-sextend-imm64 ?t0 ?imm1) -1)
     (when-let* ((?ty2 (ty-as-truthy ?t0))
                 (?ty3 (clif-type ?y))
                 (?ty4 (ty-as-truthy ?ty3)))
       (when (eql ?ty4 ?ty2) (yield-rewrite (icmp ult ?x ?y))))))

  ;; ISLE: (rule (simplify (band ty (ne ty x (iconst_s _ -1)) (ult ty x z))) (ult ty x z))
  ((band (icmp ne ?x (iconst (?t0) (?imm1))) (icmp ult ?x ?z))
   :eval
   (when (eql (i64-sextend-imm64 ?t0 ?imm1) -1)
     (when-let* ((?ty2 (ty-as-truthy ?t0))
                 (?ty3 (clif-type ?x))
                 (?ty4 (ty-as-truthy ?ty3)))
       (when (eql ?ty4 ?ty2) (yield-rewrite (icmp ult ?x ?z))))))

  ;; ISLE: (rule (simplify (band ty (ne ty (iconst_s _ -1) x) (ugt ty y x))) (ult ty x y))
  ((band (icmp ne (iconst (?t0) (?imm1)) ?x) (icmp ugt ?y ?x))
   :eval
   (when (eql (i64-sextend-imm64 ?t0 ?imm1) -1)
     (when-let* ((?ty2 (ty-as-truthy ?t0))
                 (?ty3 (clif-type ?y))
                 (?ty4 (ty-as-truthy ?ty3)))
       (when (eql ?ty4 ?ty2) (yield-rewrite (icmp ult ?x ?y))))))

  ;; ISLE: (rule (simplify (band ty (ne ty (iconst_s _ -1) x) (ult ty x z))) (ult ty x z))
  ((band (icmp ne (iconst (?t0) (?imm1)) ?x) (icmp ult ?x ?z))
   :eval
   (when (eql (i64-sextend-imm64 ?t0 ?imm1) -1)
     (when-let* ((?ty2 (ty-as-truthy ?t0))
                 (?ty3 (clif-type ?x))
                 (?ty4 (ty-as-truthy ?ty3)))
       (when (eql ?ty4 ?ty2) (yield-rewrite (icmp ult ?x ?z))))))

  ;; ISLE: (rule (simplify (band ty (ugt ty x y) (ne ty y (iconst_s _ -1)))) (ult ty y x))
  ((band (icmp ugt ?x ?y) (icmp ne ?y (iconst (?t2) (?imm3))))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?t2 ?imm3) -1)
       (when-let* ((?ty4 (ty-as-truthy ?t2))) (when (eql ?ty4 ?ty1) (yield-rewrite (icmp ult ?y ?x)))))))

  ;; ISLE: (rule (simplify (band ty (ugt ty x y) (ne ty (iconst_s _ -1) y))) (ult ty y x))
  ((band (icmp ugt ?x ?y) (icmp ne (iconst (?t2) (?imm3)) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?t2 ?imm3) -1)
       (when-let* ((?ty4 (ty-as-truthy ?t2))) (when (eql ?ty4 ?ty1) (yield-rewrite (icmp ult ?y ?x)))))))

  ;; ISLE: (rule (simplify (band ty (ult ty x y) (ne ty x (iconst_s _ -1)))) (ult ty x y))
  ((band (icmp ult ?x ?y) (icmp ne ?x (iconst (?t2) (?imm3))))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?t2 ?imm3) -1)
       (when-let* ((?ty4 (ty-as-truthy ?ty0)))
         (when (eql ?ty4 ?ty1) (yield-rewrite (icmp ult ?x ?y)))))))

  ;; ISLE: (rule (simplify (band ty (ult ty x y) (ne ty (iconst_s _ -1) x))) (ult ty x y))
  ((band (icmp ult ?x ?y) (icmp ne (iconst (?t2) (?imm3)) ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?t2 ?imm3) -1)
       (when-let* ((?ty4 (ty-as-truthy ?t2))) (when (eql ?ty4 ?ty1) (yield-rewrite (icmp ult ?x ?y)))))))

  ;; ISLE: (rule (simplify (eq _ (select select_ty inner_cond @ (value_type inner_ty) (iconst_u _ k1)
  ;; ISLE:     (iconst_u _ k2)) (iconst_u _ k1))) (if-let false (u64_eq k1 k2)) (ne select_ty inner_cond
  ;; ISLE:     (all_zero inner_ty)))
  ((icmp eq (select ?inner_cond (iconst (?t1) (?k1)) (iconst (?t2) (?k2))) (iconst (?t3) (?k14)))
   :eval
   (when-let* ((?ty0 (clif-type ?inner_cond)))
     (when (and (eql ?k14 ?k1) (not (u64-eq ?k1 ?k2)))
       (block c0
         (when-let* ((?x5 (match-ty-vector ?ty0)))
           (yield-rewrite (icmp ne ?inner_cond (vconst (?x5) 0)))
           (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (icmp ne ?inner_cond (f128const 0))) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (icmp ne ?inner_cond (f64const 0))) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (icmp ne ?inner_cond (f32const 0))) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (icmp ne ?inner_cond (f16const 0))) (return-from c0))
         (when-let* ((?x6 (match-ty-int ?ty0)))
           (block c6
             (when (eq ?x6 'i128)
               (yield-rewrite (icmp ne ?inner_cond (uextend i128 (iconst i64 0))))
               (return-from c6))
             (when-let* ((?x7 (match-fits-in-64 ?x6)))
               (yield-rewrite (icmp ne ?inner_cond (iconst (?x7) 0))))))))))

  ;; ISLE: (rule (simplify (eq _ (select select_ty inner_cond @ (value_type inner_ty) (iconst_u _ k1)
  ;; ISLE:     (iconst_u _ k2)) (iconst_u _ k2))) (if-let false (u64_eq k1 k2)) (eq select_ty inner_cond
  ;; ISLE:     (all_zero inner_ty)))
  ((icmp eq (select ?inner_cond (iconst (?t1) (?k1)) (iconst (?t2) (?k2))) (iconst (?t3) (?k24)))
   :eval
   (when-let* ((?ty0 (clif-type ?inner_cond)))
     (when (and (eql ?k24 ?k2) (not (u64-eq ?k1 ?k2)))
       (block c0
         (when-let* ((?x5 (match-ty-vector ?ty0)))
           (yield-rewrite (icmp eq ?inner_cond (vconst (?x5) 0)))
           (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (icmp eq ?inner_cond (f128const 0))) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (icmp eq ?inner_cond (f64const 0))) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (icmp eq ?inner_cond (f32const 0))) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (icmp eq ?inner_cond (f16const 0))) (return-from c0))
         (when-let* ((?x6 (match-ty-int ?ty0)))
           (block c6
             (when (eq ?x6 'i128)
               (yield-rewrite (icmp eq ?inner_cond (uextend i128 (iconst i64 0))))
               (return-from c6))
             (when-let* ((?x7 (match-fits-in-64 ?x6)))
               (yield-rewrite (icmp eq ?inner_cond (iconst (?x7) 0))))))))))

  ;; ISLE: (rule (simplify (ne _ (select select_ty inner_cond @ (value_type inner_ty) (iconst_u _ k1)
  ;; ISLE:     (iconst_u _ k2)) (iconst_u _ k1))) (if-let false (u64_eq k1 k2)) (eq select_ty inner_cond
  ;; ISLE:     (all_zero inner_ty)))
  ((icmp ne (select ?inner_cond (iconst (?t1) (?k1)) (iconst (?t2) (?k2))) (iconst (?t3) (?k14)))
   :eval
   (when-let* ((?ty0 (clif-type ?inner_cond)))
     (when (and (eql ?k14 ?k1) (not (u64-eq ?k1 ?k2)))
       (block c0
         (when-let* ((?x5 (match-ty-vector ?ty0)))
           (yield-rewrite (icmp eq ?inner_cond (vconst (?x5) 0)))
           (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (icmp eq ?inner_cond (f128const 0))) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (icmp eq ?inner_cond (f64const 0))) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (icmp eq ?inner_cond (f32const 0))) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (icmp eq ?inner_cond (f16const 0))) (return-from c0))
         (when-let* ((?x6 (match-ty-int ?ty0)))
           (block c6
             (when (eq ?x6 'i128)
               (yield-rewrite (icmp eq ?inner_cond (uextend i128 (iconst i64 0))))
               (return-from c6))
             (when-let* ((?x7 (match-fits-in-64 ?x6)))
               (yield-rewrite (icmp eq ?inner_cond (iconst (?x7) 0))))))))))

  ;; ISLE: (rule (simplify (ne _ (select select_ty inner_cond @ (value_type inner_ty) (iconst_u _ k1)
  ;; ISLE:     (iconst_u _ k2)) (iconst_u _ k2))) (if-let false (u64_eq k1 k2)) (ne select_ty inner_cond
  ;; ISLE:     (all_zero inner_ty)))
  ((icmp ne (select ?inner_cond (iconst (?t1) (?k1)) (iconst (?t2) (?k2))) (iconst (?t3) (?k24)))
   :eval
   (when-let* ((?ty0 (clif-type ?inner_cond)))
     (when (and (eql ?k24 ?k2) (not (u64-eq ?k1 ?k2)))
       (block c0
         (when-let* ((?x5 (match-ty-vector ?ty0)))
           (yield-rewrite (icmp ne ?inner_cond (vconst (?x5) 0)))
           (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (icmp ne ?inner_cond (f128const 0))) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (icmp ne ?inner_cond (f64const 0))) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (icmp ne ?inner_cond (f32const 0))) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (icmp ne ?inner_cond (f16const 0))) (return-from c0))
         (when-let* ((?x6 (match-ty-int ?ty0)))
           (block c6
             (when (eq ?x6 'i128)
               (yield-rewrite (icmp ne ?inner_cond (uextend i128 (iconst i64 0))))
               (return-from c6))
             (when-let* ((?x7 (match-fits-in-64 ?x6)))
               (yield-rewrite (icmp ne ?inner_cond (iconst (?x7) 0))))))))))

  ;; ISLE: (rule (simplify (eq result_ty (ctz x_ty X) (all_zero _))) (ne result_ty (band x_ty X (iconst_u
  ;; ISLE:     x_ty 1)) (all_zero x_ty)))
  ((icmp eq (ctz ?x) (?op2 ?t1 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (member ?op2 '(iconst vconst))
       (block c0
         (when-let* ((?x4 (match-ty-vec128 ?ty0)))
           (when-let* ((?x5 (match-ty-int (lane-type ?x4))))
             (when (u64-lt-eq 1 (ty-umax ?x5))
               (yield-rewrite (icmp ne (band ?x (splat (?x4) (iconst (?x5) 1))) (vconst (?ty0) 0)))))
           (return-from c0))
         (when (eq ?ty0 'i128)
           (when (u64-lt-eq 1 (ty-umax 'i64))
             (yield-rewrite
               (icmp ne (band ?x (uextend i128 (iconst i64 1))) (uextend i128 (iconst i64 0)))))
           (return-from c0))
         (when-let* ((?x6 (match-ty-int ?ty0))
                     (?x7 (match-fits-in-64 ?x6)))
           (when (u64-lt-eq 1 (ty-umax ?x7))
             (block c10
               (when (eq ?ty0 'i128)
                 (yield-rewrite (icmp ne (band ?x (iconst (?x7) 1)) (uextend i128 (iconst i64 0))))
                 (return-from c10))
               (when-let* ((?x8 (match-fits-in-64 ?ty0)))
                 (yield-rewrite (icmp ne (band ?x (iconst (?x7) 1)) (iconst (?x8) 0)))))))))))
  ((icmp eq (ctz ?x) (?op9 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (member ?op9 '(f16const f32const f64const f128const))
       (block c14
         (when-let* ((?x12 (match-ty-vec128 ?ty0)))
           (when-let* ((?x13 (match-ty-int (lane-type ?x12))))
             (when (u64-lt-eq 1 (ty-umax ?x13))
               (yield-rewrite (icmp ne (band ?x (splat (?x12) (iconst (?x13) 1))) (vconst (?ty0) 0)))))
           (return-from c14))
         (when (eq ?ty0 'i128)
           (when (u64-lt-eq 1 (ty-umax 'i64))
             (yield-rewrite
               (icmp ne (band ?x (uextend i128 (iconst i64 1))) (uextend i128 (iconst i64 0)))))
           (return-from c14))
         (when-let* ((?x14 (match-ty-int ?ty0))
                     (?x15 (match-fits-in-64 ?x14)))
           (when (u64-lt-eq 1 (ty-umax ?x15))
             (block c24
               (when (eq ?ty0 'i128)
                 (yield-rewrite (icmp ne (band ?x (iconst (?x15) 1)) (uextend i128 (iconst i64 0))))
                 (return-from c24))
               (when-let* ((?x16 (match-fits-in-64 ?ty0)))
                 (yield-rewrite (icmp ne (band ?x (iconst (?x15) 1)) (iconst (?x16) 0)))))))))))

  ;; ISLE: (rule (simplify (ne result_ty (ctz x_ty X) (all_zero _))) (eq result_ty (band x_ty X (iconst_u
  ;; ISLE:     x_ty 1)) (all_zero x_ty)))
  ((icmp ne (ctz ?x) (?op2 ?t1 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (member ?op2 '(iconst vconst))
       (block c0
         (when-let* ((?x4 (match-ty-vec128 ?ty0)))
           (when-let* ((?x5 (match-ty-int (lane-type ?x4))))
             (when (u64-lt-eq 1 (ty-umax ?x5))
               (yield-rewrite (icmp eq (band ?x (splat (?x4) (iconst (?x5) 1))) (vconst (?ty0) 0)))))
           (return-from c0))
         (when (eq ?ty0 'i128)
           (when (u64-lt-eq 1 (ty-umax 'i64))
             (yield-rewrite
               (icmp eq (band ?x (uextend i128 (iconst i64 1))) (uextend i128 (iconst i64 0)))))
           (return-from c0))
         (when-let* ((?x6 (match-ty-int ?ty0))
                     (?x7 (match-fits-in-64 ?x6)))
           (when (u64-lt-eq 1 (ty-umax ?x7))
             (block c10
               (when (eq ?ty0 'i128)
                 (yield-rewrite (icmp eq (band ?x (iconst (?x7) 1)) (uextend i128 (iconst i64 0))))
                 (return-from c10))
               (when-let* ((?x8 (match-fits-in-64 ?ty0)))
                 (yield-rewrite (icmp eq (band ?x (iconst (?x7) 1)) (iconst (?x8) 0)))))))))))
  ((icmp ne (ctz ?x) (?op9 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (member ?op9 '(f16const f32const f64const f128const))
       (block c14
         (when-let* ((?x12 (match-ty-vec128 ?ty0)))
           (when-let* ((?x13 (match-ty-int (lane-type ?x12))))
             (when (u64-lt-eq 1 (ty-umax ?x13))
               (yield-rewrite (icmp eq (band ?x (splat (?x12) (iconst (?x13) 1))) (vconst (?ty0) 0)))))
           (return-from c14))
         (when (eq ?ty0 'i128)
           (when (u64-lt-eq 1 (ty-umax 'i64))
             (yield-rewrite
               (icmp eq (band ?x (uextend i128 (iconst i64 1))) (uextend i128 (iconst i64 0)))))
           (return-from c14))
         (when-let* ((?x14 (match-ty-int ?ty0))
                     (?x15 (match-fits-in-64 ?x14)))
           (when (u64-lt-eq 1 (ty-umax ?x15))
             (block c24
               (when (eq ?ty0 'i128)
                 (yield-rewrite (icmp eq (band ?x (iconst (?x15) 1)) (uextend i128 (iconst i64 0))))
                 (return-from c24))
               (when-let* ((?x16 (match-fits-in-64 ?ty0)))
                 (yield-rewrite (icmp eq (band ?x (iconst (?x15) 1)) (iconst (?x16) 0)))))))))))

  ;; ISLE: (rule (simplify (eq result_ty (clz x_ty X) (all_zero _))) (slt result_ty X (all_zero x_ty)))
  ((icmp eq (clz ?x) (?op2 ?t1 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (member ?op2 '(iconst vconst))
       (block c0
         (when-let* ((?x4 (match-ty-vector ?ty0)))
           (yield-rewrite (icmp slt ?x (vconst (?x4) 0)))
           (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (icmp slt ?x (f128const 0))) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (icmp slt ?x (f64const 0))) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (icmp slt ?x (f32const 0))) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (icmp slt ?x (f16const 0))) (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c6
             (when (eq ?x5 'i128)
               (yield-rewrite (icmp slt ?x (uextend i128 (iconst i64 0))))
               (return-from c6))
             (when-let* ((?x6 (match-fits-in-64 ?x5))) (yield-rewrite (icmp slt ?x (iconst (?x6) 0))))))))))
  ((icmp eq (clz ?x) (?op7 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (member ?op7 '(f16const f32const f64const f128const))
       (block c10
         (when-let* ((?x10 (match-ty-vector ?ty0)))
           (yield-rewrite (icmp slt ?x (vconst (?x10) 0)))
           (return-from c10))
         (when (eq ?ty0 'f128) (yield-rewrite (icmp slt ?x (f128const 0))) (return-from c10))
         (when (eq ?ty0 'f64) (yield-rewrite (icmp slt ?x (f64const 0))) (return-from c10))
         (when (eq ?ty0 'f32) (yield-rewrite (icmp slt ?x (f32const 0))) (return-from c10))
         (when (eq ?ty0 'f16) (yield-rewrite (icmp slt ?x (f16const 0))) (return-from c10))
         (when-let* ((?x11 (match-ty-int ?ty0)))
           (block c16
             (when (eq ?x11 'i128)
               (yield-rewrite (icmp slt ?x (uextend i128 (iconst i64 0))))
               (return-from c16))
             (when-let* ((?x12 (match-fits-in-64 ?x11)))
               (yield-rewrite (icmp slt ?x (iconst (?x12) 0))))))))))

  ;; ISLE: (rule (simplify (ne result_ty (clz x_ty X) (all_zero _))) (sge result_ty X (all_zero x_ty)))
  ((icmp ne (clz ?x) (?op2 ?t1 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (member ?op2 '(iconst vconst))
       (block c0
         (when-let* ((?x4 (match-ty-vector ?ty0)))
           (yield-rewrite (icmp sge ?x (vconst (?x4) 0)))
           (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (icmp sge ?x (f128const 0))) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (icmp sge ?x (f64const 0))) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (icmp sge ?x (f32const 0))) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (icmp sge ?x (f16const 0))) (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c6
             (when (eq ?x5 'i128)
               (yield-rewrite (icmp sge ?x (uextend i128 (iconst i64 0))))
               (return-from c6))
             (when-let* ((?x6 (match-fits-in-64 ?x5))) (yield-rewrite (icmp sge ?x (iconst (?x6) 0))))))))))
  ((icmp ne (clz ?x) (?op7 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (member ?op7 '(f16const f32const f64const f128const))
       (block c10
         (when-let* ((?x10 (match-ty-vector ?ty0)))
           (yield-rewrite (icmp sge ?x (vconst (?x10) 0)))
           (return-from c10))
         (when (eq ?ty0 'f128) (yield-rewrite (icmp sge ?x (f128const 0))) (return-from c10))
         (when (eq ?ty0 'f64) (yield-rewrite (icmp sge ?x (f64const 0))) (return-from c10))
         (when (eq ?ty0 'f32) (yield-rewrite (icmp sge ?x (f32const 0))) (return-from c10))
         (when (eq ?ty0 'f16) (yield-rewrite (icmp sge ?x (f16const 0))) (return-from c10))
         (when-let* ((?x11 (match-ty-int ?ty0)))
           (block c16
             (when (eq ?x11 'i128)
               (yield-rewrite (icmp sge ?x (uextend i128 (iconst i64 0))))
               (return-from c16))
             (when-let* ((?x12 (match-fits-in-64 ?x11)))
               (yield-rewrite (icmp sge ?x (iconst (?x12) 0))))))))))

  ;; ISLE: (rule (simplify_skeleton (brif (ctz x_ty X) _ _)) (replace_branch_cond (eq $I8 (band x_ty X
  ;; ISLE:     (iconst_u x_ty 1)) (all_zero x_ty))))
  ((brif (ctz ?x) ?_1 ?_2)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x3 (match-ty-vec128 ?ty0)))
         (when-let* ((?x4 (match-ty-int (lane-type ?x3))))
           (when (u64-lt-eq 1 (ty-umax ?x4))
             (yield-rewrite
               (brif (icmp eq (band ?x (splat (?x3) (iconst (?x4) 1))) (vconst (?ty0) 0)) ?_1 ?_2))))
         (return-from c0))
       (when (eq ?ty0 'i128)
         (when (u64-lt-eq 1 (ty-umax 'i64))
           (yield-rewrite
             (brif (icmp eq (band ?x (uextend i128 (iconst i64 1))) (uextend i128 (iconst i64 0))) ?_1 ?_2)))
         (return-from c0))
       (when-let* ((?x5 (match-ty-int ?ty0))
                   (?x6 (match-fits-in-64 ?x5)))
         (when (u64-lt-eq 1 (ty-umax ?x6))
           (block c10
             (when (eq ?ty0 'i128)
               (yield-rewrite
                 (brif (icmp eq (band ?x (iconst (?x6) 1)) (uextend i128 (iconst i64 0))) ?_1 ?_2))
               (return-from c10))
             (when-let* ((?x7 (match-fits-in-64 ?ty0)))
               (yield-rewrite (brif (icmp eq (band ?x (iconst (?x6) 1)) (iconst (?x7) 0)) ?_1 ?_2)))))))))

  ;; ISLE: (rule (simplify_skeleton (brif (clz x_ty X) _ _)) (replace_branch_cond (sge $I8 X (all_zero
  ;; ISLE:     x_ty))))
  ((brif (clz ?x) ?_1 ?_2)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x3 (match-ty-vector ?ty0)))
         (yield-rewrite (brif (icmp sge ?x (vconst (?x3) 0)) ?_1 ?_2))
         (return-from c0))
       (when (eq ?ty0 'f128)
         (yield-rewrite (brif (icmp sge ?x (f128const 0)) ?_1 ?_2))
         (return-from c0))
       (when (eq ?ty0 'f64)
         (yield-rewrite (brif (icmp sge ?x (f64const 0)) ?_1 ?_2))
         (return-from c0))
       (when (eq ?ty0 'f32)
         (yield-rewrite (brif (icmp sge ?x (f32const 0)) ?_1 ?_2))
         (return-from c0))
       (when (eq ?ty0 'f16)
         (yield-rewrite (brif (icmp sge ?x (f16const 0)) ?_1 ?_2))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty0)))
         (block c6
           (when (eq ?x4 'i128)
             (yield-rewrite (brif (icmp sge ?x (uextend i128 (iconst i64 0))) ?_1 ?_2))
             (return-from c6))
           (when-let* ((?x5 (match-fits-in-64 ?x4)))
             (yield-rewrite (brif (icmp sge ?x (iconst (?x5) 0)) ?_1 ?_2))))))))

  ;; ISLE: (rule (simplify_skeleton (brif (ireduce _ (ctz x_ty x)) _ _)) (replace_branch_cond (eq $I8 (band
  ;; ISLE:     x_ty x (iconst_u x_ty 1)) (all_zero x_ty))))
  ((brif (ireduce ?t0 (ctz ?x)) ?_2 ?_3)
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (block c0
       (when-let* ((?x4 (match-ty-vec128 ?ty1)))
         (when-let* ((?x5 (match-ty-int (lane-type ?x4))))
           (when (u64-lt-eq 1 (ty-umax ?x5))
             (yield-rewrite
               (brif (icmp eq (band ?x (splat (?x4) (iconst (?x5) 1))) (vconst (?ty1) 0)) ?_2 ?_3))))
         (return-from c0))
       (when (eq ?ty1 'i128)
         (when (u64-lt-eq 1 (ty-umax 'i64))
           (yield-rewrite
             (brif (icmp eq (band ?x (uextend i128 (iconst i64 1))) (uextend i128 (iconst i64 0))) ?_2 ?_3)))
         (return-from c0))
       (when-let* ((?x6 (match-ty-int ?ty1))
                   (?x7 (match-fits-in-64 ?x6)))
         (when (u64-lt-eq 1 (ty-umax ?x7))
           (block c10
             (when (eq ?ty1 'i128)
               (yield-rewrite
                 (brif (icmp eq (band ?x (iconst (?x7) 1)) (uextend i128 (iconst i64 0))) ?_2 ?_3))
               (return-from c10))
             (when-let* ((?x8 (match-fits-in-64 ?ty1)))
               (yield-rewrite (brif (icmp eq (band ?x (iconst (?x7) 1)) (iconst (?x8) 0)) ?_2 ?_3)))))))))

  ;; ISLE: (rule (simplify_skeleton (brif (ireduce _ (clz x_ty x)) _ _)) (replace_branch_cond (sge $I8 x
  ;; ISLE:     (all_zero x_ty))))
  ((brif (ireduce ?t0 (clz ?x)) ?_2 ?_3)
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (block c0
       (when-let* ((?x4 (match-ty-vector ?ty1)))
         (yield-rewrite (brif (icmp sge ?x (vconst (?x4) 0)) ?_2 ?_3))
         (return-from c0))
       (when (eq ?ty1 'f128)
         (yield-rewrite (brif (icmp sge ?x (f128const 0)) ?_2 ?_3))
         (return-from c0))
       (when (eq ?ty1 'f64)
         (yield-rewrite (brif (icmp sge ?x (f64const 0)) ?_2 ?_3))
         (return-from c0))
       (when (eq ?ty1 'f32)
         (yield-rewrite (brif (icmp sge ?x (f32const 0)) ?_2 ?_3))
         (return-from c0))
       (when (eq ?ty1 'f16)
         (yield-rewrite (brif (icmp sge ?x (f16const 0)) ?_2 ?_3))
         (return-from c0))
       (when-let* ((?x5 (match-ty-int ?ty1)))
         (block c6
           (when (eq ?x5 'i128)
             (yield-rewrite (brif (icmp sge ?x (uextend i128 (iconst i64 0))) ?_2 ?_3))
             (return-from c6))
           (when-let* ((?x6 (match-fits-in-64 ?x5)))
             (yield-rewrite (brif (icmp sge ?x (iconst (?x6) 0)) ?_2 ?_3))))))))

  ;; ISLE: (rule (simplify (eq ty (bnot cty x) x)) (subsume (all_zero ty)))
  ((icmp eq (bnot ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (ne ty (bnot cty x) x)) (subsume (cmp_true ty)))
  ((icmp ne (bnot ?x) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (uge rty x (isub ty x y))) (uge rty x y))
  ((icmp uge ?x (isub ?x ?y))
   (icmp uge ?x ?y))

  ;; ISLE: (rule (simplify (ult rty x (isub ty x y))) (ult rty x y))
  ((icmp ult ?x (isub ?x ?y))
   (icmp ult ?x ?y))

  ;; ISLE: (rule (simplify (uge rty x (ushr ty x y))) (cmp_true rty))
  ((icmp uge ?x (ushr ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (ule rty (ushr ty x y) x)) (cmp_true rty))
  ((icmp ule (ushr ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (ugt rty (ushr ty x y) x)) (subsume (all_zero rty)))
  ((icmp ugt (ushr ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (ult rty x (ushr ty x y))) (subsume (all_zero rty)))
  ((icmp ult ?x (ushr ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (sgt ty (smin cty x y) (smax cty x y))) (all_zero ty))
  ((icmp sgt (smin ?x ?y) (smax ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (ugt ty (umin cty x y) (umax cty x y))) (all_zero ty))
  ((icmp ugt (umin ?x ?y) (umax ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty1))) (yield-rewrite (vconst (?x2) 0)) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty1))) (yield-rewrite (iconst (?x3) 0))))))

  ;; ISLE: (rule (simplify (sle ty (smin cty x y) (smax cty x y))) (cmp_true ty))
  ((icmp sle (smin ?x ?y) (smax ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (sle ty (smin cty x y) (smax cty y x))) (cmp_true ty))
  ((icmp sle (smin ?x ?y) (smax ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (ule ty (umin cty x y) (umax cty x y))) (cmp_true ty))
  ((icmp ule (umin ?x ?y) (umax ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (ule ty (umin cty x y) (umax cty y x))) (cmp_true ty))
  ((icmp ule (umin ?x ?y) (umax ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty1)))
         (let* ((?ty (lane-type ?x2))
                (?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?ty)))
                (?c_reextended (i64-sextend-u64 ?ty ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x2) (iconst (?ty) (?v3)))))))
         (return-from c0))
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (iconst (?x4) 1)))))))

  ;; ISLE: (rule (simplify (eq ty (smin cty x y) (smax cty x y))) (eq ty x y))
  ((icmp eq (smin ?x ?y) (smax ?x ?y))
   (icmp eq ?x ?y))

  ;; ISLE: (rule (simplify (eq ty (smin cty x y) (smax cty y x))) (eq ty x y))
  ((icmp eq (smin ?x ?y) (smax ?y ?x))
   (icmp eq ?x ?y))

  ;; ISLE: (rule (simplify (ne ty (smin cty x y) (smax cty x y))) (ne ty x y))
  ((icmp ne (smin ?x ?y) (smax ?x ?y))
   (icmp ne ?x ?y))

  ;; ISLE: (rule (simplify (ne ty (smin cty x y) (smax cty y x))) (ne ty x y))
  ((icmp ne (smin ?x ?y) (smax ?y ?x))
   (icmp ne ?x ?y))

  ;; ISLE: (rule (simplify (eq ty (isub cty x y) (all_zero cty))) (eq ty x y))
  ((icmp eq (isub ?x ?y) (?op2 (?cty1) 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?cty1 ?ty0) (member ?op2 '(iconst vconst))) (yield-rewrite (icmp eq ?x ?y)))))
  ((icmp eq (isub ?x ?y) (f16const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f16 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))
  ((icmp eq (isub ?x ?y) (f32const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f32 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))
  ((icmp eq (isub ?x ?y) (f64const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f64 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))
  ((icmp eq (isub ?x ?y) (f128const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f128 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))

  ;; ISLE: (rule (simplify (ne ty (isub cty x y) (all_zero cty))) (ne ty x y))
  ((icmp ne (isub ?x ?y) (?op2 (?cty1) 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?cty1 ?ty0) (member ?op2 '(iconst vconst))) (yield-rewrite (icmp ne ?x ?y)))))
  ((icmp ne (isub ?x ?y) (f16const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f16 ?ty0) (yield-rewrite (icmp ne ?x ?y)))))
  ((icmp ne (isub ?x ?y) (f32const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f32 ?ty0) (yield-rewrite (icmp ne ?x ?y)))))
  ((icmp ne (isub ?x ?y) (f64const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f64 ?ty0) (yield-rewrite (icmp ne ?x ?y)))))
  ((icmp ne (isub ?x ?y) (f128const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f128 ?ty0) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (eq ty (bxor cty x y) (all_zero cty))) (eq ty x y))
  ((icmp eq (bxor ?x ?y) (?op2 (?cty1) 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?cty1 ?ty0) (member ?op2 '(iconst vconst))) (yield-rewrite (icmp eq ?x ?y)))))
  ((icmp eq (bxor ?x ?y) (f16const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f16 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))
  ((icmp eq (bxor ?x ?y) (f32const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f32 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))
  ((icmp eq (bxor ?x ?y) (f64const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f64 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))
  ((icmp eq (bxor ?x ?y) (f128const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f128 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))

  ;; ISLE: (rule (simplify (ne ty (bxor cty x y) (all_zero cty))) (ne ty x y))
  ((icmp ne (bxor ?x ?y) (?op2 (?cty1) 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?cty1 ?ty0) (member ?op2 '(iconst vconst))) (yield-rewrite (icmp ne ?x ?y)))))
  ((icmp ne (bxor ?x ?y) (f16const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f16 ?ty0) (yield-rewrite (icmp ne ?x ?y)))))
  ((icmp ne (bxor ?x ?y) (f32const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f32 ?ty0) (yield-rewrite (icmp ne ?x ?y)))))
  ((icmp ne (bxor ?x ?y) (f64const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f64 ?ty0) (yield-rewrite (icmp ne ?x ?y)))))
  ((icmp ne (bxor ?x ?y) (f128const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f128 ?ty0) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (eq ty (bxor cty x y) x)) (eq ty y (all_zero cty)))
  ((icmp eq (bxor ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty0)))
         (yield-rewrite (icmp eq ?y (vconst (?x2) 0)))
         (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (icmp eq ?y (f128const 0))) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (icmp eq ?y (f64const 0))) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (icmp eq ?y (f32const 0))) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (icmp eq ?y (f16const 0))) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty0)))
         (block c6
           (when (eq ?x3 'i128)
             (yield-rewrite (icmp eq ?y (uextend i128 (iconst i64 0))))
             (return-from c6))
           (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (icmp eq ?y (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (ne ty (iadd cty x y) x)) (ne ty y (all_zero cty)))
  ((icmp ne (iadd ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (block c0
       (when-let* ((?x2 (match-ty-vector ?ty0)))
         (yield-rewrite (icmp ne ?y (vconst (?x2) 0)))
         (return-from c0))
       (when (eq ?ty0 'f128) (yield-rewrite (icmp ne ?y (f128const 0))) (return-from c0))
       (when (eq ?ty0 'f64) (yield-rewrite (icmp ne ?y (f64const 0))) (return-from c0))
       (when (eq ?ty0 'f32) (yield-rewrite (icmp ne ?y (f32const 0))) (return-from c0))
       (when (eq ?ty0 'f16) (yield-rewrite (icmp ne ?y (f16const 0))) (return-from c0))
       (when-let* ((?x3 (match-ty-int ?ty0)))
         (block c6
           (when (eq ?x3 'i128)
             (yield-rewrite (icmp ne ?y (uextend i128 (iconst i64 0))))
             (return-from c6))
           (when-let* ((?x4 (match-fits-in-64 ?x3))) (yield-rewrite (icmp ne ?y (iconst (?x4) 0)))))))))

  ;; ISLE: (rule (simplify (ne ty (ineg cty x) (ineg cty y))) (ne ty x y))
  ((icmp ne (ineg ?x) (ineg ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (sgt ty (sshr cty x y) (iconst_s cty -1))) (subsume (sge ty x (all_zero cty))))
  ((icmp sgt (sshr ?x ?y) (iconst (?cty1) (?imm2)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?cty1 ?ty0) (eql (i64-sextend-imm64 ?cty1 ?imm2) -1))
       (block c0
         (when-let* ((?x4 (match-ty-vector ?ty0)))
           (yield-rewrite (icmp sge ?x (vconst (?x4) 0)))
           (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (icmp sge ?x (f128const 0))) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (icmp sge ?x (f64const 0))) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (icmp sge ?x (f32const 0))) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (icmp sge ?x (f16const 0))) (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c6
             (when (eq ?x5 'i128)
               (yield-rewrite (icmp sge ?x (uextend i128 (iconst i64 0))))
               (return-from c6))
             (when-let* ((?x6 (match-fits-in-64 ?x5))) (yield-rewrite (icmp sge ?x (iconst (?x6) 0))))))))))

  ;; ISLE: (rule (simplify (sge ty (sshr cty x y) (all_zero cty))) (subsume (sge ty x (all_zero cty))))
  ((icmp sge (sshr ?x ?y) (?op2 (?cty1) 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?cty1 ?ty0) (member ?op2 '(iconst vconst)))
       (block c0
         (when-let* ((?x4 (match-ty-vector ?ty0)))
           (yield-rewrite (icmp sge ?x (vconst (?x4) 0)))
           (return-from c0))
         (when (eq ?ty0 'f128) (yield-rewrite (icmp sge ?x (f128const 0))) (return-from c0))
         (when (eq ?ty0 'f64) (yield-rewrite (icmp sge ?x (f64const 0))) (return-from c0))
         (when (eq ?ty0 'f32) (yield-rewrite (icmp sge ?x (f32const 0))) (return-from c0))
         (when (eq ?ty0 'f16) (yield-rewrite (icmp sge ?x (f16const 0))) (return-from c0))
         (when-let* ((?x5 (match-ty-int ?ty0)))
           (block c6
             (when (eq ?x5 'i128)
               (yield-rewrite (icmp sge ?x (uextend i128 (iconst i64 0))))
               (return-from c6))
             (when-let* ((?x6 (match-fits-in-64 ?x5))) (yield-rewrite (icmp sge ?x (iconst (?x6) 0))))))))))
  ((icmp sge (sshr ?x ?y) (f16const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql 'f16 ?ty0)
       (block c10
         (when-let* ((?x8 (match-ty-vector ?ty0)))
           (yield-rewrite (icmp sge ?x (vconst (?x8) 0)))
           (return-from c10))
         (when (eq ?ty0 'f128) (yield-rewrite (icmp sge ?x (f128const 0))) (return-from c10))
         (when (eq ?ty0 'f64) (yield-rewrite (icmp sge ?x (f64const 0))) (return-from c10))
         (when (eq ?ty0 'f32) (yield-rewrite (icmp sge ?x (f32const 0))) (return-from c10))
         (when (eq ?ty0 'f16) (yield-rewrite (icmp sge ?x (f16const 0))) (return-from c10))
         (when-let* ((?x9 (match-ty-int ?ty0)))
           (block c16
             (when (eq ?x9 'i128)
               (yield-rewrite (icmp sge ?x (uextend i128 (iconst i64 0))))
               (return-from c16))
             (when-let* ((?x10 (match-fits-in-64 ?x9)))
               (yield-rewrite (icmp sge ?x (iconst (?x10) 0))))))))))
  ((icmp sge (sshr ?x ?y) (f32const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql 'f32 ?ty0)
       (block c20
         (when-let* ((?x12 (match-ty-vector ?ty0)))
           (yield-rewrite (icmp sge ?x (vconst (?x12) 0)))
           (return-from c20))
         (when (eq ?ty0 'f128) (yield-rewrite (icmp sge ?x (f128const 0))) (return-from c20))
         (when (eq ?ty0 'f64) (yield-rewrite (icmp sge ?x (f64const 0))) (return-from c20))
         (when (eq ?ty0 'f32) (yield-rewrite (icmp sge ?x (f32const 0))) (return-from c20))
         (when (eq ?ty0 'f16) (yield-rewrite (icmp sge ?x (f16const 0))) (return-from c20))
         (when-let* ((?x13 (match-ty-int ?ty0)))
           (block c26
             (when (eq ?x13 'i128)
               (yield-rewrite (icmp sge ?x (uextend i128 (iconst i64 0))))
               (return-from c26))
             (when-let* ((?x14 (match-fits-in-64 ?x13)))
               (yield-rewrite (icmp sge ?x (iconst (?x14) 0))))))))))
  ((icmp sge (sshr ?x ?y) (f64const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql 'f64 ?ty0)
       (block c30
         (when-let* ((?x16 (match-ty-vector ?ty0)))
           (yield-rewrite (icmp sge ?x (vconst (?x16) 0)))
           (return-from c30))
         (when (eq ?ty0 'f128) (yield-rewrite (icmp sge ?x (f128const 0))) (return-from c30))
         (when (eq ?ty0 'f64) (yield-rewrite (icmp sge ?x (f64const 0))) (return-from c30))
         (when (eq ?ty0 'f32) (yield-rewrite (icmp sge ?x (f32const 0))) (return-from c30))
         (when (eq ?ty0 'f16) (yield-rewrite (icmp sge ?x (f16const 0))) (return-from c30))
         (when-let* ((?x17 (match-ty-int ?ty0)))
           (block c36
             (when (eq ?x17 'i128)
               (yield-rewrite (icmp sge ?x (uextend i128 (iconst i64 0))))
               (return-from c36))
             (when-let* ((?x18 (match-fits-in-64 ?x17)))
               (yield-rewrite (icmp sge ?x (iconst (?x18) 0))))))))))
  ((icmp sge (sshr ?x ?y) (f128const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql 'f128 ?ty0)
       (block c40
         (when-let* ((?x20 (match-ty-vector ?ty0)))
           (yield-rewrite (icmp sge ?x (vconst (?x20) 0)))
           (return-from c40))
         (when (eq ?ty0 'f128) (yield-rewrite (icmp sge ?x (f128const 0))) (return-from c40))
         (when (eq ?ty0 'f64) (yield-rewrite (icmp sge ?x (f64const 0))) (return-from c40))
         (when (eq ?ty0 'f32) (yield-rewrite (icmp sge ?x (f32const 0))) (return-from c40))
         (when (eq ?ty0 'f16) (yield-rewrite (icmp sge ?x (f16const 0))) (return-from c40))
         (when-let* ((?x21 (match-ty-int ?ty0)))
           (block c46
             (when (eq ?x21 'i128)
               (yield-rewrite (icmp sge ?x (uextend i128 (iconst i64 0))))
               (return-from c46))
             (when-let* ((?x22 (match-fits-in-64 ?x21)))
               (yield-rewrite (icmp sge ?x (iconst (?x22) 0))))))))))

  ;; ISLE: (rule (simplify (eq ty (rotl cty x k) (rotl cty y k))) (subsume (eq ty x y)))
  ((icmp eq (rotl ?x ?k) (rotl ?y ?k))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))

  ;; ISLE: (rule (simplify (band rty (sge rty x (all_zero ty)) (slt rty x n @ (iconst_s (ty_int ty)
  ;; ISLE:     limit)))) (if-let true (i64_gt limit 0)) (ult rty x n))
  ((band (icmp sge ?x (?op0 (?ty) 0)) (icmp slt ?x (iconst (?k2) (?imm4))))
   :eval
   (when (member ?op0 '(iconst vconst))
     (when-let* ((?ty1 (ty-as-truthy ?ty))
                 (?x3 (match-ty-int ?k2)))
       (when (eql ?x3 ?ty)
         (let ((?limit (i64-sextend-imm64 ?k2 ?imm4)))
           (when-let* ((?ty5 (ty-as-truthy ?k2)))
             (when (and (eql ?ty5 ?ty1) (i64-gt ?limit 0))
               (yield-rewrite (icmp ult ?x (iconst (?k2) (?imm4)))))))))))
  ((band (icmp sge ?x (?op6 0)) (icmp slt ?x (iconst (?k9) (?imm11))))
   :eval
   (when (member ?op6 '(f16const f32const f64const f128const))
     (let ((?ty7 (fixed-clif-type ?op6)))
       (when-let* ((?ty8 (ty-as-truthy ?ty7))
                   (?x10 (match-ty-int ?k9)))
         (when (eql ?x10 ?ty7)
           (let ((?limit (i64-sextend-imm64 ?k9 ?imm11)))
             (when-let* ((?ty12 (ty-as-truthy ?k9)))
               (when (and (eql ?ty12 ?ty8) (i64-gt ?limit 0))
                 (yield-rewrite (icmp ult ?x (iconst (?k9) (?imm11))))))))))))

  ;; ISLE: (rule (simplify (band rty (slt rty x n @ (iconst_s (ty_int ty) limit)) (sge rty x (all_zero
  ;; ISLE:     ty)))) (if-let true (i64_gt limit 0)) (ult rty x n))
  ((band (icmp slt ?x (iconst (?k0) (?imm2))) (icmp sge ?x (?op5 (?ty4) 0)))
   :eval
   (when-let* ((?x1 (match-ty-int ?k0)))
     (let ((?limit (i64-sextend-imm64 ?k0 ?imm2)))
       (when-let* ((?ty3 (ty-as-truthy ?k0)))
         (when (and (eql ?ty4 ?x1) (member ?op5 '(iconst vconst)))
           (when-let* ((?ty6 (ty-as-truthy ?ty4)))
             (when (and (eql ?ty6 ?ty3) (i64-gt ?limit 0))
               (yield-rewrite (icmp ult ?x (iconst (?k0) (?imm2)))))))))))
  ((band (icmp slt ?x (iconst (?k0) (?imm2))) (icmp sge ?x (f16const 0)))
   :eval
   (when-let* ((?x1 (match-ty-int ?k0)))
     (let ((?limit (i64-sextend-imm64 ?k0 ?imm2)))
       (when-let* ((?ty3 (ty-as-truthy ?k0)))
         (when (and (eql 'f16 ?x1) (eql 'i8 ?ty3) (i64-gt ?limit 0))
           (yield-rewrite (icmp ult ?x (iconst (?k0) (?imm2)))))))))
  ((band (icmp slt ?x (iconst (?k0) (?imm2))) (icmp sge ?x (f32const 0)))
   :eval
   (when-let* ((?x1 (match-ty-int ?k0)))
     (let ((?limit (i64-sextend-imm64 ?k0 ?imm2)))
       (when-let* ((?ty3 (ty-as-truthy ?k0)))
         (when (and (eql 'f32 ?x1) (eql 'i8 ?ty3) (i64-gt ?limit 0))
           (yield-rewrite (icmp ult ?x (iconst (?k0) (?imm2)))))))))
  ((band (icmp slt ?x (iconst (?k0) (?imm2))) (icmp sge ?x (f64const 0)))
   :eval
   (when-let* ((?x1 (match-ty-int ?k0)))
     (let ((?limit (i64-sextend-imm64 ?k0 ?imm2)))
       (when-let* ((?ty3 (ty-as-truthy ?k0)))
         (when (and (eql 'f64 ?x1) (eql 'i8 ?ty3) (i64-gt ?limit 0))
           (yield-rewrite (icmp ult ?x (iconst (?k0) (?imm2)))))))))
  ((band (icmp slt ?x (iconst (?k0) (?imm2))) (icmp sge ?x (f128const 0)))
   :eval
   (when-let* ((?x1 (match-ty-int ?k0)))
     (let ((?limit (i64-sextend-imm64 ?k0 ?imm2)))
       (when-let* ((?ty3 (ty-as-truthy ?k0)))
         (when (and (eql 'f128 ?x1) (eql 'i8 ?ty3) (i64-gt ?limit 0))
           (yield-rewrite (icmp ult ?x (iconst (?k0) (?imm2)))))))))

  ;; ISLE: (rule (simplify (eq rty x (band (ty_int ty) (iadd ty x (ushr ty y (iconst_u _ shift))) (iconst_s
  ;; ISLE:     ty mask)))) (if-let true (i64_is_negative_power_of_two mask)) (if-let bits
  ;; ISLE:     (i64_trailing_zeros mask)) (if-let true (u32_lt bits (ty_bits ty))) (if-let true (u64_eq
  ;; ISLE:     (u64_and shift (ty_shift_mask ty)) (u64_sub (ty_bits_u64 ty) bits))) (subsume (eq rty (band
  ;; ISLE:     ty x (iconst_s ty (i64_wrapping_sub (i64_wrapping_neg mask) 1))) (all_zero ty))))
  ((icmp eq ?x (band (iadd ?x (ushr ?y (iconst ?t0 (?shift)))) (iconst (?ty2) (?imm3))))
   :eval
   (when-let* ((?ty1 (clif-type ?y)))
     (when (eql ?ty2 ?ty1)
       (let ((?mask (i64-sextend-imm64 ?ty2 ?imm3)))
         (when-let* ((?x4 (match-ty-int ?ty1)))
           (when (and (eql ?x4 ?ty1) (i64-is-negative-power-of-two ?mask))
             (let ((?bits (i64-trailing-zeros ?mask)))
               (when (and (u32-lt ?bits (ty-bits ?ty1)) (u64-eq (u64-and ?shift (ty-shift-mask ?ty1)) (u64-sub (ty-bits-u64 ?ty1) ?bits)))
                 (block c0
                   (when (eq ?ty1 'i128)
                     (let ((?c (i64-wrapping-sub (i64-wrapping-neg ?mask) 1)))
                       (let* ((?c_masked (u64-and (i64-cast-unsigned ?c) (ty-umax 'i64)))
                              (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                         (when (i64-eq ?c ?c_reextended)
                           (let ((?v6 (imm64 ?c_masked)))
                             (yield-rewrite
                               (icmp eq (band ?x (sextend i128 (iconst i64 (?v6)))) (uextend i128 (iconst i64 0)))))))
                       (return-from c0)))
                   (when-let* ((?x7 (match-fits-in-64 ?ty1)))
                     (let* ((?c (i64-wrapping-sub (i64-wrapping-neg ?mask) 1))
                            (?c_masked (u64-and (i64-cast-unsigned ?c) (ty-umax ?x7)))
                            (?c_reextended (i64-sextend-u64 ?x7 ?c_masked)))
                       (when (i64-eq ?c ?c_reextended)
                         (let ((?v8 (imm64 ?c_masked)))
                           (yield-rewrite (icmp eq (band ?x (iconst (?x7) (?v8))) (iconst (?ty1) 0))))))))))))))))

  ;; ISLE: (rule (simplify (eq rty x (band (ty_int ty) (iadd ty (ushr ty y (iconst_u _ shift)) x) (iconst_s
  ;; ISLE:     ty mask)))) (if-let true (i64_is_negative_power_of_two mask)) (if-let bits
  ;; ISLE:     (i64_trailing_zeros mask)) (if-let true (u32_lt bits (ty_bits ty))) (if-let true (u64_eq
  ;; ISLE:     (u64_and shift (ty_shift_mask ty)) (u64_sub (ty_bits_u64 ty) bits))) (subsume (eq rty (band
  ;; ISLE:     ty x (iconst_s ty (i64_wrapping_sub (i64_wrapping_neg mask) 1))) (all_zero ty))))
  ((icmp eq ?x (band (iadd (ushr ?y (iconst ?t0 (?shift))) ?x) (iconst (?ty2) (?imm3))))
   :eval
   (when-let* ((?ty1 (clif-type ?y)))
     (when (eql ?ty2 ?ty1)
       (let ((?mask (i64-sextend-imm64 ?ty2 ?imm3)))
         (when-let* ((?x4 (match-ty-int ?ty1)))
           (when (and (eql ?x4 ?ty1) (i64-is-negative-power-of-two ?mask))
             (let ((?bits (i64-trailing-zeros ?mask)))
               (when (and (u32-lt ?bits (ty-bits ?ty1)) (u64-eq (u64-and ?shift (ty-shift-mask ?ty1)) (u64-sub (ty-bits-u64 ?ty1) ?bits)))
                 (block c0
                   (when (eq ?ty1 'i128)
                     (let ((?c (i64-wrapping-sub (i64-wrapping-neg ?mask) 1)))
                       (let* ((?c_masked (u64-and (i64-cast-unsigned ?c) (ty-umax 'i64)))
                              (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                         (when (i64-eq ?c ?c_reextended)
                           (let ((?v6 (imm64 ?c_masked)))
                             (yield-rewrite
                               (icmp eq (band ?x (sextend i128 (iconst i64 (?v6)))) (uextend i128 (iconst i64 0)))))))
                       (return-from c0)))
                   (when-let* ((?x7 (match-fits-in-64 ?ty1)))
                     (let* ((?c (i64-wrapping-sub (i64-wrapping-neg ?mask) 1))
                            (?c_masked (u64-and (i64-cast-unsigned ?c) (ty-umax ?x7)))
                            (?c_reextended (i64-sextend-u64 ?x7 ?c_masked)))
                       (when (i64-eq ?c ?c_reextended)
                         (let ((?v8 (imm64 ?c_masked)))
                           (yield-rewrite (icmp eq (band ?x (iconst (?x7) (?v8))) (iconst (?ty1) 0))))))))))))))))

  ;; ISLE: (rule (simplify (eq rty (band (ty_int ty) (iadd ty x (ushr ty y (iconst_u _ shift))) (iconst_s
  ;; ISLE:     ty mask)) x)) (if-let true (i64_is_negative_power_of_two mask)) (if-let bits
  ;; ISLE:     (i64_trailing_zeros mask)) (if-let true (u32_lt bits (ty_bits ty))) (if-let true (u64_eq
  ;; ISLE:     (u64_and shift (ty_shift_mask ty)) (u64_sub (ty_bits_u64 ty) bits))) (subsume (eq rty (band
  ;; ISLE:     ty x (iconst_s ty (i64_wrapping_sub (i64_wrapping_neg mask) 1))) (all_zero ty))))
  ((icmp eq (band (iadd ?x (ushr ?y (iconst ?t0 (?shift)))) (iconst (?ty2) (?imm3))) ?x)
   :eval
   (when-let* ((?ty1 (clif-type ?y)))
     (when (eql ?ty2 ?ty1)
       (let ((?mask (i64-sextend-imm64 ?ty2 ?imm3)))
         (when-let* ((?x4 (match-ty-int ?ty1)))
           (when (and (eql ?x4 ?ty1) (i64-is-negative-power-of-two ?mask))
             (let ((?bits (i64-trailing-zeros ?mask)))
               (when (and (u32-lt ?bits (ty-bits ?ty1)) (u64-eq (u64-and ?shift (ty-shift-mask ?ty1)) (u64-sub (ty-bits-u64 ?ty1) ?bits)))
                 (block c0
                   (when (eq ?ty1 'i128)
                     (let ((?c (i64-wrapping-sub (i64-wrapping-neg ?mask) 1)))
                       (let* ((?c_masked (u64-and (i64-cast-unsigned ?c) (ty-umax 'i64)))
                              (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                         (when (i64-eq ?c ?c_reextended)
                           (let ((?v6 (imm64 ?c_masked)))
                             (yield-rewrite
                               (icmp eq (band ?x (sextend i128 (iconst i64 (?v6)))) (uextend i128 (iconst i64 0)))))))
                       (return-from c0)))
                   (when-let* ((?x7 (match-fits-in-64 ?ty1)))
                     (let* ((?c (i64-wrapping-sub (i64-wrapping-neg ?mask) 1))
                            (?c_masked (u64-and (i64-cast-unsigned ?c) (ty-umax ?x7)))
                            (?c_reextended (i64-sextend-u64 ?x7 ?c_masked)))
                       (when (i64-eq ?c ?c_reextended)
                         (let ((?v8 (imm64 ?c_masked)))
                           (yield-rewrite (icmp eq (band ?x (iconst (?x7) (?v8))) (iconst (?ty1) 0))))))))))))))))

  ;; ISLE: (rule (simplify (eq rty (band (ty_int ty) (iadd ty (ushr ty y (iconst_u _ shift)) x) (iconst_s
  ;; ISLE:     ty mask)) x)) (if-let true (i64_is_negative_power_of_two mask)) (if-let bits
  ;; ISLE:     (i64_trailing_zeros mask)) (if-let true (u32_lt bits (ty_bits ty))) (if-let true (u64_eq
  ;; ISLE:     (u64_and shift (ty_shift_mask ty)) (u64_sub (ty_bits_u64 ty) bits))) (subsume (eq rty (band
  ;; ISLE:     ty x (iconst_s ty (i64_wrapping_sub (i64_wrapping_neg mask) 1))) (all_zero ty))))
  ((icmp eq (band (iadd (ushr ?y (iconst ?t0 (?shift))) ?x) (iconst (?ty2) (?imm3))) ?x)
   :eval
   (when-let* ((?ty1 (clif-type ?y)))
     (when (eql ?ty2 ?ty1)
       (let ((?mask (i64-sextend-imm64 ?ty2 ?imm3)))
         (when-let* ((?x4 (match-ty-int ?ty1)))
           (when (and (eql ?x4 ?ty1) (i64-is-negative-power-of-two ?mask))
             (let ((?bits (i64-trailing-zeros ?mask)))
               (when (and (u32-lt ?bits (ty-bits ?ty1)) (u64-eq (u64-and ?shift (ty-shift-mask ?ty1)) (u64-sub (ty-bits-u64 ?ty1) ?bits)))
                 (block c0
                   (when (eq ?ty1 'i128)
                     (let ((?c (i64-wrapping-sub (i64-wrapping-neg ?mask) 1)))
                       (let* ((?c_masked (u64-and (i64-cast-unsigned ?c) (ty-umax 'i64)))
                              (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
                         (when (i64-eq ?c ?c_reextended)
                           (let ((?v6 (imm64 ?c_masked)))
                             (yield-rewrite
                               (icmp eq (band ?x (sextend i128 (iconst i64 (?v6)))) (uextend i128 (iconst i64 0)))))))
                       (return-from c0)))
                   (when-let* ((?x7 (match-fits-in-64 ?ty1)))
                     (let* ((?c (i64-wrapping-sub (i64-wrapping-neg ?mask) 1))
                            (?c_masked (u64-and (i64-cast-unsigned ?c) (ty-umax ?x7)))
                            (?c_reextended (i64-sextend-u64 ?x7 ?c_masked)))
                       (when (i64-eq ?c ?c_reextended)
                         (let ((?v8 (imm64 ?c_masked)))
                           (yield-rewrite (icmp eq (band ?x (iconst (?x7) (?v8))) (iconst (?ty1) 0))))))))))))))))

  ;; ISLE: (rule (simplify (bxor ty (eq ty x @ (value_type cty) y @ (value_type cty)) (iconst_u ty 1))) (ne
  ;; ISLE:     ty x y))
  ((bxor (icmp eq ?x ?y) (iconst (?ty3) 1))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0)
       (when-let* ((?ty2 (ty-as-truthy ?ty0))) (when (eql ?ty3 ?ty2) (yield-rewrite (icmp ne ?x ?y)))))))

  ;; ISLE: (rule (simplify (ugt ty x (isub cty x (iconst_u cty 1)))) (ne ty x (iconst_u cty 0)))
  ((icmp ugt ?x (isub ?x (iconst (?cty) 1)))
   :eval
   (block c0
     (when-let* ((?x1 (match-ty-vec128 ?cty)))
       (when-let* ((?x2 (match-ty-int (lane-type ?x1))))
         (yield-rewrite (icmp ne ?x (splat (?x1) (iconst (?x2) 0)))))
       (return-from c0))
     (when (eq ?cty 'i128)
       (yield-rewrite (icmp ne ?x (uextend i128 (iconst i64 0))))
       (return-from c0))
     (when-let* ((?x3 (match-ty-int ?cty))
                 (?x4 (match-fits-in-64 ?x3)))
       (yield-rewrite (icmp ne ?x (iconst (?x4) 0))))))

  ;; ISLE: (rule (simplify (ult ty (isub cty x (iconst_u cty 1)) x)) (ne ty x (iconst_u cty 0)))
  ((icmp ult (isub ?x (iconst (?cty) 1)) ?x)
   :eval
   (block c0
     (when-let* ((?x1 (match-ty-vec128 ?cty)))
       (when-let* ((?x2 (match-ty-int (lane-type ?x1))))
         (yield-rewrite (icmp ne ?x (splat (?x1) (iconst (?x2) 0)))))
       (return-from c0))
     (when (eq ?cty 'i128)
       (yield-rewrite (icmp ne ?x (uextend i128 (iconst i64 0))))
       (return-from c0))
     (when-let* ((?x3 (match-ty-int ?cty))
                 (?x4 (match-fits-in-64 ?x3)))
       (yield-rewrite (icmp ne ?x (iconst (?x4) 0))))))

  ;; ISLE: (rule (simplify (eq ty (rotr cty x k) (rotr cty y k))) (subsume (eq ty x y)))
  ((icmp eq (rotr ?x ?k) (rotr ?y ?k))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (icmp eq ?x ?y)))))

  ;; ISLE: (rule (simplify (bor ty (ne ty x (iconst_u cty 0)) (ne ty y (iconst_u cty 0)))) (ne ty (bor cty
  ;; ISLE:     x y) (all_zero cty)))
  ((bor (icmp ne ?x (iconst (?cty) 0)) (icmp ne ?y (iconst (?cty1) 0)))
   :eval
   (when-let* ((?ty0 (ty-as-truthy ?cty)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (ty-as-truthy ?cty1)))
         (when (eql ?ty2 ?ty0)
           (block c0
             (when-let* ((?x3 (match-ty-vector ?cty)))
               (yield-rewrite (icmp ne (bor ?x ?y) (vconst (?x3) 0)))
               (return-from c0))
             (when (eq ?cty 'f128)
               (yield-rewrite (icmp ne (bor ?x ?y) (f128const 0)))
               (return-from c0))
             (when (eq ?cty 'f64) (yield-rewrite (icmp ne (bor ?x ?y) (f64const 0))) (return-from c0))
             (when (eq ?cty 'f32) (yield-rewrite (icmp ne (bor ?x ?y) (f32const 0))) (return-from c0))
             (when (eq ?cty 'f16) (yield-rewrite (icmp ne (bor ?x ?y) (f16const 0))) (return-from c0))
             (when-let* ((?x4 (match-ty-int ?cty)))
               (block c6
                 (when (eq ?x4 'i128)
                   (yield-rewrite (icmp ne (bor ?x ?y) (uextend i128 (iconst i64 0))))
                   (return-from c6))
                 (when-let* ((?x5 (match-fits-in-64 ?x4)))
                   (yield-rewrite (icmp ne (bor ?x ?y) (iconst (?x5) 0))))))))))))

  ;; ISLE: (rule (simplify (band ty (eq ty x (iconst_u cty 0)) (eq ty y (iconst_u cty 0)))) (eq ty (bor cty
  ;; ISLE:     x y) (all_zero cty)))
  ((band (icmp eq ?x (iconst (?cty) 0)) (icmp eq ?y (iconst (?cty1) 0)))
   :eval
   (when-let* ((?ty0 (ty-as-truthy ?cty)))
     (when (eql ?cty1 ?cty)
       (when-let* ((?ty2 (ty-as-truthy ?cty1)))
         (when (eql ?ty2 ?ty0)
           (block c0
             (when-let* ((?x3 (match-ty-vector ?cty)))
               (yield-rewrite (icmp eq (bor ?x ?y) (vconst (?x3) 0)))
               (return-from c0))
             (when (eq ?cty 'f128)
               (yield-rewrite (icmp eq (bor ?x ?y) (f128const 0)))
               (return-from c0))
             (when (eq ?cty 'f64) (yield-rewrite (icmp eq (bor ?x ?y) (f64const 0))) (return-from c0))
             (when (eq ?cty 'f32) (yield-rewrite (icmp eq (bor ?x ?y) (f32const 0))) (return-from c0))
             (when (eq ?cty 'f16) (yield-rewrite (icmp eq (bor ?x ?y) (f16const 0))) (return-from c0))
             (when-let* ((?x4 (match-ty-int ?cty)))
               (block c6
                 (when (eq ?x4 'i128)
                   (yield-rewrite (icmp eq (bor ?x ?y) (uextend i128 (iconst i64 0))))
                   (return-from c6))
                 (when-let* ((?x5 (match-fits-in-64 ?x4)))
                   (yield-rewrite (icmp eq (bor ?x ?y) (iconst (?x5) 0)))))))))))))


;;;; Translated from Cranelift's cranelift/codegen/src/opts/remat.isle.

(defrw* remat
  ;; ISLE: (rule (simplify x @ (iadd _ (iconst _ _) _)) (remat x))
  ((iadd (iconst ?t0 ?_1) ?_2)
   (iadd (iconst ?t0 ?_1) ?_2))

  ;; ISLE: (rule (simplify x @ (iadd _ _ (iconst _ _))) (remat x))
  ((iadd ?_0 (iconst ?t1 ?_2))
   (iadd ?_0 (iconst ?t1 ?_2)))

  ;; ISLE: (rule (simplify x @ (isub _ (iconst _ _) _)) (remat x))
  ((isub (iconst ?t0 ?_1) ?_2)
   (isub (iconst ?t0 ?_1) ?_2))

  ;; ISLE: (rule (simplify x @ (isub _ _ (iconst _ _))) (remat x))
  ((isub ?_0 (iconst ?t1 ?_2))
   (isub ?_0 (iconst ?t1 ?_2)))

  ;; ISLE: (rule (simplify x @ (band _ (iconst _ _) _)) (remat x))
  ((band (iconst ?t0 ?_1) ?_2)
   (band (iconst ?t0 ?_1) ?_2))

  ;; ISLE: (rule (simplify x @ (band _ _ (iconst _ _))) (remat x))
  ((band ?_0 (iconst ?t1 ?_2))
   (band ?_0 (iconst ?t1 ?_2)))

  ;; ISLE: (rule (simplify x @ (bor _ (iconst _ _) _)) (remat x))
  ((bor (iconst ?t0 ?_1) ?_2)
   (bor (iconst ?t0 ?_1) ?_2))

  ;; ISLE: (rule (simplify x @ (bor _ _ (iconst _ _))) (remat x))
  ((bor ?_0 (iconst ?t1 ?_2))
   (bor ?_0 (iconst ?t1 ?_2)))

  ;; ISLE: (rule (simplify x @ (bxor _ (iconst _ _) _)) (remat x))
  ((bxor (iconst ?t0 ?_1) ?_2)
   (bxor (iconst ?t0 ?_1) ?_2))

  ;; ISLE: (rule (simplify x @ (bxor _ _ (iconst _ _))) (remat x))
  ((bxor ?_0 (iconst ?t1 ?_2))
   (bxor ?_0 (iconst ?t1 ?_2)))

  ;; ISLE: (rule (simplify x @ (bnot _ _)) (remat x))
  ((bnot ?_0)
   (bnot ?_0))

  ;; ISLE: (rule (simplify x @ (iconst _ _)) (remat x))
  ((iconst ?t0 ?_1)
   (iconst ?t0 ?_1))

  ;; ISLE: (rule (simplify x @ (f32const _ _)) (remat x))
  ((f32const ?_0)
   (f32const ?_0))

  ;; ISLE: (rule (simplify x @ (f64const _ _)) (remat x))
  ((f64const ?_0)
   (f64const ?_0)))


;;;; Translated from Cranelift's cranelift/codegen/src/opts/selects.isle.

(defrw* selects
  ;; ISLE: (rule (simplify (select ty _ x x)) (subsume x))
  ((select ?_0 ?x ?x)
   ?x)

  ;; ISLE: (rule (simplify (bitselect ty _ x x)) (subsume x))
  ((bitselect ?_0 ?x ?x)
   ?x)

  ;; ISLE: (rule (simplify (select sty (icmp cty cc x y) zero @ (all_zero _) nonzero @ (iconst_u _
  ;; ISLE:     (u64_when_non_zero)))) (select sty (icmp cty (intcc_complement cc) x y) nonzero zero))
  ((select (icmp (?cc) ?x ?y) (?op3 (?t2) 0) (iconst (?t4) (?k5)))
   :eval
   (when (member ?op3 '(iconst vconst))
     (when-let* ((?x6 (match-u64-matches-non-zero ?k5)))
       (let ((?v7 (intcc-complement ?cc)))
         (yield-rewrite (select (icmp (?v7) ?x ?y) (iconst (?t4) (?k5)) (?op3 (?t2) 0)))))))
  ((select (icmp (?cc) ?x ?y) (?op8 0) (iconst (?t10) (?k11)))
   :eval
   (when (member ?op8 '(f16const f32const f64const f128const))
     (when-let* ((?x12 (match-u64-matches-non-zero ?k11)))
       (let ((?v13 (intcc-complement ?cc)))
         (yield-rewrite (select (icmp (?v13) ?x ?y) (iconst (?t10) (?k11)) (?op8 0)))))))

  ;; ISLE: (rule (simplify (select ty cmp @ (icmp _ cc x y) (iconst_u _ 1) (all_zero _))) (uextend_maybe ty
  ;; ISLE:     cmp))
  ((select (icmp ?cc ?x ?y) (iconst (?t0) 1) (?op2 ?t1 0))
   :eval
   (when (member ?op2 '(iconst vconst))
     (block c0
       (when-let* ((?ty3 (clif-type ?x))
                   (?ty4 (ty-as-truthy ?ty3)))
         (when (eql ?ty4 ?t0) (yield-rewrite (icmp ?cc ?x ?y)) (return-from c0)))
       (yield-rewrite (uextend (?t0) (icmp ?cc ?x ?y))))))
  ((select (icmp ?cc ?x ?y) (iconst (?t0) 1) (?op5 0))
   :eval
   (when (member ?op5 '(f16const f32const f64const f128const))
     (block c1
       (when-let* ((?ty7 (clif-type ?x))
                   (?ty8 (ty-as-truthy ?ty7)))
         (when (eql ?ty8 ?t0) (yield-rewrite (icmp ?cc ?x ?y)) (return-from c1)))
       (yield-rewrite (uextend (?t0) (icmp ?cc ?x ?y))))))

  ;; ISLE: (rule (simplify (select ty cmp @ (icmp _ cc x y) (iconst_s _ -1) (all_zero _))) (bmask ty cmp))
  ((select (icmp ?cc ?x ?y) (iconst (?t0) (?imm1)) (?op3 ?t2 0))
   (bmask (?t0) (icmp ?cc ?x ?y))
   :guard (and (eql (i64-sextend-imm64 ?t0 ?imm1) -1) (member ?op3 '(iconst vconst))))
  ((select (icmp ?cc ?x ?y) (iconst (?t0) (?imm1)) (?op4 0))
   (bmask (?t0) (icmp ?cc ?x ?y))
   :guard (and (eql (i64-sextend-imm64 ?t0 ?imm1) -1)
               (member ?op4 '(f16const f32const f64const f128const))))

  ;; ISLE: (rule (simplify (select ty (sgt _ x y) x y)) (smax ty x y))
  ((select (icmp sgt ?x ?y) ?x ?y)
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (select ty (sge _ x y) x y)) (smax ty x y))
  ((select (icmp sge ?x ?y) ?x ?y)
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (select ty (ugt _ x y) x y)) (umax ty x y))
  ((select (icmp ugt ?x ?y) ?x ?y)
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (select ty (uge _ x y) x y)) (umax ty x y))
  ((select (icmp uge ?x ?y) ?x ?y)
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (select ty (slt _ x y) x y)) (smin ty x y))
  ((select (icmp slt ?x ?y) ?x ?y)
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (select ty (sle _ x y) x y)) (smin ty x y))
  ((select (icmp sle ?x ?y) ?x ?y)
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (select ty (ult _ x y) x y)) (umin ty x y))
  ((select (icmp ult ?x ?y) ?x ?y)
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (select ty (ule _ x y) x y)) (umin ty x y))
  ((select (icmp ule ?x ?y) ?x ?y)
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (select ty (slt _ x y) y x)) (smax ty x y))
  ((select (icmp slt ?x ?y) ?y ?x)
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (select ty (sle _ x y) y x)) (smax ty x y))
  ((select (icmp sle ?x ?y) ?y ?x)
   (smax ?x ?y))

  ;; ISLE: (rule (simplify (select ty (ult _ x y) y x)) (umax ty x y))
  ((select (icmp ult ?x ?y) ?y ?x)
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (select ty (ule _ x y) y x)) (umax ty x y))
  ((select (icmp ule ?x ?y) ?y ?x)
   (umax ?x ?y))

  ;; ISLE: (rule (simplify (select ty (sgt _ x y) y x)) (smin ty x y))
  ((select (icmp sgt ?x ?y) ?y ?x)
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (select ty (sge _ x y) y x)) (smin ty x y))
  ((select (icmp sge ?x ?y) ?y ?x)
   (smin ?x ?y))

  ;; ISLE: (rule (simplify (select ty (ugt _ x y) y x)) (umin ty x y))
  ((select (icmp ugt ?x ?y) ?y ?x)
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (select ty (uge _ x y) y x)) (umin ty x y))
  ((select (icmp uge ?x ?y) ?y ?x)
   (umin ?x ?y))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (sgt _ x y) x y)) (smax ty x y))
  ((bitselect (icmp sgt ?x ?y) ?x ?y)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (smax ?x ?y))))))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (sge _ x y) x y)) (smax ty x y))
  ((bitselect (icmp sge ?x ?y) ?x ?y)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (smax ?x ?y))))))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (ugt _ x y) x y)) (umax ty x y))
  ((bitselect (icmp ugt ?x ?y) ?x ?y)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (umax ?x ?y))))))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (uge _ x y) x y)) (umax ty x y))
  ((bitselect (icmp uge ?x ?y) ?x ?y)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (umax ?x ?y))))))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (slt _ x y) x y)) (smin ty x y))
  ((bitselect (icmp slt ?x ?y) ?x ?y)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (smin ?x ?y))))))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (sle _ x y) x y)) (smin ty x y))
  ((bitselect (icmp sle ?x ?y) ?x ?y)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (smin ?x ?y))))))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (ult _ x y) x y)) (umin ty x y))
  ((bitselect (icmp ult ?x ?y) ?x ?y)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (umin ?x ?y))))))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (ule _ x y) x y)) (umin ty x y))
  ((bitselect (icmp ule ?x ?y) ?x ?y)
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (umin ?x ?y))))))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (slt _ x y) y x)) (smax ty x y))
  ((bitselect (icmp slt ?x ?y) ?y ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (smax ?x ?y))))))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (sle _ x y) y x)) (smax ty x y))
  ((bitselect (icmp sle ?x ?y) ?y ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (smax ?x ?y))))))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (ult _ x y) y x)) (umax ty x y))
  ((bitselect (icmp ult ?x ?y) ?y ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (umax ?x ?y))))))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (ule _ x y) y x)) (umax ty x y))
  ((bitselect (icmp ule ?x ?y) ?y ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (umax ?x ?y))))))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (sgt _ x y) y x)) (smin ty x y))
  ((bitselect (icmp sgt ?x ?y) ?y ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (smin ?x ?y))))))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (sge _ x y) y x)) (smin ty x y))
  ((bitselect (icmp sge ?x ?y) ?y ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (smin ?x ?y))))))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (ugt _ x y) y x)) (umin ty x y))
  ((bitselect (icmp ugt ?x ?y) ?y ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (umin ?x ?y))))))

  ;; ISLE: (rule (simplify (bitselect ty @ (multi_lane _ _) (uge _ x y) y x)) (umin ty x y))
  ((bitselect (icmp uge ?x ?y) ?y ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (multiple-value-bind (?x1 ?x2) (match-multi-lane ?ty0)
       (declare (ignorable ?x1 ?x2))
       (when ?x1 (yield-rewrite (umin ?x ?y))))))

  ;; ISLE: (rule (simplify (bor (ty_vec128 ty) (band ty c x) (band ty (bnot ty c) y))) (bitselect ty c x
  ;; ISLE:     y))
  ((bor (band ?c ?x) (band (bnot ?c) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?c))
               (?x1 (match-ty-vec128 ?ty0)))
     (when (eql ?x1 ?ty0) (yield-rewrite (bitselect ?c ?x ?y)))))

  ;; ISLE: (rule (simplify (bor (ty_vec128 ty) (band ty c x) (band ty y (bnot ty c)))) (bitselect ty c x
  ;; ISLE:     y))
  ((bor (band ?c ?x) (band ?y (bnot ?c)))
   :eval
   (when-let* ((?ty0 (clif-type ?c))
               (?x1 (match-ty-vec128 ?ty0)))
     (when (eql ?x1 ?ty0) (yield-rewrite (bitselect ?c ?x ?y)))))

  ;; ISLE: (rule (simplify (bor (ty_vec128 ty) (band ty x c) (band ty (bnot ty c) y))) (bitselect ty c x
  ;; ISLE:     y))
  ((bor (band ?x ?c) (band (bnot ?c) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?c)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0))
       (when-let* ((?x2 (match-ty-vec128 ?ty0)))
         (when (eql ?x2 ?ty0) (yield-rewrite (bitselect ?c ?x ?y)))))))

  ;; ISLE: (rule (simplify (bor (ty_vec128 ty) (band ty x c) (band ty y (bnot ty c)))) (bitselect ty c x
  ;; ISLE:     y))
  ((bor (band ?x ?c) (band ?y (bnot ?c)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?c)))
     (when (and (eql ?ty1 ?ty0) (eql ?ty1 ?ty0))
       (when-let* ((?x2 (match-ty-vec128 ?ty0)))
         (when (eql ?x2 ?ty0) (yield-rewrite (bitselect ?c ?x ?y)))))))

  ;; ISLE: (rule (simplify (bor (ty_vec128 ty) (band ty (bnot ty c) y) (band ty c x))) (bitselect ty c x
  ;; ISLE:     y))
  ((bor (band (bnot ?c) ?y) (band ?c ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?c))
               (?x1 (match-ty-vec128 ?ty0)))
     (when (eql ?x1 ?ty0) (yield-rewrite (bitselect ?c ?x ?y)))))

  ;; ISLE: (rule (simplify (bor (ty_vec128 ty) (band ty (bnot ty c) y) (band ty x c))) (bitselect ty c x
  ;; ISLE:     y))
  ((bor (band (bnot ?c) ?y) (band ?x ?c))
   :eval
   (when-let* ((?ty0 (clif-type ?c))
               (?x1 (match-ty-vec128 ?ty0)))
     (when (eql ?x1 ?ty0) (yield-rewrite (bitselect ?c ?x ?y)))))

  ;; ISLE: (rule (simplify (bor (ty_vec128 ty) (band ty y (bnot ty c)) (band ty c x))) (bitselect ty c x
  ;; ISLE:     y))
  ((bor (band ?y (bnot ?c)) (band ?c ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?c))
               (?x1 (match-ty-vec128 ?ty0)))
     (when (eql ?x1 ?ty0) (yield-rewrite (bitselect ?c ?x ?y)))))

  ;; ISLE: (rule (simplify (bor (ty_vec128 ty) (band ty y (bnot ty c)) (band ty x c))) (bitselect ty c x
  ;; ISLE:     y))
  ((bor (band ?y (bnot ?c)) (band ?x ?c))
   :eval
   (when-let* ((?ty0 (clif-type ?c))
               (?x1 (match-ty-vec128 ?ty0)))
     (when (eql ?x1 ?ty0) (yield-rewrite (bitselect ?c ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty cond (uextend ty a @ (value_type small)) (uextend ty b @ (value_type
  ;; ISLE:     small)))) (uextend ty (select small cond a b)))
  ((select ?cond (uextend (?ty) ?a) (uextend (?ty1) ?b))
   :eval
   (when-let* ((?ty0 (clif-type ?a)))
     (when (eql ?ty1 ?ty)
       (when-let* ((?ty2 (clif-type ?b)))
         (when (eql ?ty2 ?ty0) (yield-rewrite (uextend (?ty) (select ?cond ?a ?b))))))))

  ;; ISLE: (rule (simplify (select ty cond (sextend ty a @ (value_type small)) (sextend ty b @ (value_type
  ;; ISLE:     small)))) (sextend ty (select small cond a b)))
  ((select ?cond (sextend (?ty) ?a) (sextend (?ty1) ?b))
   :eval
   (when-let* ((?ty0 (clif-type ?a)))
     (when (eql ?ty1 ?ty)
       (when-let* ((?ty2 (clif-type ?b)))
         (when (eql ?ty2 ?ty0) (yield-rewrite (sextend (?ty) (select ?cond ?a ?b))))))))

  ;; ISLE: (rule (simplify (select ty c (bnot ty x) (bnot ty y))) (bnot ty (select ty c x y)))
  ((select ?c (bnot ?x) (bnot ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (bnot (select ?c ?x ?y))))))

  ;; ISLE: (rule (simplify (select ty c (ineg ty x) (ineg ty y))) (ineg ty (select ty c x y)))
  ((select ?c (ineg ?x) (ineg ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (ineg (select ?c ?x ?y))))))

  ;; ISLE: (rule (simplify (select ty (sgt _ x (all_zero ty)) x (ineg ty x))) (subsume (iabs ty x)))
  ((select (icmp sgt ?x (?op0 (?ty) 0)) ?x (ineg ?x))
   :eval
   (when (member ?op0 '(iconst vconst))
     (when-let* ((?ty1 (clif-type ?x)))
       (when (and (eql ?ty1 ?ty) (eql ?ty1 ?ty)) (yield-rewrite (iabs ?x))))))
  ((select (icmp sgt ?x (?op2 0)) ?x (ineg ?x))
   :eval
   (when (member ?op2 '(f16const f32const f64const f128const))
     (let ((?ty3 (fixed-clif-type ?op2)))
       (when-let* ((?ty4 (clif-type ?x)))
         (when (and (eql ?ty4 ?ty3) (eql ?ty4 ?ty3)) (yield-rewrite (iabs ?x)))))))

  ;; ISLE: (rule (simplify (select ty (sge _ x (all_zero ty)) x (ineg ty x))) (subsume (iabs ty x)))
  ((select (icmp sge ?x (?op0 (?ty) 0)) ?x (ineg ?x))
   :eval
   (when (member ?op0 '(iconst vconst))
     (when-let* ((?ty1 (clif-type ?x)))
       (when (and (eql ?ty1 ?ty) (eql ?ty1 ?ty)) (yield-rewrite (iabs ?x))))))
  ((select (icmp sge ?x (?op2 0)) ?x (ineg ?x))
   :eval
   (when (member ?op2 '(f16const f32const f64const f128const))
     (let ((?ty3 (fixed-clif-type ?op2)))
       (when-let* ((?ty4 (clif-type ?x)))
         (when (and (eql ?ty4 ?ty3) (eql ?ty4 ?ty3)) (yield-rewrite (iabs ?x)))))))

  ;; ISLE: (rule (simplify (select ty (sle _ x (all_zero ty)) (ineg ty x) x)) (subsume (iabs ty x)))
  ((select (icmp sle ?x (?op0 (?ty) 0)) (ineg ?x) ?x)
   :eval
   (when (member ?op0 '(iconst vconst))
     (when-let* ((?ty1 (clif-type ?x)))
       (when (and (eql ?ty1 ?ty) (eql ?ty1 ?ty)) (yield-rewrite (iabs ?x))))))
  ((select (icmp sle ?x (?op2 0)) (ineg ?x) ?x)
   :eval
   (when (member ?op2 '(f16const f32const f64const f128const))
     (let ((?ty3 (fixed-clif-type ?op2)))
       (when-let* ((?ty4 (clif-type ?x)))
         (when (and (eql ?ty4 ?ty3) (eql ?ty4 ?ty3)) (yield-rewrite (iabs ?x)))))))

  ;; ISLE: (rule (simplify (select ty (slt _ x (all_zero ty)) (ineg ty x) x)) (subsume (iabs ty x)))
  ((select (icmp slt ?x (?op0 (?ty) 0)) (ineg ?x) ?x)
   :eval
   (when (member ?op0 '(iconst vconst))
     (when-let* ((?ty1 (clif-type ?x)))
       (when (and (eql ?ty1 ?ty) (eql ?ty1 ?ty)) (yield-rewrite (iabs ?x))))))
  ((select (icmp slt ?x (?op2 0)) (ineg ?x) ?x)
   :eval
   (when (member ?op2 '(f16const f32const f64const f128const))
     (let ((?ty3 (fixed-clif-type ?op2)))
       (when-let* ((?ty4 (clif-type ?x)))
         (when (and (eql ?ty4 ?ty3) (eql ?ty4 ?ty3)) (yield-rewrite (iabs ?x)))))))

  ;; ISLE: (rule (simplify (iadd ty (select ty c (iconst ty x) (iconst ty y)) (iconst ty z))) (select ty c
  ;; ISLE:     (iconst ty (imm64_add ty x z)) (iconst ty (imm64_add ty y z))))
  ((iadd (select ?c (iconst (?ty) (?x)) (iconst (?ty0) (?y))) (iconst (?ty1) (?z)))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty1 ?ty))
     (let* ((?v2 (imm64-add ?ty ?x ?z))
            (?v3 (imm64-add ?ty ?y ?z)))
       (yield-rewrite (select ?c (iconst (?ty) (?v2)) (iconst (?ty) (?v3)))))))

  ;; ISLE: (rule (simplify (select ty d a (select ty d _ y))) (select ty d a y))
  ((select ?d ?a (select ?d ?_0 ?y))
   (select ?d ?a ?y))

  ;; ISLE: (rule (simplify (select ty d (select ty d x _) a)) (select ty d x a))
  ((select ?d (select ?d ?x ?_0) ?a)
   (select ?d ?x ?a))

  ;; ISLE: (rule (simplify (sgt (fits_in_64 ty) (smin _ x y) x)) (all_zero ty))
  ((icmp sgt (smin ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?x2 (match-fits-in-64 ?ty1)))
     (block c0
       (when-let* ((?x3 (match-ty-vector ?x2))) (yield-rewrite (vconst (?x3) 0)) (return-from c0))
       (when-let* ((?x4 (match-ty-int ?x2))) (yield-rewrite (iconst (?x4) 0))))))

  ;; ISLE: (rule (simplify (sgt (fits_in_64 ty) (smin _ x y) y)) (all_zero ty))
  ((icmp sgt (smin ?x ?y) ?y)
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?x2 (match-fits-in-64 ?ty1)))
     (block c0
       (when-let* ((?x3 (match-ty-vector ?x2))) (yield-rewrite (vconst (?x3) 0)) (return-from c0))
       (when-let* ((?x4 (match-ty-int ?x2))) (yield-rewrite (iconst (?x4) 0))))))

  ;; ISLE: (rule (simplify (slt (fits_in_64 ty) x (smin _ x z))) (all_zero ty))
  ((icmp slt ?x (smin ?x ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?x2 (match-fits-in-64 ?ty1)))
     (block c0
       (when-let* ((?x3 (match-ty-vector ?x2))) (yield-rewrite (vconst (?x3) 0)) (return-from c0))
       (when-let* ((?x4 (match-ty-int ?x2))) (yield-rewrite (iconst (?x4) 0))))))

  ;; ISLE: (rule (simplify (slt (fits_in_64 ty) x (smin _ y x))) (all_zero ty))
  ((icmp slt ?x (smin ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?x2 (match-fits-in-64 ?ty1)))
     (block c0
       (when-let* ((?x3 (match-ty-vector ?x2))) (yield-rewrite (vconst (?x3) 0)) (return-from c0))
       (when-let* ((?x4 (match-ty-int ?x2))) (yield-rewrite (iconst (?x4) 0))))))

  ;; ISLE: (rule (simplify (ugt (fits_in_64 ty) (umin _ x y) x)) (all_zero ty))
  ((icmp ugt (umin ?x ?y) ?x)
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?x2 (match-fits-in-64 ?ty1)))
     (block c0
       (when-let* ((?x3 (match-ty-vector ?x2))) (yield-rewrite (vconst (?x3) 0)) (return-from c0))
       (when-let* ((?x4 (match-ty-int ?x2))) (yield-rewrite (iconst (?x4) 0))))))

  ;; ISLE: (rule (simplify (ugt (fits_in_64 ty) (umin _ x y) y)) (all_zero ty))
  ((icmp ugt (umin ?x ?y) ?y)
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?x2 (match-fits-in-64 ?ty1)))
     (block c0
       (when-let* ((?x3 (match-ty-vector ?x2))) (yield-rewrite (vconst (?x3) 0)) (return-from c0))
       (when-let* ((?x4 (match-ty-int ?x2))) (yield-rewrite (iconst (?x4) 0))))))

  ;; ISLE: (rule (simplify (ult (fits_in_64 ty) x (umin _ x z))) (all_zero ty))
  ((icmp ult ?x (umin ?x ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?x2 (match-fits-in-64 ?ty1)))
     (block c0
       (when-let* ((?x3 (match-ty-vector ?x2))) (yield-rewrite (vconst (?x3) 0)) (return-from c0))
       (when-let* ((?x4 (match-ty-int ?x2))) (yield-rewrite (iconst (?x4) 0))))))

  ;; ISLE: (rule (simplify (ult (fits_in_64 ty) x (umin _ y x))) (all_zero ty))
  ((icmp ult ?x (umin ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?x2 (match-fits-in-64 ?ty1)))
     (block c0
       (when-let* ((?x3 (match-ty-vector ?x2))) (yield-rewrite (vconst (?x3) 0)) (return-from c0))
       (when-let* ((?x4 (match-ty-int ?x2))) (yield-rewrite (iconst (?x4) 0))))))

  ;; ISLE: (rule (simplify (select ty (eq cty x y) x y)) (subsume y))
  ((select (icmp eq ?x ?y) ?x ?y)
   ?y)

  ;; ISLE: (rule (simplify (select ty (ne cty x y) y x)) (subsume y))
  ((select (icmp ne ?x ?y) ?y ?x)
   ?y)

  ;; ISLE: (rule (simplify (select ty (eq cty y x) x y)) (subsume y))
  ((select (icmp eq ?y ?x) ?x ?y)
   ?y)

  ;; ISLE: (rule (simplify (select ty (ne cty y x) y x)) (subsume y))
  ((select (icmp ne ?y ?x) ?y ?x)
   ?y)

  ;; ISLE: (rule (simplify (select ty (bor cty x (ne cty y z)) y z)) (subsume y))
  ((select (bor ?x (icmp ne ?y ?z)) ?y ?z)
   ?y)

  ;; ISLE: (rule (simplify (select ty (bor cty (ne cty y z) x) y z)) (subsume y))
  ((select (bor (icmp ne ?y ?z) ?x) ?y ?z)
   ?y)

  ;; ISLE: (rule (simplify (select ty (bor cty x (ne cty z y)) y z)) (subsume y))
  ((select (bor ?x (icmp ne ?z ?y)) ?y ?z)
   ?y)

  ;; ISLE: (rule (simplify (select ty (bor cty (ne cty z y) x) y z)) (subsume y))
  ((select (bor (icmp ne ?z ?y) ?x) ?y ?z)
   ?y)

  ;; ISLE: (rule (simplify (select ty (eq cty x y) x (bor ty x y))) (bor ty x y))
  ((select (icmp eq ?x ?y) ?x (bor ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (select ty (ne cty x y) (bor ty x y) x)) (bor ty x y))
  ((select (icmp ne ?x ?y) (bor ?x ?y) ?x)
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (select ty (eq cty x y) x (bor ty y x))) (bor ty x y))
  ((select (icmp eq ?x ?y) ?x (bor ?y ?x))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (select ty (ne cty x y) (bor ty y x) x)) (bor ty x y))
  ((select (icmp ne ?x ?y) (bor ?y ?x) ?x)
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (select ty (eq cty y x) x (bor ty x y))) (bor ty x y))
  ((select (icmp eq ?y ?x) ?x (bor ?x ?y))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (select ty (ne cty y x) (bor ty x y) x)) (bor ty x y))
  ((select (icmp ne ?y ?x) (bor ?x ?y) ?x)
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (select ty (eq cty y x) x (bor ty y x))) (bor ty x y))
  ((select (icmp eq ?y ?x) ?x (bor ?y ?x))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (select ty (ne cty y x) (bor ty y x) x)) (bor ty x y))
  ((select (icmp ne ?y ?x) (bor ?y ?x) ?x)
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (select ty (ne cty x y) (band ty x y) y)) (band ty x y))
  ((select (icmp ne ?x ?y) (band ?x ?y) ?y)
   (band ?x ?y))

  ;; ISLE: (rule (simplify (select ty (eq cty x y) y (band ty x y))) (band ty x y))
  ((select (icmp eq ?x ?y) ?y (band ?x ?y))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (select ty (ne cty x y) (band ty y x) y)) (band ty x y))
  ((select (icmp ne ?x ?y) (band ?y ?x) ?y)
   (band ?x ?y))

  ;; ISLE: (rule (simplify (select ty (eq cty x y) y (band ty y x))) (band ty x y))
  ((select (icmp eq ?x ?y) ?y (band ?y ?x))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (select ty (ne cty y x) (band ty x y) y)) (band ty x y))
  ((select (icmp ne ?y ?x) (band ?x ?y) ?y)
   (band ?x ?y))

  ;; ISLE: (rule (simplify (select ty (eq cty y x) y (band ty x y))) (band ty x y))
  ((select (icmp eq ?y ?x) ?y (band ?x ?y))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (select ty (ne cty y x) (band ty y x) y)) (band ty x y))
  ((select (icmp ne ?y ?x) (band ?y ?x) ?y)
   (band ?x ?y))

  ;; ISLE: (rule (simplify (select ty (eq cty y x) y (band ty y x))) (band ty x y))
  ((select (icmp eq ?y ?x) ?y (band ?y ?x))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (select ty (ult cty x y) (iconst_u ty 1) (eq ty x y))) (ule ty x y))
  ((select (icmp ult ?x ?y) (iconst (?ty) 1) (icmp eq ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (uge cty x y) (eq ty x y) (iconst_u ty 1))) (ule ty x y))
  ((select (icmp uge ?x ?y) (icmp eq ?x ?y) (iconst (?ty3) 1))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty3 ?ty2) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (ugt cty y x) (iconst_u ty 1) (eq ty x y))) (ule ty x y))
  ((select (icmp ugt ?y ?x) (iconst (?ty) 1) (icmp eq ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (ule cty y x) (eq ty x y) (iconst_u ty 1))) (ule ty x y))
  ((select (icmp ule ?y ?x) (icmp eq ?x ?y) (iconst (?ty3) 1))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty3 ?ty2) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (ult cty x y) (iconst_u ty 1) (eq ty y x))) (ule ty x y))
  ((select (icmp ult ?x ?y) (iconst (?ty) 1) (icmp eq ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (uge cty x y) (eq ty y x) (iconst_u ty 1))) (ule ty x y))
  ((select (icmp uge ?x ?y) (icmp eq ?y ?x) (iconst (?ty3) 1))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty3 ?ty2) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (ugt cty y x) (iconst_u ty 1) (eq ty y x))) (ule ty x y))
  ((select (icmp ugt ?y ?x) (iconst (?ty) 1) (icmp eq ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (ule cty y x) (eq ty y x) (iconst_u ty 1))) (ule ty x y))
  ((select (icmp ule ?y ?x) (icmp eq ?y ?x) (iconst (?ty3) 1))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty3 ?ty2) (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (slt cty x y) (iconst_u ty 1) (sgt ty x y))) (ne ty x y))
  ((select (icmp slt ?x ?y) (iconst (?ty) 1) (icmp sgt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (sge cty x y) (sgt ty x y) (iconst_u ty 1))) (ne ty x y))
  ((select (icmp sge ?x ?y) (icmp sgt ?x ?y) (iconst (?ty3) 1))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty3 ?ty2) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (sgt cty y x) (iconst_u ty 1) (sgt ty x y))) (ne ty x y))
  ((select (icmp sgt ?y ?x) (iconst (?ty) 1) (icmp sgt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (sle cty y x) (sgt ty x y) (iconst_u ty 1))) (ne ty x y))
  ((select (icmp sle ?y ?x) (icmp sgt ?x ?y) (iconst (?ty3) 1))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty3 ?ty2) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (slt cty x y) (iconst_u ty 1) (slt ty y x))) (ne ty x y))
  ((select (icmp slt ?x ?y) (iconst (?ty) 1) (icmp slt ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (sge cty x y) (slt ty y x) (iconst_u ty 1))) (ne ty x y))
  ((select (icmp sge ?x ?y) (icmp slt ?y ?x) (iconst (?ty3) 1))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty3 ?ty2) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (sgt cty y x) (iconst_u ty 1) (slt ty y x))) (ne ty x y))
  ((select (icmp sgt ?y ?x) (iconst (?ty) 1) (icmp slt ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (sle cty y x) (slt ty y x) (iconst_u ty 1))) (ne ty x y))
  ((select (icmp sle ?y ?x) (icmp slt ?y ?x) (iconst (?ty3) 1))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty3 ?ty2) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (ult cty x y) (iconst_u ty 1) (ugt ty x y))) (ne ty x y))
  ((select (icmp ult ?x ?y) (iconst (?ty) 1) (icmp ugt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (uge cty x y) (ugt ty x y) (iconst_u ty 1))) (ne ty x y))
  ((select (icmp uge ?x ?y) (icmp ugt ?x ?y) (iconst (?ty3) 1))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty3 ?ty2) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (ugt cty y x) (iconst_u ty 1) (ugt ty x y))) (ne ty x y))
  ((select (icmp ugt ?y ?x) (iconst (?ty) 1) (icmp ugt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (ule cty y x) (ugt ty x y) (iconst_u ty 1))) (ne ty x y))
  ((select (icmp ule ?y ?x) (icmp ugt ?x ?y) (iconst (?ty3) 1))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty3 ?ty2) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (ult cty x y) (iconst_u ty 1) (ult ty y x))) (ne ty x y))
  ((select (icmp ult ?x ?y) (iconst (?ty) 1) (icmp ult ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (uge cty x y) (ult ty y x) (iconst_u ty 1))) (ne ty x y))
  ((select (icmp uge ?x ?y) (icmp ult ?y ?x) (iconst (?ty3) 1))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty3 ?ty2) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (ugt cty y x) (iconst_u ty 1) (ult ty y x))) (ne ty x y))
  ((select (icmp ugt ?y ?x) (iconst (?ty) 1) (icmp ult ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (ule cty y x) (ult ty y x) (iconst_u ty 1))) (ne ty x y))
  ((select (icmp ule ?y ?x) (icmp ult ?y ?x) (iconst (?ty3) 1))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty3 ?ty2) (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty x (iconst_u ty 1) (bor ty x y))) (select ty x (iconst_u ty 1) y))
  ((select ?x (iconst (?ty) 1) (bor ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (eql ?ty0 ?ty)
       (block c0
         (when-let* ((?x1 (match-ty-vec128 ?ty)))
           (when-let* ((?x2 (match-ty-int (lane-type ?x1))))
             (when (u64-lt-eq 1 (ty-umax ?x2))
               (yield-rewrite (select ?x (splat (?x1) (iconst (?x2) 1)) ?y))))
           (return-from c0))
         (when (eq ?ty 'i128)
           (when (u64-lt-eq 1 (ty-umax 'i64))
             (yield-rewrite (select ?x (uextend i128 (iconst i64 1)) ?y)))
           (return-from c0))
         (when-let* ((?x3 (match-ty-int ?ty))
                     (?x4 (match-fits-in-64 ?x3)))
           (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (select ?x (iconst (?x4) 1) ?y))))))))

  ;; ISLE: (rule (simplify (select ty x (iconst_u ty 1) (bor ty y x))) (select ty x (iconst_u ty 1) y))
  ((select ?x (iconst (?ty) 1) (bor ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?y)))
     (when (eql ?ty0 ?ty)
       (block c0
         (when-let* ((?x1 (match-ty-vec128 ?ty)))
           (when-let* ((?x2 (match-ty-int (lane-type ?x1))))
             (when (u64-lt-eq 1 (ty-umax ?x2))
               (yield-rewrite (select ?x (splat (?x1) (iconst (?x2) 1)) ?y))))
           (return-from c0))
         (when (eq ?ty 'i128)
           (when (u64-lt-eq 1 (ty-umax 'i64))
             (yield-rewrite (select ?x (uextend i128 (iconst i64 1)) ?y)))
           (return-from c0))
         (when-let* ((?x3 (match-ty-int ?ty))
                     (?x4 (match-fits-in-64 ?x3)))
           (when (u64-lt-eq 1 (ty-umax ?x4)) (yield-rewrite (select ?x (iconst (?x4) 1) ?y))))))))

  ;; ISLE: (rule (simplify (select ty (eq cty x (iconst_u ty n)) (isub ty y (iconst_u ty n)) (isub ty y
  ;; ISLE:     x))) (isub ty y x))
  ((select (icmp eq ?x (iconst (?ty) ?n)) (isub ?y (iconst (?ty1) ?n)) (isub ?y ?x))
   :eval
   (when (and (eql ?ty1 ?ty) (eql ?ty1 ?ty))
     (when-let* ((?ty3 (clif-type ?y)))
       (when (and (eql ?ty3 ?ty) (eql ?ty1 ?ty)) (yield-rewrite (isub ?y ?x))))))

  ;; ISLE: (rule (simplify (select ty (ne cty x (iconst_u ty n)) (isub ty y x) (isub ty y (iconst_u ty
  ;; ISLE:     n)))) (isub ty y x))
  ((select (icmp ne ?x (iconst (?ty) ?n)) (isub ?y ?x) (isub ?y (iconst (?ty2) ?n)))
   :eval
   (when-let* ((?ty1 (clif-type ?y)))
     (when (and (eql ?ty1 ?ty) (eql ?ty2 ?ty) (eql ?ty1 ?ty) (eql ?ty1 ?ty))
       (yield-rewrite (isub ?y ?x)))))

  ;; ISLE: (rule (simplify (select ty (eq cty (iconst_u ty n) x) (isub ty y (iconst_u ty n)) (isub ty y
  ;; ISLE:     x))) (isub ty y x))
  ((select (icmp eq (iconst (?ty) ?n) ?x) (isub ?y (iconst (?ty1) ?n)) (isub ?y ?x))
   :eval
   (when (and (eql ?ty1 ?ty) (eql ?ty1 ?ty))
     (when-let* ((?ty3 (clif-type ?y)))
       (when (and (eql ?ty3 ?ty) (eql ?ty1 ?ty)) (yield-rewrite (isub ?y ?x))))))

  ;; ISLE: (rule (simplify (select ty (ne cty (iconst_u ty n) x) (isub ty y x) (isub ty y (iconst_u ty
  ;; ISLE:     n)))) (isub ty y x))
  ((select (icmp ne (iconst (?ty) ?n) ?x) (isub ?y ?x) (isub ?y (iconst (?ty2) ?n)))
   :eval
   (when-let* ((?ty1 (clif-type ?y)))
     (when (and (eql ?ty1 ?ty) (eql ?ty2 ?ty) (eql ?ty1 ?ty) (eql ?ty1 ?ty))
       (yield-rewrite (isub ?y ?x)))))

  ;; ISLE: (rule (simplify (select ty x (eq ty z y) (eq ty (iconst_u cty p) y))) (eq ty y (select cty x z
  ;; ISLE:     (iconst_u cty p))))
  ((select ?x (icmp eq ?z ?y) (icmp eq (iconst (?cty) (?p)) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?z))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?cty)))
     (when (eql ?ty2 ?ty1)
       (block c0
         (when-let* ((?x3 (match-ty-vec128 ?cty)))
           (when-let* ((?x4 (match-ty-int (lane-type ?x3))))
             (when (u64-lt-eq ?p (ty-umax ?x4))
               (let ((?v5 (imm64 ?p)))
                 (yield-rewrite (icmp eq ?y (select ?x ?z (splat (?x3) (iconst (?x4) (?v5)))))))))
           (return-from c0))
         (when (eq ?cty 'i128)
           (when (u64-lt-eq ?p (ty-umax 'i64))
             (let ((?v6 (imm64 ?p)))
               (yield-rewrite (icmp eq ?y (select ?x ?z (uextend i128 (iconst i64 (?v6))))))))
           (return-from c0))
         (when-let* ((?x7 (match-ty-int ?cty))
                     (?x8 (match-fits-in-64 ?x7)))
           (when (u64-lt-eq ?p (ty-umax ?x8))
             (let ((?v9 (imm64 ?p))) (yield-rewrite (icmp eq ?y (select ?x ?z (iconst (?x8) (?v9))))))))))))

  ;; ISLE: (rule (simplify (select ty x (eq ty z y) (eq ty y (iconst_u cty p)))) (eq ty y (select cty x z
  ;; ISLE:     (iconst_u cty p))))
  ((select ?x (icmp eq ?z ?y) (icmp eq ?y (iconst (?cty) (?p))))
   :eval
   (when-let* ((?ty0 (clif-type ?z))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?cty)))
     (when (eql ?ty2 ?ty1)
       (block c0
         (when-let* ((?x3 (match-ty-vec128 ?cty)))
           (when-let* ((?x4 (match-ty-int (lane-type ?x3))))
             (when (u64-lt-eq ?p (ty-umax ?x4))
               (let ((?v5 (imm64 ?p)))
                 (yield-rewrite (icmp eq ?y (select ?x ?z (splat (?x3) (iconst (?x4) (?v5)))))))))
           (return-from c0))
         (when (eq ?cty 'i128)
           (when (u64-lt-eq ?p (ty-umax 'i64))
             (let ((?v6 (imm64 ?p)))
               (yield-rewrite (icmp eq ?y (select ?x ?z (uextend i128 (iconst i64 (?v6))))))))
           (return-from c0))
         (when-let* ((?x7 (match-ty-int ?cty))
                     (?x8 (match-fits-in-64 ?x7)))
           (when (u64-lt-eq ?p (ty-umax ?x8))
             (let ((?v9 (imm64 ?p))) (yield-rewrite (icmp eq ?y (select ?x ?z (iconst (?x8) (?v9))))))))))))

  ;; ISLE: (rule (simplify (select ty x (eq ty y z) (eq ty (iconst_u cty p) y))) (eq ty y (select cty x z
  ;; ISLE:     (iconst_u cty p))))
  ((select ?x (icmp eq ?y ?z) (icmp eq (iconst (?cty) (?p)) ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?cty)))
     (when (eql ?ty2 ?ty1)
       (block c0
         (when-let* ((?x3 (match-ty-vec128 ?cty)))
           (when-let* ((?x4 (match-ty-int (lane-type ?x3))))
             (when (u64-lt-eq ?p (ty-umax ?x4))
               (let ((?v5 (imm64 ?p)))
                 (yield-rewrite (icmp eq ?y (select ?x ?z (splat (?x3) (iconst (?x4) (?v5)))))))))
           (return-from c0))
         (when (eq ?cty 'i128)
           (when (u64-lt-eq ?p (ty-umax 'i64))
             (let ((?v6 (imm64 ?p)))
               (yield-rewrite (icmp eq ?y (select ?x ?z (uextend i128 (iconst i64 (?v6))))))))
           (return-from c0))
         (when-let* ((?x7 (match-ty-int ?cty))
                     (?x8 (match-fits-in-64 ?x7)))
           (when (u64-lt-eq ?p (ty-umax ?x8))
             (let ((?v9 (imm64 ?p))) (yield-rewrite (icmp eq ?y (select ?x ?z (iconst (?x8) (?v9))))))))))))

  ;; ISLE: (rule (simplify (select ty x (eq ty y z) (eq ty y (iconst_u cty p)))) (eq ty y (select cty x z
  ;; ISLE:     (iconst_u cty p))))
  ((select ?x (icmp eq ?y ?z) (icmp eq ?y (iconst (?cty) (?p))))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (eql ?ty2 ?ty1)
       (block c0
         (when-let* ((?x3 (match-ty-vec128 ?cty)))
           (when-let* ((?x4 (match-ty-int (lane-type ?x3))))
             (when (u64-lt-eq ?p (ty-umax ?x4))
               (let ((?v5 (imm64 ?p)))
                 (yield-rewrite (icmp eq ?y (select ?x ?z (splat (?x3) (iconst (?x4) (?v5)))))))))
           (return-from c0))
         (when (eq ?cty 'i128)
           (when (u64-lt-eq ?p (ty-umax 'i64))
             (let ((?v6 (imm64 ?p)))
               (yield-rewrite (icmp eq ?y (select ?x ?z (uextend i128 (iconst i64 (?v6))))))))
           (return-from c0))
         (when-let* ((?x7 (match-ty-int ?cty))
                     (?x8 (match-fits-in-64 ?x7)))
           (when (u64-lt-eq ?p (ty-umax ?x8))
             (let ((?v9 (imm64 ?p))) (yield-rewrite (icmp eq ?y (select ?x ?z (iconst (?x8) (?v9))))))))))))

  ;; ISLE: (rule (simplify (select ty (eq cty x y) (all_zero ty) (isub ty x y))) (isub ty x y))
  ((select (icmp eq ?x ?y) (?op2 (?ty) 0) (isub ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (member ?op2 '(iconst vconst)) (eql ?ty0 ?ty)) (yield-rewrite (isub ?x ?y)))))
  ((select (icmp eq ?x ?y) (?op3 0) (isub ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (member ?op3 '(f16const f32const f64const f128const))
       (let ((?ty4 (fixed-clif-type ?op3))) (when (eql ?ty0 ?ty4) (yield-rewrite (isub ?x ?y)))))))

  ;; ISLE: (rule (simplify (iadd ty (select ty c y z) (select ty c z y))) (iadd ty z y))
  ((iadd (select ?c ?y ?z) (select ?c ?z ?y))
   (iadd ?z ?y))

  ;; ISLE: (rule (simplify (select ty (ne cty x y) (isub ty x y) (all_zero ty))) (isub ty x y))
  ((select (icmp ne ?x ?y) (isub ?x ?y) (?op3 (?ty2) 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?ty2 ?ty0) (member ?op3 '(iconst vconst))) (yield-rewrite (isub ?x ?y)))))
  ((select (icmp ne ?x ?y) (isub ?x ?y) (f16const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f16 ?ty0) (yield-rewrite (isub ?x ?y)))))
  ((select (icmp ne ?x ?y) (isub ?x ?y) (f32const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f32 ?ty0) (yield-rewrite (isub ?x ?y)))))
  ((select (icmp ne ?x ?y) (isub ?x ?y) (f64const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f64 ?ty0) (yield-rewrite (isub ?x ?y)))))
  ((select (icmp ne ?x ?y) (isub ?x ?y) (f128const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f128 ?ty0) (yield-rewrite (isub ?x ?y)))))

  ;; ISLE: (rule (simplify (iadd ty (select ty x y z) (select ty x p q))) (select ty x (iadd ty y p) (iadd
  ;; ISLE:     ty z q)))
  ((iadd (select ?x ?y ?z) (select ?x ?p ?q))
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty1 (clif-type ?p)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (select ?x (iadd ?y ?p) (iadd ?z ?q))))))

  ;; ISLE: (rule (simplify (band (fits_in_64 ty) (select ty x (iconst ty y) (iconst ty z)) (iconst ty p)))
  ;; ISLE:     (select ty x (iconst ty (imm64_and ty y p)) (iconst ty (imm64_and ty z p))))
  ((band (select ?x (iconst (?ty) (?y)) (iconst (?ty0) (?z))) (iconst (?ty1) (?p)))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty1 ?ty))
     (when-let* ((?x2 (match-fits-in-64 ?ty)))
       (when (eql ?x2 ?ty)
         (let* ((?v3 (imm64-and ?ty ?y ?p))
                (?v4 (imm64-and ?ty ?z ?p)))
           (yield-rewrite (select ?x (iconst (?ty) (?v3)) (iconst (?ty) (?v4)))))))))

  ;; ISLE: (rule (simplify (band (fits_in_64 ty) (iconst ty x) (select ty y (iconst ty z) (iconst ty p))))
  ;; ISLE:     (select ty y (iconst ty (imm64_and ty x z)) (iconst ty (imm64_and ty x p))))
  ((band (iconst (?ty) (?x)) (select ?y (iconst (?ty0) (?z)) (iconst (?ty1) (?p))))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty1 ?ty) (eql ?ty0 ?ty))
     (when-let* ((?x2 (match-fits-in-64 ?ty)))
       (when (eql ?x2 ?ty)
         (let* ((?v3 (imm64-and ?ty ?x ?z))
                (?v4 (imm64-and ?ty ?x ?p)))
           (yield-rewrite (select ?y (iconst (?ty) (?v3)) (iconst (?ty) (?v4)))))))))

  ;; ISLE: (rule (simplify (band (fits_in_64 ty) (select ty x (iconst ty y) (iconst_u ty z)) (iconst_u ty
  ;; ISLE:     p))) (if-let true (u64_eq z (u64_and z p))) (select ty x (iconst ty (imm64_and ty y (imm64
  ;; ISLE:     p))) (iconst_u ty z)))
  ((band (select ?x (iconst (?ty) (?y)) (iconst (?ty0) (?z))) (iconst (?ty1) (?p)))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty1 ?ty))
     (when-let* ((?x2 (match-fits-in-64 ?ty)))
       (when (and (eql ?x2 ?ty) (u64-eq ?z (u64-and ?z ?p)))
         (let ((?v3 (imm64-and ?ty ?y (imm64 ?p))))
           (when-let* ((?x4 (match-ty-int ?ty)))
             (when (u64-lt-eq ?z (ty-umax ?x4))
               (let ((?v5 (imm64 ?z)))
                 (yield-rewrite (select ?x (iconst (?ty) (?v3)) (iconst (?x4) (?v5))))))))))))

  ;; ISLE: (rule (simplify (select ty (eq cty x (iconst_u ty 0)) y (iadd ty x y))) (iadd ty y x))
  ((select (icmp eq ?x (iconst (?ty) 0)) ?y (iadd ?x ?y))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (and (eql ?ty1 ?ty) (eql ?ty1 ?ty)) (yield-rewrite (iadd ?y ?x)))))

  ;; ISLE: (rule (simplify (select ty (eq cty x (iconst_u ty 0)) y (iadd ty y x))) (iadd ty y x))
  ((select (icmp eq ?x (iconst (?ty) 0)) ?y (iadd ?y ?x))
   :eval
   (when-let* ((?ty1 (clif-type ?y)))
     (when (and (eql ?ty1 ?ty) (eql ?ty1 ?ty)) (yield-rewrite (iadd ?y ?x)))))

  ;; ISLE: (rule (simplify (select ty (ne cty x (iconst_u ty 0)) (iadd ty x y) y)) (iadd ty y x))
  ((select (icmp ne ?x (iconst (?ty) 0)) (iadd ?x ?y) ?y)
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (and (eql ?ty1 ?ty) (eql ?ty1 ?ty)) (yield-rewrite (iadd ?y ?x)))))

  ;; ISLE: (rule (simplify (select ty (ne cty x (iconst_u ty 0)) (iadd ty y x) y)) (iadd ty y x))
  ((select (icmp ne ?x (iconst (?ty) 0)) (iadd ?y ?x) ?y)
   :eval
   (when-let* ((?ty1 (clif-type ?y)))
     (when (and (eql ?ty1 ?ty) (eql ?ty1 ?ty)) (yield-rewrite (iadd ?y ?x)))))

  ;; ISLE: (rule (simplify (band ty (select ty c x y) (select ty c y x))) (subsume (band ty x y)))
  ((band (select ?c ?x ?y) (select ?c ?y ?x))
   (band ?x ?y))

  ;; ISLE: (rule (simplify (bor ty (select ty c x y) (select ty c y x))) (subsume (bor ty x y)))
  ((bor (select ?c ?x ?y) (select ?c ?y ?x))
   (bor ?x ?y))

  ;; ISLE: (rule (simplify (bxor ty (select ty c x y) (select ty c y x))) (subsume (bxor ty x y)))
  ((bxor (select ?c ?x ?y) (select ?c ?y ?x))
   (bxor ?x ?y))

  ;; ISLE: (rule (simplify (select ty (eq cty x y) (all_zero ty) (bxor ty x y))) (bxor ty x y))
  ((select (icmp eq ?x ?y) (?op2 (?ty) 0) (bxor ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (member ?op2 '(iconst vconst)) (eql ?ty0 ?ty)) (yield-rewrite (bxor ?x ?y)))))
  ((select (icmp eq ?x ?y) (?op3 0) (bxor ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (member ?op3 '(f16const f32const f64const f128const))
       (let ((?ty4 (fixed-clif-type ?op3))) (when (eql ?ty0 ?ty4) (yield-rewrite (bxor ?x ?y)))))))

  ;; ISLE: (rule (simplify (select ty (eq cty x y) (all_zero ty) (bxor ty y x))) (bxor ty x y))
  ((select (icmp eq ?x ?y) (?op2 (?ty) 0) (bxor ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (member ?op2 '(iconst vconst)) (eql ?ty0 ?ty)) (yield-rewrite (bxor ?x ?y)))))
  ((select (icmp eq ?x ?y) (?op3 0) (bxor ?y ?x))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (member ?op3 '(f16const f32const f64const f128const))
       (let ((?ty4 (fixed-clif-type ?op3))) (when (eql ?ty0 ?ty4) (yield-rewrite (bxor ?x ?y)))))))

  ;; ISLE: (rule (simplify (select ty (ne cty x y) (bxor ty x y) (all_zero ty))) (bxor ty x y))
  ((select (icmp ne ?x ?y) (bxor ?x ?y) (?op3 (?ty2) 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?ty2 ?ty0) (member ?op3 '(iconst vconst))) (yield-rewrite (bxor ?x ?y)))))
  ((select (icmp ne ?x ?y) (bxor ?x ?y) (f16const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f16 ?ty0) (yield-rewrite (bxor ?x ?y)))))
  ((select (icmp ne ?x ?y) (bxor ?x ?y) (f32const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f32 ?ty0) (yield-rewrite (bxor ?x ?y)))))
  ((select (icmp ne ?x ?y) (bxor ?x ?y) (f64const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f64 ?ty0) (yield-rewrite (bxor ?x ?y)))))
  ((select (icmp ne ?x ?y) (bxor ?x ?y) (f128const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f128 ?ty0) (yield-rewrite (bxor ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (ne cty x y) (bxor ty y x) (all_zero ty))) (bxor ty x y))
  ((select (icmp ne ?x ?y) (bxor ?y ?x) (?op3 (?ty2) 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?ty2 ?ty0) (member ?op3 '(iconst vconst))) (yield-rewrite (bxor ?x ?y)))))
  ((select (icmp ne ?x ?y) (bxor ?y ?x) (f16const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f16 ?ty0) (yield-rewrite (bxor ?x ?y)))))
  ((select (icmp ne ?x ?y) (bxor ?y ?x) (f32const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f32 ?ty0) (yield-rewrite (bxor ?x ?y)))))
  ((select (icmp ne ?x ?y) (bxor ?y ?x) (f64const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f64 ?ty0) (yield-rewrite (bxor ?x ?y)))))
  ((select (icmp ne ?x ?y) (bxor ?y ?x) (f128const 0))
   :eval
   (when-let* ((?ty0 (clif-type ?x))) (when (eql 'f128 ?ty0) (yield-rewrite (bxor ?x ?y)))))

  ;; ISLE: (rule (simplify (select ty (eq cty k (all_zero _)) x (ishl ty x k))) (ishl ty x k))
  ((select (icmp eq ?k (?op1 (?t0) 0)) ?x (ishl ?x ?k))
   (ishl ?x ?k)
   :guard (member ?op1 '(iconst vconst)))
  ((select (icmp eq ?k (?op4 0)) ?x (ishl ?x ?k))
   (ishl ?x ?k)
   :guard (member ?op4 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (select ty (ne cty k (all_zero _)) (ishl ty x k) x)) (ishl ty x k))
  ((select (icmp ne ?k (?op1 (?t0) 0)) (ishl ?x ?k) ?x)
   (ishl ?x ?k)
   :guard (member ?op1 '(iconst vconst)))
  ((select (icmp ne ?k (?op4 0)) (ishl ?x ?k) ?x)
   (ishl ?x ?k)
   :guard (member ?op4 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (select ty (eq cty k (all_zero _)) x (ushr ty x k))) (ushr ty x k))
  ((select (icmp eq ?k (?op1 (?t0) 0)) ?x (ushr ?x ?k))
   (ushr ?x ?k)
   :guard (member ?op1 '(iconst vconst)))
  ((select (icmp eq ?k (?op4 0)) ?x (ushr ?x ?k))
   (ushr ?x ?k)
   :guard (member ?op4 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (select ty (ne cty k (all_zero _)) (ushr ty x k) x)) (ushr ty x k))
  ((select (icmp ne ?k (?op1 (?t0) 0)) (ushr ?x ?k) ?x)
   (ushr ?x ?k)
   :guard (member ?op1 '(iconst vconst)))
  ((select (icmp ne ?k (?op4 0)) (ushr ?x ?k) ?x)
   (ushr ?x ?k)
   :guard (member ?op4 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (select ty (eq cty k (all_zero _)) x (sshr ty x k))) (sshr ty x k))
  ((select (icmp eq ?k (?op1 (?t0) 0)) ?x (sshr ?x ?k))
   (sshr ?x ?k)
   :guard (member ?op1 '(iconst vconst)))
  ((select (icmp eq ?k (?op4 0)) ?x (sshr ?x ?k))
   (sshr ?x ?k)
   :guard (member ?op4 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (select ty (ne cty k (all_zero _)) (sshr ty x k) x)) (sshr ty x k))
  ((select (icmp ne ?k (?op1 (?t0) 0)) (sshr ?x ?k) ?x)
   (sshr ?x ?k)
   :guard (member ?op1 '(iconst vconst)))
  ((select (icmp ne ?k (?op4 0)) (sshr ?x ?k) ?x)
   (sshr ?x ?k)
   :guard (member ?op4 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (select ty (eq cty k (all_zero _)) x (rotl ty x k))) (rotl ty x k))
  ((select (icmp eq ?k (?op1 (?t0) 0)) ?x (rotl ?x ?k))
   (rotl ?x ?k)
   :guard (member ?op1 '(iconst vconst)))
  ((select (icmp eq ?k (?op4 0)) ?x (rotl ?x ?k))
   (rotl ?x ?k)
   :guard (member ?op4 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (select ty (ne cty k (all_zero _)) (rotl ty x k) x)) (rotl ty x k))
  ((select (icmp ne ?k (?op1 (?t0) 0)) (rotl ?x ?k) ?x)
   (rotl ?x ?k)
   :guard (member ?op1 '(iconst vconst)))
  ((select (icmp ne ?k (?op4 0)) (rotl ?x ?k) ?x)
   (rotl ?x ?k)
   :guard (member ?op4 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (select ty (eq cty k (all_zero _)) x (rotr ty x k))) (rotr ty x k))
  ((select (icmp eq ?k (?op1 (?t0) 0)) ?x (rotr ?x ?k))
   (rotr ?x ?k)
   :guard (member ?op1 '(iconst vconst)))
  ((select (icmp eq ?k (?op4 0)) ?x (rotr ?x ?k))
   (rotr ?x ?k)
   :guard (member ?op4 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (select ty (ne cty k (all_zero _)) (rotr ty x k) x)) (rotr ty x k))
  ((select (icmp ne ?k (?op1 (?t0) 0)) (rotr ?x ?k) ?x)
   (rotr ?x ?k)
   :guard (member ?op1 '(iconst vconst)))
  ((select (icmp ne ?k (?op4 0)) (rotr ?x ?k) ?x)
   (rotr ?x ?k)
   :guard (member ?op4 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify (bor (fits_in_64 ty) (select ty x (iconst ty y) (iconst ty z)) (iconst ty p)))
  ;; ISLE:     (select ty x (iconst ty (imm64_or ty y p)) (iconst ty (imm64_or ty z p))))
  ((bor (select ?x (iconst (?ty) (?y)) (iconst (?ty0) (?z))) (iconst (?ty1) (?p)))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty1 ?ty))
     (when-let* ((?x2 (match-fits-in-64 ?ty)))
       (when (eql ?x2 ?ty)
         (let* ((?v3 (imm64-or ?ty ?y ?p))
                (?v4 (imm64-or ?ty ?z ?p)))
           (yield-rewrite (select ?x (iconst (?ty) (?v3)) (iconst (?ty) (?v4)))))))))

  ;; ISLE: (rule (simplify (bor (fits_in_64 ty) (iconst ty x) (select ty y (iconst ty z) (iconst ty p))))
  ;; ISLE:     (select ty y (iconst ty (imm64_or ty x z)) (iconst ty (imm64_or ty x p))))
  ((bor (iconst (?ty) (?x)) (select ?y (iconst (?ty0) (?z)) (iconst (?ty1) (?p))))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty1 ?ty) (eql ?ty0 ?ty))
     (when-let* ((?x2 (match-fits-in-64 ?ty)))
       (when (eql ?x2 ?ty)
         (let* ((?v3 (imm64-or ?ty ?x ?z))
                (?v4 (imm64-or ?ty ?x ?p)))
           (yield-rewrite (select ?y (iconst (?ty) (?v3)) (iconst (?ty) (?v4)))))))))

  ;; ISLE: (rule (simplify (bxor (fits_in_64 ty) (select ty x (iconst ty y) (iconst ty z)) (iconst ty p)))
  ;; ISLE:     (select ty x (iconst ty (imm64_xor ty y p)) (iconst ty (imm64_xor ty z p))))
  ((bxor (select ?x (iconst (?ty) (?y)) (iconst (?ty0) (?z))) (iconst (?ty1) (?p)))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty1 ?ty))
     (when-let* ((?x2 (match-fits-in-64 ?ty)))
       (when (eql ?x2 ?ty)
         (let* ((?v3 (imm64-xor ?ty ?y ?p))
                (?v4 (imm64-xor ?ty ?z ?p)))
           (yield-rewrite (select ?x (iconst (?ty) (?v3)) (iconst (?ty) (?v4)))))))))

  ;; ISLE: (rule (simplify (bxor (fits_in_64 ty) (iconst ty x) (select ty y (iconst ty z) (iconst ty p))))
  ;; ISLE:     (select ty y (iconst ty (imm64_xor ty x z)) (iconst ty (imm64_xor ty x p))))
  ((bxor (iconst (?ty) (?x)) (select ?y (iconst (?ty0) (?z)) (iconst (?ty1) (?p))))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty1 ?ty) (eql ?ty0 ?ty))
     (when-let* ((?x2 (match-fits-in-64 ?ty)))
       (when (eql ?x2 ?ty)
         (let* ((?v3 (imm64-xor ?ty ?x ?z))
                (?v4 (imm64-xor ?ty ?x ?p)))
           (yield-rewrite (select ?y (iconst (?ty) (?v3)) (iconst (?ty) (?v4)))))))))

  ;; ISLE: (rule (simplify (isub (fits_in_64 ty) (iconst ty x) (select ty y (iconst ty z) (iconst ty p))))
  ;; ISLE:     (select ty y (iconst ty (imm64_sub ty x z)) (iconst ty (imm64_sub ty x p))))
  ((isub (iconst (?ty) (?x)) (select ?y (iconst (?ty0) (?z)) (iconst (?ty1) (?p))))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty1 ?ty) (eql ?ty0 ?ty))
     (when-let* ((?x2 (match-fits-in-64 ?ty)))
       (when (eql ?x2 ?ty)
         (let* ((?v3 (imm64-sub ?ty ?x ?z))
                (?v4 (imm64-sub ?ty ?x ?p)))
           (yield-rewrite (select ?y (iconst (?ty) (?v3)) (iconst (?ty) (?v4)))))))))

  ;; ISLE: (rule (simplify (isub (fits_in_64 ty) (select ty x (iconst ty y) (iconst ty z)) (iconst ty p)))
  ;; ISLE:     (select ty x (iconst ty (imm64_sub ty y p)) (iconst ty (imm64_sub ty z p))))
  ((isub (select ?x (iconst (?ty) (?y)) (iconst (?ty0) (?z))) (iconst (?ty1) (?p)))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty1 ?ty))
     (when-let* ((?x2 (match-fits-in-64 ?ty)))
       (when (eql ?x2 ?ty)
         (let* ((?v3 (imm64-sub ?ty ?y ?p))
                (?v4 (imm64-sub ?ty ?z ?p)))
           (yield-rewrite (select ?x (iconst (?ty) (?v3)) (iconst (?ty) (?v4))))))))))


;;;; Translated from Cranelift's cranelift/codegen/src/opts/shifts.isle.

(defrw* shifts
  ;; ISLE: (rule (simplify (ishl ty x (all_zero ty))) (subsume x))
  ((ishl ?x (?op0 (?ty) 0))
   :eval
   (when (member ?op0 '(iconst vconst))
     (when-let* ((?ty1 (clif-type ?x))) (when (eql ?ty1 ?ty) (yield-rewrite ?x)))))
  ((ishl ?x (?op2 0))
   :eval
   (when (member ?op2 '(f16const f32const f64const f128const))
     (let ((?ty3 (fixed-clif-type ?op2)))
       (when-let* ((?ty4 (clif-type ?x))) (when (eql ?ty4 ?ty3) (yield-rewrite ?x))))))

  ;; ISLE: (rule (simplify (ushr ty x (all_zero ty))) (subsume x))
  ((ushr ?x (?op0 (?ty) 0))
   :eval
   (when (member ?op0 '(iconst vconst))
     (when-let* ((?ty1 (clif-type ?x))) (when (eql ?ty1 ?ty) (yield-rewrite ?x)))))
  ((ushr ?x (?op2 0))
   :eval
   (when (member ?op2 '(f16const f32const f64const f128const))
     (let ((?ty3 (fixed-clif-type ?op2)))
       (when-let* ((?ty4 (clif-type ?x))) (when (eql ?ty4 ?ty3) (yield-rewrite ?x))))))

  ;; ISLE: (rule (simplify (sshr ty x (all_zero ty))) (subsume x))
  ((sshr ?x (?op0 (?ty) 0))
   :eval
   (when (member ?op0 '(iconst vconst))
     (when-let* ((?ty1 (clif-type ?x))) (when (eql ?ty1 ?ty) (yield-rewrite ?x)))))
  ((sshr ?x (?op2 0))
   :eval
   (when (member ?op2 '(f16const f32const f64const f128const))
     (let ((?ty3 (fixed-clif-type ?op2)))
       (when-let* ((?ty4 (clif-type ?x))) (when (eql ?ty4 ?ty3) (yield-rewrite ?x))))))

  ;; ISLE: (rule (simplify (rotr ty x (all_zero ty))) (subsume x))
  ((rotr ?x (?op0 (?ty) 0))
   :eval
   (when (member ?op0 '(iconst vconst))
     (when-let* ((?ty1 (clif-type ?x))) (when (eql ?ty1 ?ty) (yield-rewrite ?x)))))
  ((rotr ?x (?op2 0))
   :eval
   (when (member ?op2 '(f16const f32const f64const f128const))
     (let ((?ty3 (fixed-clif-type ?op2)))
       (when-let* ((?ty4 (clif-type ?x))) (when (eql ?ty4 ?ty3) (yield-rewrite ?x))))))

  ;; ISLE: (rule (simplify (rotl ty x (all_zero ty))) (subsume x))
  ((rotl ?x (?op0 (?ty) 0))
   :eval
   (when (member ?op0 '(iconst vconst))
     (when-let* ((?ty1 (clif-type ?x))) (when (eql ?ty1 ?ty) (yield-rewrite ?x)))))
  ((rotl ?x (?op2 0))
   :eval
   (when (member ?op2 '(f16const f32const f64const f128const))
     (let ((?ty3 (fixed-clif-type ?op2)))
       (when-let* ((?ty4 (clif-type ?x))) (when (eql ?ty4 ?ty3) (yield-rewrite ?x))))))

  ;; ISLE: (rule (simplify (ishl (fits_in_64 (ty_int ty)) (ushr ty x (iconst _ k)) (iconst _ k))) (let
  ;; ISLE:     ((mask Imm64 (imm64_shl ty (imm64 18446744073709551615) k))) (band ty x (iconst ty mask))))
  ((ishl (ushr ?x (iconst ?t0 (?k))) (iconst ?t2 (?k3)))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (eql ?k3 ?k)
       (when-let* ((?x4 (match-fits-in-64 ?ty1))
                   (?x5 (match-ty-int ?x4)))
         (when (eql ?x5 ?ty1)
           (let ((?mask (imm64-shl ?ty1 (imm64 18446744073709551615) ?k)))
             (yield-rewrite (band ?x (iconst (?ty1) (?mask))))))))))

  ;; ISLE: (rule (simplify (ishl (fits_in_64 (ty_int ty)) (sshr ty x (iconst _ k)) (iconst _ k))) (let
  ;; ISLE:     ((mask Imm64 (imm64_shl ty (imm64 18446744073709551615) k))) (band ty x (iconst ty mask))))
  ((ishl (sshr ?x (iconst ?t0 (?k))) (iconst ?t2 (?k3)))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (eql ?k3 ?k)
       (when-let* ((?x4 (match-fits-in-64 ?ty1))
                   (?x5 (match-ty-int ?x4)))
         (when (eql ?x5 ?ty1)
           (let ((?mask (imm64-shl ?ty1 (imm64 18446744073709551615) ?k)))
             (yield-rewrite (band ?x (iconst (?ty1) (?mask))))))))))

  ;; ISLE: (rule (simplify (ushr (fits_in_64 (ty_int ty)) (ishl ty x (iconst _ k)) (iconst _ k))) (band ty
  ;; ISLE:     x (iconst ty (imm64_ushr ty (imm64 (ty_mask ty)) k))))
  ((ushr (ishl ?x (iconst ?t0 (?k))) (iconst ?t2 (?k3)))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (eql ?k3 ?k)
       (when-let* ((?x4 (match-fits-in-64 ?ty1))
                   (?x5 (match-ty-int ?x4)))
         (when (eql ?x5 ?ty1)
           (let ((?v6 (imm64-ushr ?ty1 (imm64 (ty-mask ?ty1)) ?k)))
             (yield-rewrite (band ?x (iconst (?ty1) (?v6))))))))))

  ;; ISLE: (rule (simplify (sshr wide (ishl wide (uextend wide x @ (value_type narrow)) (iconst_u _
  ;; ISLE:     shift_u64)) (iconst_u _ shift_u64))) (if-let true (u64_eq shift_u64 (u64_wrapping_sub
  ;; ISLE:     (ty_bits_u64 wide) (ty_bits_u64 narrow)))) (sextend wide x))
  ((sshr (ishl (uextend (?wide) ?x) (iconst ?t1 (?shift_u64))) (iconst ?t2 (?shift_u643)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?shift_u643 ?shift_u64) (u64-eq ?shift_u64 (u64-wrapping-sub (ty-bits-u64 ?wide) (ty-bits-u64 ?ty0))))
       (yield-rewrite (sextend (?wide) ?x)))))

  ;; ISLE: (rule (simplify (sshr wide (ishl wide x @ (uextend wide (value_type narrow)) (iconst_u _
  ;; ISLE:     shift_u64)) (iconst_u _ shift_u64))) (if-let true (u64_lt shift_u64 (u64_wrapping_sub
  ;; ISLE:     (ty_bits_u64 wide) (ty_bits_u64 narrow)))) x)
  ((sshr (ishl (uextend (?wide) ?val0) (iconst ?t2 (?shift_u64))) (iconst ?t3 (?shift_u644)))
   :eval
   (when-let* ((?ty1 (clif-type ?val0)))
     (when (and (eql ?shift_u644 ?shift_u64) (u64-lt ?shift_u64 (u64-wrapping-sub (ty-bits-u64 ?wide) (ty-bits-u64 ?ty1))))
       (yield-rewrite (uextend (?wide) ?val0)))))

  ;; ISLE: (rule (simplify (sshr wide (ishl wide x @ (sextend wide (value_type narrow)) (iconst_u _
  ;; ISLE:     shift_u64)) (iconst_u _ shift_u64))) (if-let true (u64_lt_eq shift_u64 (u64_wrapping_sub
  ;; ISLE:     (ty_bits_u64 wide) (ty_bits_u64 narrow)))) x)
  ((sshr (ishl (sextend (?wide) ?val0) (iconst ?t2 (?shift_u64))) (iconst ?t3 (?shift_u644)))
   :eval
   (when-let* ((?ty1 (clif-type ?val0)))
     (when (and (eql ?shift_u644 ?shift_u64) (u64-lt-eq ?shift_u64 (u64-wrapping-sub (ty-bits-u64 ?wide) (ty-bits-u64 ?ty1))))
       (yield-rewrite (sextend (?wide) ?val0)))))

  ;; ISLE: (rule (simplify (sshr (ty_int ty) (ishl ty x (iconst _ shift)) (iconst _ shift))) (if-let
  ;; ISLE:     (u64_from_imm64 shift_u64) shift) (if-let (u64_extract_non_zero shift_amt) (u64_and
  ;; ISLE:     shift_u64 (ty_shift_mask ty))) (if-let ty_small (shift_amt_to_type (u64_wrapping_sub
  ;; ISLE:     (ty_bits ty) shift_amt))) (sextend ty (ireduce ty_small x)))
  ((sshr (ishl ?x (iconst ?t0 (?shift))) (iconst ?t2 (?shift3)))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (eql ?shift3 ?shift)
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (eql ?x4 ?ty1)
           (let ((?a5 (u64-and ?shift (ty-shift-mask ?ty1))))
             (when-let* ((?x6 (match-u64-matches-non-zero ?a5))
                         (?r7 (shift-amt-to-type (u64-wrapping-sub (ty-bits ?ty1) ?a5))))
               (yield-rewrite (sextend (?ty1) (ireduce (?r7) ?x))))))))))

  ;; ISLE: (rule (simplify (ushr (ty_int ty) (ishl ty x (iconst _ shift)) (iconst _ shift))) (if-let
  ;; ISLE:     (u64_from_imm64 shift_u64) shift) (if-let (u64_extract_non_zero shift_amt) (u64_and
  ;; ISLE:     shift_u64 (ty_shift_mask ty))) (if-let ty_small (shift_amt_to_type (u64_wrapping_sub
  ;; ISLE:     (ty_bits ty) shift_amt))) (uextend ty (ireduce ty_small x)))
  ((ushr (ishl ?x (iconst ?t0 (?shift))) (iconst ?t2 (?shift3)))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (eql ?shift3 ?shift)
       (when-let* ((?x4 (match-ty-int ?ty1)))
         (when (eql ?x4 ?ty1)
           (let ((?a5 (u64-and ?shift (ty-shift-mask ?ty1))))
             (when-let* ((?x6 (match-u64-matches-non-zero ?a5))
                         (?r7 (shift-amt-to-type (u64-wrapping-sub (ty-bits ?ty1) ?a5))))
               (yield-rewrite (uextend (?ty1) (ireduce (?r7) ?x))))))))))

  ;; ISLE: (rule (simplify (ineg ty (ushr ty x sconst @ (iconst_u ty shift_amt)))) (if-let true (u64_eq
  ;; ISLE:     shift_amt (ty_shift_mask ty))) (sshr ty x sconst))
  ((ineg (ushr ?x (iconst (?ty) (?shift_amt))))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (and (eql ?ty0 ?ty) (eql ?ty0 ?ty) (u64-eq ?shift_amt (ty-shift-mask ?ty)))
       (yield-rewrite (sshr ?x (iconst (?ty) (?shift_amt)))))))

  ;; ISLE: (rule (simplify (ishl ty x (ireduce _ y @ (value_type (fits_in_64 _))))) (ishl ty x y))
  ((ishl ?x (ireduce ?t0 ?y))
   :eval
   (when-let* ((?ty1 (clif-type ?y)) (?x2 (match-fits-in-64 ?ty1))) (yield-rewrite (ishl ?x ?y))))

  ;; ISLE: (rule (simplify (ishl ty x (uextend _ y))) (ishl ty x y))
  ((ishl ?x (uextend ?t0 ?y))
   (ishl ?x ?y))

  ;; ISLE: (rule (simplify (ishl ty x (sextend _ y))) (ishl ty x y))
  ((ishl ?x (sextend ?t0 ?y))
   (ishl ?x ?y))

  ;; ISLE: (rule (simplify (ushr ty x (ireduce _ y @ (value_type (fits_in_64 _))))) (ushr ty x y))
  ((ushr ?x (ireduce ?t0 ?y))
   :eval
   (when-let* ((?ty1 (clif-type ?y)) (?x2 (match-fits-in-64 ?ty1))) (yield-rewrite (ushr ?x ?y))))

  ;; ISLE: (rule (simplify (ushr ty x (uextend _ y))) (ushr ty x y))
  ((ushr ?x (uextend ?t0 ?y))
   (ushr ?x ?y))

  ;; ISLE: (rule (simplify (ushr ty x (sextend _ y))) (ushr ty x y))
  ((ushr ?x (sextend ?t0 ?y))
   (ushr ?x ?y))

  ;; ISLE: (rule (simplify (sshr ty x (ireduce _ y @ (value_type (fits_in_64 _))))) (sshr ty x y))
  ((sshr ?x (ireduce ?t0 ?y))
   :eval
   (when-let* ((?ty1 (clif-type ?y)) (?x2 (match-fits-in-64 ?ty1))) (yield-rewrite (sshr ?x ?y))))

  ;; ISLE: (rule (simplify (sshr ty x (uextend _ y))) (sshr ty x y))
  ((sshr ?x (uextend ?t0 ?y))
   (sshr ?x ?y))

  ;; ISLE: (rule (simplify (sshr ty x (sextend _ y))) (sshr ty x y))
  ((sshr ?x (sextend ?t0 ?y))
   (sshr ?x ?y))

  ;; ISLE: (rule (simplify (rotr ty x (ireduce _ y @ (value_type (fits_in_64 _))))) (rotr ty x y))
  ((rotr ?x (ireduce ?t0 ?y))
   :eval
   (when-let* ((?ty1 (clif-type ?y)) (?x2 (match-fits-in-64 ?ty1))) (yield-rewrite (rotr ?x ?y))))

  ;; ISLE: (rule (simplify (rotr ty x (uextend _ y))) (rotr ty x y))
  ((rotr ?x (uextend ?t0 ?y))
   (rotr ?x ?y))

  ;; ISLE: (rule (simplify (rotr ty x (sextend _ y))) (rotr ty x y))
  ((rotr ?x (sextend ?t0 ?y))
   (rotr ?x ?y))

  ;; ISLE: (rule (simplify (rotl ty x (ireduce _ y @ (value_type (fits_in_64 _))))) (rotl ty x y))
  ((rotl ?x (ireduce ?t0 ?y))
   :eval
   (when-let* ((?ty1 (clif-type ?y)) (?x2 (match-fits-in-64 ?ty1))) (yield-rewrite (rotl ?x ?y))))

  ;; ISLE: (rule (simplify (rotl ty x (uextend _ y))) (rotl ty x y))
  ((rotl ?x (uextend ?t0 ?y))
   (rotl ?x ?y))

  ;; ISLE: (rule (simplify (rotl ty x (sextend _ y))) (rotl ty x y))
  ((rotl ?x (sextend ?t0 ?y))
   (rotl ?x ?y))

  ;; ISLE: (rule (simplify (ishl ty x (iconcat _ y _))) (ishl ty x y))
  ((ishl ?x (iconcat ?y ?_0))
   (ishl ?x ?y))

  ;; ISLE: (rule (simplify (ushr ty x (iconcat _ y _))) (ushr ty x y))
  ((ushr ?x (iconcat ?y ?_0))
   (ushr ?x ?y))

  ;; ISLE: (rule (simplify (sshr ty x (iconcat _ y _))) (sshr ty x y))
  ((sshr ?x (iconcat ?y ?_0))
   (sshr ?x ?y))

  ;; ISLE: (rule (simplify (rotr ty x (iconcat _ y _))) (rotr ty x y))
  ((rotr ?x (iconcat ?y ?_0))
   (rotr ?x ?y))

  ;; ISLE: (rule (simplify (rotl ty x (iconcat _ y _))) (rotl ty x y))
  ((rotl ?x (iconcat ?y ?_0))
   (rotl ?x ?y))

  ;; ISLE: (rule (simplify (ishl ty (ishl ty x (iconst_u kty k1)) (iconst_u _ k2))) (if-let shift_amt
  ;; ISLE:     (u64_wrapping_add (u64_and k1 (ty_shift_mask ty)) (u64_and k2 (ty_shift_mask ty)))) (if-let
  ;; ISLE:     true (u64_lt shift_amt (ty_bits_u64 (lane_type ty)))) (ishl ty x (iconst_u kty shift_amt)))
  ((ishl (ishl ?x (iconst (?kty) (?k1))) (iconst ?t1 (?k2)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (let ((?shift_amt
             (u64-wrapping-add (u64-and ?k1 (ty-shift-mask ?ty0)) (u64-and ?k2 (ty-shift-mask ?ty0)))))
       (when (u64-lt ?shift_amt (ty-bits-u64 (lane-type ?ty0)))
         (block c0
           (when-let* ((?x2 (match-ty-vec128 ?kty)))
             (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
               (when (u64-lt-eq ?shift_amt (ty-umax ?x3))
                 (let ((?v4 (imm64 ?shift_amt)))
                   (yield-rewrite (ishl ?x (splat (?x2) (iconst (?x3) (?v4))))))))
             (return-from c0))
           (when (eq ?kty 'i128)
             (when (u64-lt-eq ?shift_amt (ty-umax 'i64))
               (let ((?v5 (imm64 ?shift_amt)))
                 (yield-rewrite (ishl ?x (uextend i128 (iconst i64 (?v5)))))))
             (return-from c0))
           (when-let* ((?x6 (match-ty-int ?kty))
                       (?x7 (match-fits-in-64 ?x6)))
             (when (u64-lt-eq ?shift_amt (ty-umax ?x7))
               (let ((?v8 (imm64 ?shift_amt))) (yield-rewrite (ishl ?x (iconst (?x7) (?v8))))))))))))

  ;; ISLE: (rule (simplify (ushr ty (ushr ty x (iconst_u kty k1)) (iconst_u _ k2))) (if-let shift_amt
  ;; ISLE:     (u64_wrapping_add (u64_and k1 (ty_shift_mask ty)) (u64_and k2 (ty_shift_mask ty)))) (if-let
  ;; ISLE:     true (u64_lt shift_amt (ty_bits_u64 (lane_type ty)))) (ushr ty x (iconst_u kty shift_amt)))
  ((ushr (ushr ?x (iconst (?kty) (?k1))) (iconst ?t1 (?k2)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (let ((?shift_amt
             (u64-wrapping-add (u64-and ?k1 (ty-shift-mask ?ty0)) (u64-and ?k2 (ty-shift-mask ?ty0)))))
       (when (u64-lt ?shift_amt (ty-bits-u64 (lane-type ?ty0)))
         (block c0
           (when-let* ((?x2 (match-ty-vec128 ?kty)))
             (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
               (when (u64-lt-eq ?shift_amt (ty-umax ?x3))
                 (let ((?v4 (imm64 ?shift_amt)))
                   (yield-rewrite (ushr ?x (splat (?x2) (iconst (?x3) (?v4))))))))
             (return-from c0))
           (when (eq ?kty 'i128)
             (when (u64-lt-eq ?shift_amt (ty-umax 'i64))
               (let ((?v5 (imm64 ?shift_amt)))
                 (yield-rewrite (ushr ?x (uextend i128 (iconst i64 (?v5)))))))
             (return-from c0))
           (when-let* ((?x6 (match-ty-int ?kty))
                       (?x7 (match-fits-in-64 ?x6)))
             (when (u64-lt-eq ?shift_amt (ty-umax ?x7))
               (let ((?v8 (imm64 ?shift_amt))) (yield-rewrite (ushr ?x (iconst (?x7) (?v8))))))))))))

  ;; ISLE: (rule (simplify (sshr ty (sshr ty x (iconst_u kty k1)) (iconst_u _ k2))) (if-let shift_amt
  ;; ISLE:     (u64_wrapping_add (u64_and k1 (ty_shift_mask ty)) (u64_and k2 (ty_shift_mask ty)))) (if-let
  ;; ISLE:     true (u64_lt shift_amt (ty_bits_u64 (lane_type ty)))) (sshr ty x (iconst_u kty shift_amt)))
  ((sshr (sshr ?x (iconst (?kty) (?k1))) (iconst ?t1 (?k2)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (let ((?shift_amt
             (u64-wrapping-add (u64-and ?k1 (ty-shift-mask ?ty0)) (u64-and ?k2 (ty-shift-mask ?ty0)))))
       (when (u64-lt ?shift_amt (ty-bits-u64 (lane-type ?ty0)))
         (block c0
           (when-let* ((?x2 (match-ty-vec128 ?kty)))
             (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
               (when (u64-lt-eq ?shift_amt (ty-umax ?x3))
                 (let ((?v4 (imm64 ?shift_amt)))
                   (yield-rewrite (sshr ?x (splat (?x2) (iconst (?x3) (?v4))))))))
             (return-from c0))
           (when (eq ?kty 'i128)
             (when (u64-lt-eq ?shift_amt (ty-umax 'i64))
               (let ((?v5 (imm64 ?shift_amt)))
                 (yield-rewrite (sshr ?x (uextend i128 (iconst i64 (?v5)))))))
             (return-from c0))
           (when-let* ((?x6 (match-ty-int ?kty))
                       (?x7 (match-fits-in-64 ?x6)))
             (when (u64-lt-eq ?shift_amt (ty-umax ?x7))
               (let ((?v8 (imm64 ?shift_amt))) (yield-rewrite (sshr ?x (iconst (?x7) (?v8))))))))))))

  ;; ISLE: (rule (simplify (ishl ty (ishl ty x (iconst_u _ k1)) (iconst_u _ k2))) (if-let shift_amt
  ;; ISLE:     (u64_wrapping_add (u64_and k1 (ty_shift_mask ty)) (u64_and k2 (ty_shift_mask ty)))) (if-let
  ;; ISLE:     true (u64_lt_eq (ty_bits_u64 ty) shift_amt)) (subsume (all_zero ty)))
  ((ishl (ishl ?x (iconst ?t0 (?k1))) (iconst ?t2 (?k2)))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (let ((?shift_amt
             (u64-wrapping-add (u64-and ?k1 (ty-shift-mask ?ty1)) (u64-and ?k2 (ty-shift-mask ?ty1)))))
       (when (u64-lt-eq (ty-bits-u64 ?ty1) ?shift_amt)
         (block c0
           (when-let* ((?x3 (match-ty-vector ?ty1)))
             (yield-rewrite (vconst (?x3) 0))
             (return-from c0))
           (when (eq ?ty1 'f128) (yield-rewrite (f128const 0)) (return-from c0))
           (when (eq ?ty1 'f64) (yield-rewrite (f64const 0)) (return-from c0))
           (when (eq ?ty1 'f32) (yield-rewrite (f32const 0)) (return-from c0))
           (when (eq ?ty1 'f16) (yield-rewrite (f16const 0)) (return-from c0))
           (when-let* ((?x4 (match-ty-int ?ty1)))
             (block c1
               (when (eq ?x4 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
               (when-let* ((?x5 (match-fits-in-64 ?x4))) (yield-rewrite (iconst (?x5) 0))))))))))

  ;; ISLE: (rule (simplify (ushr ty (ushr ty x (iconst_u _ k1)) (iconst_u _ k2))) (if-let shift_amt
  ;; ISLE:     (u64_wrapping_add (u64_and k1 (ty_shift_mask ty)) (u64_and k2 (ty_shift_mask ty)))) (if-let
  ;; ISLE:     true (u64_lt_eq (ty_bits_u64 ty) shift_amt)) (subsume (all_zero ty)))
  ((ushr (ushr ?x (iconst ?t0 (?k1))) (iconst ?t2 (?k2)))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (let ((?shift_amt
             (u64-wrapping-add (u64-and ?k1 (ty-shift-mask ?ty1)) (u64-and ?k2 (ty-shift-mask ?ty1)))))
       (when (u64-lt-eq (ty-bits-u64 ?ty1) ?shift_amt)
         (block c0
           (when-let* ((?x3 (match-ty-vector ?ty1)))
             (yield-rewrite (vconst (?x3) 0))
             (return-from c0))
           (when (eq ?ty1 'f128) (yield-rewrite (f128const 0)) (return-from c0))
           (when (eq ?ty1 'f64) (yield-rewrite (f64const 0)) (return-from c0))
           (when (eq ?ty1 'f32) (yield-rewrite (f32const 0)) (return-from c0))
           (when (eq ?ty1 'f16) (yield-rewrite (f16const 0)) (return-from c0))
           (when-let* ((?x4 (match-ty-int ?ty1)))
             (block c1
               (when (eq ?x4 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
               (when-let* ((?x5 (match-fits-in-64 ?x4))) (yield-rewrite (iconst (?x5) 0))))))))))

  ;; ISLE: (rule (simplify (rotl ty (rotr ty x y) y)) (subsume x))
  ((rotl (rotr ?x ?y) ?y)
   ?x)

  ;; ISLE: (rule (simplify (rotr ty (rotl ty x y) y)) (subsume x))
  ((rotr (rotl ?x ?y) ?y)
   ?x)

  ;; ISLE: (rule (simplify (rotl ty (rotl ty x y @ (iconst _ _)) z)) (rotl ty x (iadd_uextend y z)))
  ((rotl (rotl ?x (iconst (?t0) ?_1)) ?z)
   :eval
   (when-let* ((?ty3 (clif-type ?z)))
     (cond ((u64-lt (ty-bits-u64 ?ty3) (ty-bits-u64 ?t0))
            (yield-rewrite (rotl ?x (iadd (iconst (?t0) ?_1) (uextend (?t0) ?z)))))
           ((u64-lt (ty-bits-u64 ?t0) (ty-bits-u64 ?ty3))
            (yield-rewrite (rotl ?x (iadd (uextend (?ty3) (iconst (?t0) ?_1)) ?z))))
           ((eql ?ty3 ?t0) (yield-rewrite (rotl ?x (iadd (iconst (?t0) ?_1) ?z)))))))

  ;; ISLE: (rule (simplify (rotl ty (rotl ty x y) z @ (iconst _ _))) (rotl ty x (iadd_uextend y z)))
  ((rotl (rotl ?x ?y) (iconst (?t1) ?_2))
   :eval
   (when-let* ((?ty3 (clif-type ?y)))
     (cond ((u64-lt (ty-bits-u64 ?t1) (ty-bits-u64 ?ty3))
            (yield-rewrite (rotl ?x (iadd ?y (uextend (?ty3) (iconst (?t1) ?_2))))))
           ((u64-lt (ty-bits-u64 ?ty3) (ty-bits-u64 ?t1))
            (yield-rewrite (rotl ?x (iadd (uextend (?t1) ?y) (iconst (?t1) ?_2)))))
           ((eql ?t1 ?ty3) (yield-rewrite (rotl ?x (iadd ?y (iconst (?t1) ?_2))))))))

  ;; ISLE: (rule (simplify (rotr ty (rotr ty x y @ (iconst _ _)) z)) (rotr ty x (iadd_uextend y z)))
  ((rotr (rotr ?x (iconst (?t0) ?_1)) ?z)
   :eval
   (when-let* ((?ty3 (clif-type ?z)))
     (cond ((u64-lt (ty-bits-u64 ?ty3) (ty-bits-u64 ?t0))
            (yield-rewrite (rotr ?x (iadd (iconst (?t0) ?_1) (uextend (?t0) ?z)))))
           ((u64-lt (ty-bits-u64 ?t0) (ty-bits-u64 ?ty3))
            (yield-rewrite (rotr ?x (iadd (uextend (?ty3) (iconst (?t0) ?_1)) ?z))))
           ((eql ?ty3 ?t0) (yield-rewrite (rotr ?x (iadd (iconst (?t0) ?_1) ?z)))))))

  ;; ISLE: (rule (simplify (rotr ty (rotr ty x y) z @ (iconst _ _))) (rotr ty x (iadd_uextend y z)))
  ((rotr (rotr ?x ?y) (iconst (?t1) ?_2))
   :eval
   (when-let* ((?ty3 (clif-type ?y)))
     (cond ((u64-lt (ty-bits-u64 ?t1) (ty-bits-u64 ?ty3))
            (yield-rewrite (rotr ?x (iadd ?y (uextend (?ty3) (iconst (?t1) ?_2))))))
           ((u64-lt (ty-bits-u64 ?ty3) (ty-bits-u64 ?t1))
            (yield-rewrite (rotr ?x (iadd (uextend (?t1) ?y) (iconst (?t1) ?_2)))))
           ((eql ?t1 ?ty3) (yield-rewrite (rotr ?x (iadd ?y (iconst (?t1) ?_2))))))))

  ;; ISLE: (rule (simplify (rotr ty (rotl ty x y @ (iconst _ _)) z)) (rotl ty x (isub_uextend y z)))
  ((rotr (rotl ?x (iconst (?t0) ?_1)) ?z)
   :eval
   (when-let* ((?ty3 (clif-type ?z)))
     (cond ((u64-lt (ty-bits-u64 ?ty3) (ty-bits-u64 ?t0))
            (yield-rewrite (rotl ?x (isub (iconst (?t0) ?_1) (uextend (?t0) ?z)))))
           ((u64-lt (ty-bits-u64 ?t0) (ty-bits-u64 ?ty3))
            (yield-rewrite (rotl ?x (isub (uextend (?ty3) (iconst (?t0) ?_1)) ?z))))
           ((eql ?ty3 ?t0) (yield-rewrite (rotl ?x (isub (iconst (?t0) ?_1) ?z)))))))

  ;; ISLE: (rule (simplify (rotr ty (rotl ty x y) z @ (iconst _ _))) (rotl ty x (isub_uextend y z)))
  ((rotr (rotl ?x ?y) (iconst (?t1) ?_2))
   :eval
   (when-let* ((?ty3 (clif-type ?y)))
     (cond ((u64-lt (ty-bits-u64 ?t1) (ty-bits-u64 ?ty3))
            (yield-rewrite (rotl ?x (isub ?y (uextend (?ty3) (iconst (?t1) ?_2))))))
           ((u64-lt (ty-bits-u64 ?ty3) (ty-bits-u64 ?t1))
            (yield-rewrite (rotl ?x (isub (uextend (?t1) ?y) (iconst (?t1) ?_2)))))
           ((eql ?t1 ?ty3) (yield-rewrite (rotl ?x (isub ?y (iconst (?t1) ?_2))))))))

  ;; ISLE: (rule (simplify (rotl ty (rotr ty x y @ (iconst _ _)) z)) (rotr ty x (isub_uextend y z)))
  ((rotl (rotr ?x (iconst (?t0) ?_1)) ?z)
   :eval
   (when-let* ((?ty3 (clif-type ?z)))
     (cond ((u64-lt (ty-bits-u64 ?ty3) (ty-bits-u64 ?t0))
            (yield-rewrite (rotr ?x (isub (iconst (?t0) ?_1) (uextend (?t0) ?z)))))
           ((u64-lt (ty-bits-u64 ?t0) (ty-bits-u64 ?ty3))
            (yield-rewrite (rotr ?x (isub (uextend (?ty3) (iconst (?t0) ?_1)) ?z))))
           ((eql ?ty3 ?t0) (yield-rewrite (rotr ?x (isub (iconst (?t0) ?_1) ?z)))))))

  ;; ISLE: (rule (simplify (rotl ty (rotr ty x y) z @ (iconst _ _))) (rotr ty x (isub_uextend y z)))
  ((rotl (rotr ?x ?y) (iconst (?t1) ?_2))
   :eval
   (when-let* ((?ty3 (clif-type ?y)))
     (cond ((u64-lt (ty-bits-u64 ?t1) (ty-bits-u64 ?ty3))
            (yield-rewrite (rotr ?x (isub ?y (uextend (?ty3) (iconst (?t1) ?_2))))))
           ((u64-lt (ty-bits-u64 ?ty3) (ty-bits-u64 ?t1))
            (yield-rewrite (rotr ?x (isub (uextend (?t1) ?y) (iconst (?t1) ?_2)))))
           ((eql ?t1 ?ty3) (yield-rewrite (rotr ?x (isub ?y (iconst (?t1) ?_2))))))))

  ;; ISLE: (rule (simplify (rotr ty (rotr ty x y @ (value_type kty)) z @ (value_type kty))) (rotr ty x
  ;; ISLE:     (iadd_uextend y z)))
  ((rotr (rotr ?x ?y) ?z)
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (clif-type ?z)))
     (when (eql ?ty2 ?ty0)
       (cond ((u64-lt (ty-bits-u64 ?ty2) (ty-bits-u64 ?ty0))
              (yield-rewrite (rotr ?x (iadd ?y (uextend (?ty0) ?z)))))
             ((u64-lt (ty-bits-u64 ?ty0) (ty-bits-u64 ?ty2))
              (yield-rewrite (rotr ?x (iadd (uextend (?ty2) ?y) ?z))))
             ((eql ?ty2 ?ty0) (yield-rewrite (rotr ?x (iadd ?y ?z))))))))

  ;; ISLE: (rule (simplify (rotl ty (rotl ty x y @ (value_type kty)) z @ (value_type kty))) (rotl ty x
  ;; ISLE:     (iadd_uextend y z)))
  ((rotl (rotl ?x ?y) ?z)
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (clif-type ?z)))
     (when (eql ?ty2 ?ty0)
       (cond ((u64-lt (ty-bits-u64 ?ty2) (ty-bits-u64 ?ty0))
              (yield-rewrite (rotl ?x (iadd ?y (uextend (?ty0) ?z)))))
             ((u64-lt (ty-bits-u64 ?ty0) (ty-bits-u64 ?ty2))
              (yield-rewrite (rotl ?x (iadd (uextend (?ty2) ?y) ?z))))
             ((eql ?ty2 ?ty0) (yield-rewrite (rotl ?x (iadd ?y ?z))))))))

  ;; ISLE: (rule (simplify (rotr ty (rotl ty x y @ (value_type kty)) z @ (value_type kty))) (rotl ty x
  ;; ISLE:     (isub_uextend y z)))
  ((rotr (rotl ?x ?y) ?z)
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (clif-type ?z)))
     (when (eql ?ty2 ?ty0)
       (cond ((u64-lt (ty-bits-u64 ?ty2) (ty-bits-u64 ?ty0))
              (yield-rewrite (rotl ?x (isub ?y (uextend (?ty0) ?z)))))
             ((u64-lt (ty-bits-u64 ?ty0) (ty-bits-u64 ?ty2))
              (yield-rewrite (rotl ?x (isub (uextend (?ty2) ?y) ?z))))
             ((eql ?ty2 ?ty0) (yield-rewrite (rotl ?x (isub ?y ?z))))))))

  ;; ISLE: (rule (simplify (rotl ty (rotr ty x y @ (value_type kty)) z @ (value_type kty))) (rotr ty x
  ;; ISLE:     (isub_uextend y z)))
  ((rotl (rotr ?x ?y) ?z)
   :eval
   (when-let* ((?ty0 (clif-type ?y))
               (?ty2 (clif-type ?z)))
     (when (eql ?ty2 ?ty0)
       (cond ((u64-lt (ty-bits-u64 ?ty2) (ty-bits-u64 ?ty0))
              (yield-rewrite (rotr ?x (isub ?y (uextend (?ty0) ?z)))))
             ((u64-lt (ty-bits-u64 ?ty0) (ty-bits-u64 ?ty2))
              (yield-rewrite (rotr ?x (isub (uextend (?ty2) ?y) ?z))))
             ((eql ?ty2 ?ty0) (yield-rewrite (rotr ?x (isub ?y ?z))))))))

  ;; ISLE: (rule (simplify (rotr ty (iconst ty p) (select ty x (iconst ty y) (iconst ty z)))) (select ty x
  ;; ISLE:     (iconst ty (imm64_rotr ty p y)) (iconst ty (imm64_rotr ty p z))))
  ((rotr (iconst (?ty) (?p)) (select ?x (iconst (?ty0) (?y)) (iconst (?ty1) (?z))))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty1 ?ty) (eql ?ty0 ?ty))
     (let* ((?v2 (imm64-rotr ?ty ?p ?y))
            (?v3 (imm64-rotr ?ty ?p ?z)))
       (yield-rewrite (select ?x (iconst (?ty) (?v2)) (iconst (?ty) (?v3)))))))

  ;; ISLE: (rule (simplify (bor (ty_int ty) (ishl ty x k @ (iconst _ (u64_from_imm64 k1))) (ushr ty x
  ;; ISLE:     (iconst _ (u64_from_imm64 k2))))) (if-let true (u64_eq k2 (u64_wrapping_sub (ty_bits_u64
  ;; ISLE:     (lane_type ty)) k1))) (rotl ty x k))
  ((bor (ishl ?x (iconst ?t0 (?k1))) (ushr ?x (iconst ?t2 (?k2))))
   :eval
   (when-let* ((?ty1 (clif-type ?x))
               (?x3 (match-ty-int ?ty1)))
     (when (and (eql ?x3 ?ty1) (u64-eq ?k2 (u64-wrapping-sub (ty-bits-u64 (lane-type ?ty1)) ?k1)))
       (yield-rewrite (rotl ?x (iconst ?t0 (?k1)))))))

  ;; ISLE: (rule (simplify (bor (ty_int ty) (ushr ty x (iconst _ (u64_from_imm64 k2))) (ishl ty x k @
  ;; ISLE:     (iconst _ (u64_from_imm64 k1))))) (if-let true (u64_eq k2 (u64_wrapping_sub (ty_bits_u64
  ;; ISLE:     (lane_type ty)) k1))) (rotl ty x k))
  ((bor (ushr ?x (iconst ?t0 (?k2))) (ishl ?x (iconst ?t2 (?k1))))
   :eval
   (when-let* ((?ty1 (clif-type ?x))
               (?x3 (match-ty-int ?ty1)))
     (when (and (eql ?x3 ?ty1) (u64-eq ?k2 (u64-wrapping-sub (ty-bits-u64 (lane-type ?ty1)) ?k1)))
       (yield-rewrite (rotl ?x (iconst ?t2 (?k1)))))))

  ;; ISLE: (rule (simplify (ishl ty x (iconst_u kty k))) (if-let false (u64_eq k (u64_and k (ty_shift_mask
  ;; ISLE:     ty)))) (ishl ty x (iconst_u kty (u64_and k (ty_shift_mask ty)))))
  ((ishl ?x (iconst (?kty) (?k)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (not (u64-eq ?k (u64-and ?k (ty-shift-mask ?ty0))))
       (block c0
         (when-let* ((?x1 (match-ty-vec128 ?kty)))
           (let ((?c (u64-and ?k (ty-shift-mask ?ty0))))
             (when-let* ((?x2 (match-ty-int (lane-type ?x1))))
               (when (u64-lt-eq ?c (ty-umax ?x2))
                 (let ((?v3 (imm64 ?c))) (yield-rewrite (ishl ?x (splat (?x1) (iconst (?x2) (?v3))))))))
             (return-from c0)))
         (when (eq ?kty 'i128)
           (let ((?c (u64-and ?k (ty-shift-mask ?ty0))))
             (when (u64-lt-eq ?c (ty-umax 'i64))
               (let ((?v4 (imm64 ?c))) (yield-rewrite (ishl ?x (uextend i128 (iconst i64 (?v4)))))))
             (return-from c0)))
         (when-let* ((?x5 (match-ty-int ?kty))
                     (?x6 (match-fits-in-64 ?x5)))
           (let ((?c (u64-and ?k (ty-shift-mask ?ty0))))
             (when (u64-lt-eq ?c (ty-umax ?x6))
               (let ((?v7 (imm64 ?c))) (yield-rewrite (ishl ?x (iconst (?x6) (?v7))))))))))))

  ;; ISLE: (rule (simplify (ushr ty x (iconst_u kty k))) (if-let false (u64_eq k (u64_and k (ty_shift_mask
  ;; ISLE:     ty)))) (ushr ty x (iconst_u kty (u64_and k (ty_shift_mask ty)))))
  ((ushr ?x (iconst (?kty) (?k)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (not (u64-eq ?k (u64-and ?k (ty-shift-mask ?ty0))))
       (block c0
         (when-let* ((?x1 (match-ty-vec128 ?kty)))
           (let ((?c (u64-and ?k (ty-shift-mask ?ty0))))
             (when-let* ((?x2 (match-ty-int (lane-type ?x1))))
               (when (u64-lt-eq ?c (ty-umax ?x2))
                 (let ((?v3 (imm64 ?c))) (yield-rewrite (ushr ?x (splat (?x1) (iconst (?x2) (?v3))))))))
             (return-from c0)))
         (when (eq ?kty 'i128)
           (let ((?c (u64-and ?k (ty-shift-mask ?ty0))))
             (when (u64-lt-eq ?c (ty-umax 'i64))
               (let ((?v4 (imm64 ?c))) (yield-rewrite (ushr ?x (uextend i128 (iconst i64 (?v4)))))))
             (return-from c0)))
         (when-let* ((?x5 (match-ty-int ?kty))
                     (?x6 (match-fits-in-64 ?x5)))
           (let ((?c (u64-and ?k (ty-shift-mask ?ty0))))
             (when (u64-lt-eq ?c (ty-umax ?x6))
               (let ((?v7 (imm64 ?c))) (yield-rewrite (ushr ?x (iconst (?x6) (?v7))))))))))))

  ;; ISLE: (rule (simplify (sshr ty x (iconst_u kty k))) (if-let false (u64_eq k (u64_and k (ty_shift_mask
  ;; ISLE:     ty)))) (sshr ty x (iconst_u kty (u64_and k (ty_shift_mask ty)))))
  ((sshr ?x (iconst (?kty) (?k)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (not (u64-eq ?k (u64-and ?k (ty-shift-mask ?ty0))))
       (block c0
         (when-let* ((?x1 (match-ty-vec128 ?kty)))
           (let ((?c (u64-and ?k (ty-shift-mask ?ty0))))
             (when-let* ((?x2 (match-ty-int (lane-type ?x1))))
               (when (u64-lt-eq ?c (ty-umax ?x2))
                 (let ((?v3 (imm64 ?c))) (yield-rewrite (sshr ?x (splat (?x1) (iconst (?x2) (?v3))))))))
             (return-from c0)))
         (when (eq ?kty 'i128)
           (let ((?c (u64-and ?k (ty-shift-mask ?ty0))))
             (when (u64-lt-eq ?c (ty-umax 'i64))
               (let ((?v4 (imm64 ?c))) (yield-rewrite (sshr ?x (uextend i128 (iconst i64 (?v4)))))))
             (return-from c0)))
         (when-let* ((?x5 (match-ty-int ?kty))
                     (?x6 (match-fits-in-64 ?x5)))
           (let ((?c (u64-and ?k (ty-shift-mask ?ty0))))
             (when (u64-lt-eq ?c (ty-umax ?x6))
               (let ((?v7 (imm64 ?c))) (yield-rewrite (sshr ?x (iconst (?x6) (?v7))))))))))))

  ;; ISLE: (rule (simplify (rotr ty x (iconst_u kty k))) (if-let false (u64_eq k (u64_and k (ty_shift_mask
  ;; ISLE:     ty)))) (rotr ty x (iconst_u kty (u64_and k (ty_shift_mask ty)))))
  ((rotr ?x (iconst (?kty) (?k)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (not (u64-eq ?k (u64-and ?k (ty-shift-mask ?ty0))))
       (block c0
         (when-let* ((?x1 (match-ty-vec128 ?kty)))
           (let ((?c (u64-and ?k (ty-shift-mask ?ty0))))
             (when-let* ((?x2 (match-ty-int (lane-type ?x1))))
               (when (u64-lt-eq ?c (ty-umax ?x2))
                 (let ((?v3 (imm64 ?c))) (yield-rewrite (rotr ?x (splat (?x1) (iconst (?x2) (?v3))))))))
             (return-from c0)))
         (when (eq ?kty 'i128)
           (let ((?c (u64-and ?k (ty-shift-mask ?ty0))))
             (when (u64-lt-eq ?c (ty-umax 'i64))
               (let ((?v4 (imm64 ?c))) (yield-rewrite (rotr ?x (uextend i128 (iconst i64 (?v4)))))))
             (return-from c0)))
         (when-let* ((?x5 (match-ty-int ?kty))
                     (?x6 (match-fits-in-64 ?x5)))
           (let ((?c (u64-and ?k (ty-shift-mask ?ty0))))
             (when (u64-lt-eq ?c (ty-umax ?x6))
               (let ((?v7 (imm64 ?c))) (yield-rewrite (rotr ?x (iconst (?x6) (?v7))))))))))))

  ;; ISLE: (rule (simplify (rotl ty x (iconst_u kty k))) (if-let false (u64_eq k (u64_and k (ty_shift_mask
  ;; ISLE:     ty)))) (rotl ty x (iconst_u kty (u64_and k (ty_shift_mask ty)))))
  ((rotl ?x (iconst (?kty) (?k)))
   :eval
   (when-let* ((?ty0 (clif-type ?x)))
     (when (not (u64-eq ?k (u64-and ?k (ty-shift-mask ?ty0))))
       (block c0
         (when-let* ((?x1 (match-ty-vec128 ?kty)))
           (let ((?c (u64-and ?k (ty-shift-mask ?ty0))))
             (when-let* ((?x2 (match-ty-int (lane-type ?x1))))
               (when (u64-lt-eq ?c (ty-umax ?x2))
                 (let ((?v3 (imm64 ?c))) (yield-rewrite (rotl ?x (splat (?x1) (iconst (?x2) (?v3))))))))
             (return-from c0)))
         (when (eq ?kty 'i128)
           (let ((?c (u64-and ?k (ty-shift-mask ?ty0))))
             (when (u64-lt-eq ?c (ty-umax 'i64))
               (let ((?v4 (imm64 ?c))) (yield-rewrite (rotl ?x (uextend i128 (iconst i64 (?v4)))))))
             (return-from c0)))
         (when-let* ((?x5 (match-ty-int ?kty))
                     (?x6 (match-fits-in-64 ?x5)))
           (let ((?c (u64-and ?k (ty-shift-mask ?ty0))))
             (when (u64-lt-eq ?c (ty-umax ?x6))
               (let ((?v7 (imm64 ?c))) (yield-rewrite (rotl ?x (iconst (?x6) (?v7))))))))))))

  ;; ISLE: (rule (simplify (band ty (ishl ty x z) (ishl ty y z))) (ishl ty (band ty x y) z))
  ((band (ishl ?x ?z) (ishl ?y ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (ishl (band ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (bor ty (ishl ty x z) (ishl ty y z))) (ishl ty (bor ty x y) z))
  ((bor (ishl ?x ?z) (ishl ?y ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (ishl (bor ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (isub ty (ishl ty x z) (ishl ty y z))) (ishl ty (isub ty x y) z))
  ((isub (ishl ?x ?z) (ishl ?y ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (ishl (isub ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (iadd ty (ishl ty x z) (ishl ty y z))) (ishl ty (iadd ty x y) z))
  ((iadd (ishl ?x ?z) (ishl ?y ?z))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?y)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (ishl (iadd ?x ?y) ?z)))))

  ;; ISLE: (rule (simplify (ushr ty (band ty (ishl ty x y) z) y)) (band ty x (ushr ty z y)))
  ((ushr (band (ishl ?x ?y) ?z) ?y)
   (band ?x (ushr ?z ?y)))

  ;; ISLE: (rule (simplify (ushr ty (band ty x (ishl ty y z)) z)) (band ty y (ushr ty x z)))
  ((ushr (band ?x (ishl ?y ?z)) ?z)
   (band ?y (ushr ?x ?z)))

  ;; ISLE: (rule (simplify (ishl ty (all_zero ty) x)) (subsume (all_zero ty)))
  ((ishl (?op0 (?ty) 0) ?x)
   :eval
   (when (member ?op0 '(iconst vconst))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))
  ((ishl (?op4 0) ?x)
   :eval
   (when (member ?op4 '(f16const f32const f64const f128const))
     (let ((?ty5 (fixed-clif-type ?op4)))
       (block c3
         (when-let* ((?x6 (match-ty-vector ?ty5))) (yield-rewrite (vconst (?x6) 0)) (return-from c3))
         (when (eq ?ty5 'f128) (yield-rewrite (f128const 0)) (return-from c3))
         (when (eq ?ty5 'f64) (yield-rewrite (f64const 0)) (return-from c3))
         (when (eq ?ty5 'f32) (yield-rewrite (f32const 0)) (return-from c3))
         (when (eq ?ty5 'f16) (yield-rewrite (f16const 0)) (return-from c3))
         (when-let* ((?x7 (match-ty-int ?ty5)))
           (block c4
             (when (eq ?x7 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c4))
             (when-let* ((?x8 (match-fits-in-64 ?x7))) (yield-rewrite (iconst (?x8) 0)))))))))

  ;; ISLE: (rule (simplify (ushr ty (all_zero ty) x)) (subsume (all_zero ty)))
  ((ushr (?op0 (?ty) 0) ?x)
   :eval
   (when (member ?op0 '(iconst vconst))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))
  ((ushr (?op4 0) ?x)
   :eval
   (when (member ?op4 '(f16const f32const f64const f128const))
     (let ((?ty5 (fixed-clif-type ?op4)))
       (block c3
         (when-let* ((?x6 (match-ty-vector ?ty5))) (yield-rewrite (vconst (?x6) 0)) (return-from c3))
         (when (eq ?ty5 'f128) (yield-rewrite (f128const 0)) (return-from c3))
         (when (eq ?ty5 'f64) (yield-rewrite (f64const 0)) (return-from c3))
         (when (eq ?ty5 'f32) (yield-rewrite (f32const 0)) (return-from c3))
         (when (eq ?ty5 'f16) (yield-rewrite (f16const 0)) (return-from c3))
         (when-let* ((?x7 (match-ty-int ?ty5)))
           (block c4
             (when (eq ?x7 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c4))
             (when-let* ((?x8 (match-fits-in-64 ?x7))) (yield-rewrite (iconst (?x8) 0)))))))))

  ;; ISLE: (rule (simplify (sshr ty (all_zero ty) x)) (subsume (all_zero ty)))
  ((sshr (?op0 (?ty) 0) ?x)
   :eval
   (when (member ?op0 '(iconst vconst))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))
  ((sshr (?op4 0) ?x)
   :eval
   (when (member ?op4 '(f16const f32const f64const f128const))
     (let ((?ty5 (fixed-clif-type ?op4)))
       (block c3
         (when-let* ((?x6 (match-ty-vector ?ty5))) (yield-rewrite (vconst (?x6) 0)) (return-from c3))
         (when (eq ?ty5 'f128) (yield-rewrite (f128const 0)) (return-from c3))
         (when (eq ?ty5 'f64) (yield-rewrite (f64const 0)) (return-from c3))
         (when (eq ?ty5 'f32) (yield-rewrite (f32const 0)) (return-from c3))
         (when (eq ?ty5 'f16) (yield-rewrite (f16const 0)) (return-from c3))
         (when-let* ((?x7 (match-ty-int ?ty5)))
           (block c4
             (when (eq ?x7 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c4))
             (when-let* ((?x8 (match-fits-in-64 ?x7))) (yield-rewrite (iconst (?x8) 0)))))))))

  ;; ISLE: (rule (simplify (rotl ty (all_zero ty) x)) (subsume (all_zero ty)))
  ((rotl (?op0 (?ty) 0) ?x)
   :eval
   (when (member ?op0 '(iconst vconst))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))
  ((rotl (?op4 0) ?x)
   :eval
   (when (member ?op4 '(f16const f32const f64const f128const))
     (let ((?ty5 (fixed-clif-type ?op4)))
       (block c3
         (when-let* ((?x6 (match-ty-vector ?ty5))) (yield-rewrite (vconst (?x6) 0)) (return-from c3))
         (when (eq ?ty5 'f128) (yield-rewrite (f128const 0)) (return-from c3))
         (when (eq ?ty5 'f64) (yield-rewrite (f64const 0)) (return-from c3))
         (when (eq ?ty5 'f32) (yield-rewrite (f32const 0)) (return-from c3))
         (when (eq ?ty5 'f16) (yield-rewrite (f16const 0)) (return-from c3))
         (when-let* ((?x7 (match-ty-int ?ty5)))
           (block c4
             (when (eq ?x7 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c4))
             (when-let* ((?x8 (match-fits-in-64 ?x7))) (yield-rewrite (iconst (?x8) 0)))))))))

  ;; ISLE: (rule (simplify (rotr ty (all_zero ty) x)) (subsume (all_zero ty)))
  ((rotr (?op0 (?ty) 0) ?x)
   :eval
   (when (member ?op0 '(iconst vconst))
     (block c0
       (when-let* ((?x1 (match-ty-vector ?ty))) (yield-rewrite (vconst (?x1) 0)) (return-from c0))
       (when (eq ?ty 'f128) (yield-rewrite (f128const 0)) (return-from c0))
       (when (eq ?ty 'f64) (yield-rewrite (f64const 0)) (return-from c0))
       (when (eq ?ty 'f32) (yield-rewrite (f32const 0)) (return-from c0))
       (when (eq ?ty 'f16) (yield-rewrite (f16const 0)) (return-from c0))
       (when-let* ((?x2 (match-ty-int ?ty)))
         (block c1
           (when (eq ?x2 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c1))
           (when-let* ((?x3 (match-fits-in-64 ?x2))) (yield-rewrite (iconst (?x3) 0))))))))
  ((rotr (?op4 0) ?x)
   :eval
   (when (member ?op4 '(f16const f32const f64const f128const))
     (let ((?ty5 (fixed-clif-type ?op4)))
       (block c3
         (when-let* ((?x6 (match-ty-vector ?ty5))) (yield-rewrite (vconst (?x6) 0)) (return-from c3))
         (when (eq ?ty5 'f128) (yield-rewrite (f128const 0)) (return-from c3))
         (when (eq ?ty5 'f64) (yield-rewrite (f64const 0)) (return-from c3))
         (when (eq ?ty5 'f32) (yield-rewrite (f32const 0)) (return-from c3))
         (when (eq ?ty5 'f16) (yield-rewrite (f16const 0)) (return-from c3))
         (when-let* ((?x7 (match-ty-int ?ty5)))
           (block c4
             (when (eq ?x7 'i128) (yield-rewrite (uextend i128 (iconst i64 0))) (return-from c4))
             (when-let* ((?x8 (match-fits-in-64 ?x7))) (yield-rewrite (iconst (?x8) 0)))))))))

  ;; ISLE: (rule (simplify (sshr ty (iconst_s ty -1) x)) (subsume (iconst_s ty -1)))
  ((sshr (iconst (?ty) (?imm0)) ?x)
   :eval
   (when (eql (i64-sextend-imm64 ?ty ?imm0) -1)
     (block c0
       (when-let* ((?x1 (match-ty-vec128 ?ty)))
         (when-let* ((?x2 (match-ty-int (lane-type ?x1))))
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x2)))
                  (?c_reextended (i64-sextend-u64 ?x2 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x1) (iconst (?x2) (?v3))))))))
         (return-from c0))
       (when (eq ?ty 'i128)
         (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax 'i64)))
                (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (sextend i128 (iconst i64 (?v4)))))))
         (return-from c0))
       (when-let* ((?x5 (match-ty-int ?ty))
                   (?x6 (match-fits-in-64 ?x5)))
         (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x6)))
                (?c_reextended (i64-sextend-u64 ?x6 ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v7 (imm64 ?c_masked))) (yield-rewrite (iconst (?x6) (?v7))))))))))

  ;; ISLE: (rule (simplify (rotl ty (iconst_s ty -1) x)) (subsume (iconst_s ty -1)))
  ((rotl (iconst (?ty) (?imm0)) ?x)
   :eval
   (when (eql (i64-sextend-imm64 ?ty ?imm0) -1)
     (block c0
       (when-let* ((?x1 (match-ty-vec128 ?ty)))
         (when-let* ((?x2 (match-ty-int (lane-type ?x1))))
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x2)))
                  (?c_reextended (i64-sextend-u64 ?x2 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x1) (iconst (?x2) (?v3))))))))
         (return-from c0))
       (when (eq ?ty 'i128)
         (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax 'i64)))
                (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (sextend i128 (iconst i64 (?v4)))))))
         (return-from c0))
       (when-let* ((?x5 (match-ty-int ?ty))
                   (?x6 (match-fits-in-64 ?x5)))
         (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x6)))
                (?c_reextended (i64-sextend-u64 ?x6 ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v7 (imm64 ?c_masked))) (yield-rewrite (iconst (?x6) (?v7))))))))))

  ;; ISLE: (rule (simplify (rotr ty (iconst_s ty -1) x)) (subsume (iconst_s ty -1)))
  ((rotr (iconst (?ty) (?imm0)) ?x)
   :eval
   (when (eql (i64-sextend-imm64 ?ty ?imm0) -1)
     (block c0
       (when-let* ((?x1 (match-ty-vec128 ?ty)))
         (when-let* ((?x2 (match-ty-int (lane-type ?x1))))
           (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x2)))
                  (?c_reextended (i64-sextend-u64 ?x2 ?c_masked)))
             (when (i64-eq -1 ?c_reextended)
               (let ((?v3 (imm64 ?c_masked))) (yield-rewrite (splat (?x1) (iconst (?x2) (?v3))))))))
         (return-from c0))
       (when (eq ?ty 'i128)
         (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax 'i64)))
                (?c_reextended (i64-sextend-u64 'i64 ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v4 (imm64 ?c_masked))) (yield-rewrite (sextend i128 (iconst i64 (?v4)))))))
         (return-from c0))
       (when-let* ((?x5 (match-ty-int ?ty))
                   (?x6 (match-fits-in-64 ?x5)))
         (let* ((?c_masked (u64-and (i64-cast-unsigned -1) (ty-umax ?x6)))
                (?c_reextended (i64-sextend-u64 ?x6 ?c_masked)))
           (when (i64-eq -1 ?c_reextended)
             (let ((?v7 (imm64 ?c_masked))) (yield-rewrite (iconst (?x6) (?v7))))))))))

  ;; ISLE: (rule (simplify (ishl ty x (band _ k (iconst_u _ mask)))) (if-let mask (ty_shift_mask ty)) (ishl
  ;; ISLE:     ty x k))
  ((ishl ?x (band ?k (iconst ?t0 (?mask))))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (eql (ty-shift-mask ?ty1) ?mask) (yield-rewrite (ishl ?x ?k)))))

  ;; ISLE: (rule (simplify (ushr ty x (band _ k (iconst_u _ mask)))) (if-let mask (ty_shift_mask ty)) (ushr
  ;; ISLE:     ty x k))
  ((ushr ?x (band ?k (iconst ?t0 (?mask))))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (eql (ty-shift-mask ?ty1) ?mask) (yield-rewrite (ushr ?x ?k)))))

  ;; ISLE: (rule (simplify (sshr ty x (band _ k (iconst_u _ mask)))) (if-let mask (ty_shift_mask ty)) (sshr
  ;; ISLE:     ty x k))
  ((sshr ?x (band ?k (iconst ?t0 (?mask))))
   :eval
   (when-let* ((?ty1 (clif-type ?x)))
     (when (eql (ty-shift-mask ?ty1) ?mask) (yield-rewrite (sshr ?x ?k)))))

  ;; ISLE: (rule (simplify (ishl (fits_in_64 ty) (select ty x (iconst ty y) (iconst ty z)) (iconst ty p)))
  ;; ISLE:     (select ty x (iconst ty (imm64_shl ty y p)) (iconst ty (imm64_shl ty z p))))
  ((ishl (select ?x (iconst (?ty) (?y)) (iconst (?ty0) (?z))) (iconst (?ty1) (?p)))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?ty1 ?ty))
     (when-let* ((?x2 (match-fits-in-64 ?ty)))
       (when (eql ?x2 ?ty)
         (let* ((?v3 (imm64-shl ?ty ?y ?p))
                (?v4 (imm64-shl ?ty ?z ?p)))
           (yield-rewrite (select ?x (iconst (?ty) (?v3)) (iconst (?ty) (?v4)))))))))

  ;; ISLE: (rule (simplify (bor ty (sshr ty x y) (sshr ty z y))) (sshr ty (bor ty x z) y))
  ((bor (sshr ?x ?y) (sshr ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (sshr (bor ?x ?z) ?y)))))

  ;; ISLE: (rule (simplify (bor ty (ushr ty x y) (ushr ty z y))) (ushr ty (bor ty x z) y))
  ((bor (ushr ?x ?y) (ushr ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (ushr (bor ?x ?z) ?y)))))

  ;; ISLE: (rule (simplify (band ty (sshr ty x y) (sshr ty z y))) (sshr ty (band ty x z) y))
  ((band (sshr ?x ?y) (sshr ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (sshr (band ?x ?z) ?y)))))

  ;; ISLE: (rule (simplify (band ty (ushr ty x y) (ushr ty z y))) (ushr ty (band ty x z) y))
  ((band (ushr ?x ?y) (ushr ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (ushr (band ?x ?z) ?y)))))

  ;; ISLE: (rule (simplify (band ty (sshr ty x y) (ushr ty z y))) (ushr ty (band ty x z) y))
  ((band (sshr ?x ?y) (ushr ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (ushr (band ?x ?z) ?y)))))

  ;; ISLE: (rule (simplify (band ty (ushr ty x y) (sshr ty z y))) (ushr ty (band ty x z) y))
  ((band (ushr ?x ?y) (sshr ?z ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (clif-type ?z)))
     (when (eql ?ty1 ?ty0) (yield-rewrite (ushr (band ?x ?z) ?y)))))

  ;; ISLE: (rule (simplify (band ty (ishl ty (band ty x (iconst_u ty y)) z) (iconst_u ty y))) (if-let true
  ;; ISLE:     (u64_eq (u64_and y (u64_wrapping_add y 1)) 0)) (band ty (ishl ty x z) (iconst_u ty y)))
  ((band (ishl (band ?x (iconst (?ty) (?y))) ?z) (iconst (?ty0) (?y1)))
   :eval
   (when (and (eql ?ty0 ?ty) (eql ?y1 ?y) (u64-eq (u64-and ?y (u64-wrapping-add ?y 1)) 0))
     (block c0
       (when-let* ((?x2 (match-ty-vec128 ?ty)))
         (when-let* ((?x3 (match-ty-int (lane-type ?x2))))
           (when (u64-lt-eq ?y (ty-umax ?x3))
             (let ((?v4 (imm64 ?y)))
               (yield-rewrite (band (ishl ?x ?z) (splat (?x2) (iconst (?x3) (?v4))))))))
         (return-from c0))
       (when (eq ?ty 'i128)
         (when (u64-lt-eq ?y (ty-umax 'i64))
           (let ((?v5 (imm64 ?y)))
             (yield-rewrite (band (ishl ?x ?z) (uextend i128 (iconst i64 (?v5)))))))
         (return-from c0))
       (when-let* ((?x6 (match-ty-int ?ty))
                   (?x7 (match-fits-in-64 ?x6)))
         (when (u64-lt-eq ?y (ty-umax ?x7))
           (let ((?v8 (imm64 ?y))) (yield-rewrite (band (ishl ?x ?z) (iconst (?x7) (?v8)))))))))))


;;;; Translated from Cranelift's cranelift/codegen/src/opts/skeleton.isle.

(defrw* skeleton
  ;; ISLE: (rule (simplify_skeleton (trapz (iconst_u _ (u64_when_non_zero)) _)) (remove_inst))
  ((trapz (iconst ?t0 (?k1)) ?_3)
   :eval
   (when-let* ((?x2 (match-u64-matches-non-zero ?k1))) (yield-rewrite remove_inst)))

  ;; ISLE: (rule (simplify_skeleton (trapnz (iconst_u _ 0) _)) (remove_inst))
  ((trapnz (iconst ?t0 0) ?_1)
   remove_inst)

  ;; ISLE: (rule (simplify_skeleton (uadd_overflow_trap (iconst_u ty a) (iconst_u ty b) _)) (if-let c
  ;; ISLE:     (checked_add_with_type ty a b)) (iconst_u ty c))
  ((uadd_overflow_trap (iconst (?ty) (?a)) (iconst (?ty0) (?b)) ?_1)
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?r2 (checked-add-with-type ?ty ?a ?b)))
       (block c0
         (when-let* ((?x3 (match-ty-vec128 ?ty)))
           (when-let* ((?x4 (match-ty-int (lane-type ?x3))))
             (when (u64-lt-eq ?r2 (ty-umax ?x4))
               (let ((?v5 (imm64 ?r2))) (yield-rewrite (splat (?x3) (iconst (?x4) (?v5)))))))
           (return-from c0))
         (when (eq ?ty 'i128)
           (when (u64-lt-eq ?r2 (ty-umax 'i64))
             (let ((?v6 (imm64 ?r2))) (yield-rewrite (uextend i128 (iconst i64 (?v6))))))
           (return-from c0))
         (when-let* ((?x7 (match-ty-int ?ty))
                     (?x8 (match-fits-in-64 ?x7)))
           (when (u64-lt-eq ?r2 (ty-umax ?x8))
             (let ((?v9 (imm64 ?r2))) (yield-rewrite (iconst (?x8) (?v9))))))))))

  ;; ISLE: (rule (simplify_skeleton (uadd_overflow_trap a @ (uextend ty _) b @ (uextend ty _) _)) (iadd ty
  ;; ISLE:     a b))
  ((uadd_overflow_trap (uextend ?ty ?_0) (uextend ?ty ?_2) ?_3)
   (iadd (uextend ?ty ?_0) (uextend ?ty ?_2)))

  ;; ISLE: (rule (simplify_skeleton (brif (iconst_u _ (u64_when_non_zero)) then_dest _)) (jump then_dest))
  ((brif (iconst ?t0 (?k1)) ?then_dest ?_3)
   :eval
   (when-let* ((?x2 (match-u64-matches-non-zero ?k1))) (yield-rewrite (jump ?then_dest))))

  ;; ISLE: (rule (simplify_skeleton (brif (iconst_u _ 0) _ else_dest)) (jump else_dest))
  ((brif (iconst ?t0 0) ?_1 ?else_dest)
   (jump ?else_dest))

  ;; ISLE: (rule (simplify_skeleton (brif condition consequent alternative)) (if-let trap_code
  ;; ISLE:     (just_trap_block (block_call_block consequent))) (replace_with_two (trapnz condition
  ;; ISLE:     trap_code) (jump alternative)))
  ;; Written by hand: the control-flow facts are in the term (see Control flow).
  ((brif ?condition (trap-block ?bc ?code) ?alternative)
   (replace_with_two (trapnz ?condition ?code) (jump ?alternative)))

  ;; ISLE: (rule (simplify_skeleton (brif condition consequent alternative)) (if-let trap_code
  ;; ISLE:     (just_trap_block (block_call_block alternative))) (replace_with_two (trapz condition
  ;; ISLE:     trap_code) (jump consequent)))
  ;; Written by hand: the control-flow facts are in the term (see Control flow).
  ((brif ?condition ?consequent (trap-block ?bc ?code))
   (replace_with_two (trapz ?condition ?code) (jump ?consequent)))

  ;; ISLE: (rule (simplify_skeleton (br_table (iconst_u _ idx) jt)) (if-let dest (resolve_jump_table_entry
  ;; ISLE:     jt idx)) (jump dest))
  ;; Written by hand: the control-flow facts are in the term (see Control flow).
  ((br_table (iconst ?t0 (?idx)) (jump-table ?default (seq ?entry ?rest)))
   :eval
   (if (zerop ?idx)
       (yield-rewrite (jump ?entry))
       (let ((?next (1- ?idx)))
         (yield-rewrite (br_table (iconst ?t0 (?next)) (jump-table ?default ?rest))))))
  ((br_table (iconst ?t0 ?idx) (jump-table ?default end))
   (jump ?default))

  ;; ISLE: (rule (simplify_skeleton (brif c _ _)) (if-let x (truthy c)) (replace_branch_cond x))
  ((brif (sextend ?t2 ?x) ?_0 ?_1)
   (brif ?x ?_0 ?_1))
  ((brif (uextend ?t3 ?x) ?_0 ?_1)
   (brif ?x ?_0 ?_1))
  ((brif (bmask ?t4 ?x) ?_0 ?_1)
   (brif ?x ?_0 ?_1))
  ((brif (ineg ?x) ?_0 ?_1)
   (brif ?x ?_0 ?_1))
  ((brif (bswap ?x) ?_0 ?_1)
   (brif ?x ?_0 ?_1))
  ((brif (bitrev ?x) ?_0 ?_1)
   (brif ?x ?_0 ?_1))
  ((brif (popcnt ?x) ?_0 ?_1)
   (brif ?x ?_0 ?_1))
  ((brif (rotl ?x ?_5) ?_0 ?_1)
   (brif ?x ?_0 ?_1))
  ((brif (rotr ?x ?_6) ?_0 ?_1)
   (brif ?x ?_0 ?_1))
  ((brif (select ?x (iconst ?t7 (?k8)) (?op11 ?t10 0)) ?_0 ?_1)
   :eval
   (when-let* ((?x9 (match-u64-matches-non-zero ?k8)))
     (when (member ?op11 '(iconst vconst)) (yield-rewrite (brif ?x ?_0 ?_1)))))
  ((brif (select ?x (iconst ?t7 (?k8)) (?op12 0)) ?_0 ?_1)
   :eval
   (when-let* ((?x9 (match-u64-matches-non-zero ?k8)))
     (when (member ?op12 '(f16const f32const f64const f128const)) (yield-rewrite (brif ?x ?_0 ?_1)))))
  ((brif (icmp ne ?x (?op15 ?t14 0)) ?_0 ?_1)
   (brif ?x ?_0 ?_1)
   :guard (member ?op15 '(iconst vconst)))
  ((brif (icmp ne ?x (?op16 0)) ?_0 ?_1)
   (brif ?x ?_0 ?_1)
   :guard (member ?op16 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify_skeleton (trapz c _)) (if-let x (truthy c)) (replace_branch_cond x))
  ((trapz (sextend ?t1 ?x) ?_0)
   (trapz ?x ?_0))
  ((trapz (uextend ?t2 ?x) ?_0)
   (trapz ?x ?_0))
  ((trapz (bmask ?t3 ?x) ?_0)
   (trapz ?x ?_0))
  ((trapz (ineg ?x) ?_0)
   (trapz ?x ?_0))
  ((trapz (bswap ?x) ?_0)
   (trapz ?x ?_0))
  ((trapz (bitrev ?x) ?_0)
   (trapz ?x ?_0))
  ((trapz (popcnt ?x) ?_0)
   (trapz ?x ?_0))
  ((trapz (rotl ?x ?_4) ?_0)
   (trapz ?x ?_0))
  ((trapz (rotr ?x ?_5) ?_0)
   (trapz ?x ?_0))
  ((trapz (select ?x (iconst ?t6 (?k7)) (?op10 ?t9 0)) ?_0)
   :eval
   (when-let* ((?x8 (match-u64-matches-non-zero ?k7)))
     (when (member ?op10 '(iconst vconst)) (yield-rewrite (trapz ?x ?_0)))))
  ((trapz (select ?x (iconst ?t6 (?k7)) (?op11 0)) ?_0)
   :eval
   (when-let* ((?x8 (match-u64-matches-non-zero ?k7)))
     (when (member ?op11 '(f16const f32const f64const f128const)) (yield-rewrite (trapz ?x ?_0)))))
  ((trapz (icmp ne ?x (?op14 ?t13 0)) ?_0)
   (trapz ?x ?_0)
   :guard (member ?op14 '(iconst vconst)))
  ((trapz (icmp ne ?x (?op15 0)) ?_0)
   (trapz ?x ?_0)
   :guard (member ?op15 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify_skeleton (trapnz c _)) (if-let x (truthy c)) (replace_branch_cond x))
  ((trapnz (sextend ?t1 ?x) ?_0)
   (trapnz ?x ?_0))
  ((trapnz (uextend ?t2 ?x) ?_0)
   (trapnz ?x ?_0))
  ((trapnz (bmask ?t3 ?x) ?_0)
   (trapnz ?x ?_0))
  ((trapnz (ineg ?x) ?_0)
   (trapnz ?x ?_0))
  ((trapnz (bswap ?x) ?_0)
   (trapnz ?x ?_0))
  ((trapnz (bitrev ?x) ?_0)
   (trapnz ?x ?_0))
  ((trapnz (popcnt ?x) ?_0)
   (trapnz ?x ?_0))
  ((trapnz (rotl ?x ?_4) ?_0)
   (trapnz ?x ?_0))
  ((trapnz (rotr ?x ?_5) ?_0)
   (trapnz ?x ?_0))
  ((trapnz (select ?x (iconst ?t6 (?k7)) (?op10 ?t9 0)) ?_0)
   :eval
   (when-let* ((?x8 (match-u64-matches-non-zero ?k7)))
     (when (member ?op10 '(iconst vconst)) (yield-rewrite (trapnz ?x ?_0)))))
  ((trapnz (select ?x (iconst ?t6 (?k7)) (?op11 0)) ?_0)
   :eval
   (when-let* ((?x8 (match-u64-matches-non-zero ?k7)))
     (when (member ?op11 '(f16const f32const f64const f128const)) (yield-rewrite (trapnz ?x ?_0)))))
  ((trapnz (icmp ne ?x (?op14 ?t13 0)) ?_0)
   (trapnz ?x ?_0)
   :guard (member ?op14 '(iconst vconst)))
  ((trapnz (icmp ne ?x (?op15 0)) ?_0)
   (trapnz ?x ?_0)
   :guard (member ?op15 '(f16const f32const f64const f128const)))

  ;; ISLE: (rule (simplify_skeleton (udiv y (select ty x (iconst ty (imm64_power_of_two n)) (iconst ty
  ;; ISLE:     (imm64_power_of_two m))))) (ushr ty y (select ty x (iconst ty (imm64 n)) (iconst ty (imm64
  ;; ISLE:     m)))))
  ((udiv ?y (select ?x (iconst (?ty) (?k0)) (iconst (?ty2) (?k3))))
   :eval
   (when-let* ((?x1 (match-imm64-power-of-two ?k0)))
     (when (eql ?ty2 ?ty)
       (when-let* ((?x4 (match-imm64-power-of-two ?k3)))
         (let* ((?v5 (imm64 ?x1))
                (?v6 (imm64 ?x4)))
           (yield-rewrite (ushr ?y (select ?x (iconst (?ty) (?v5)) (iconst (?ty) (?v6)))))))))))


;;;; Translated from Cranelift's cranelift/codegen/src/opts/spaceship.isle.

(defrw* spaceship
  ;; ISLE: (rule (simplify (select ty (ult rty x y) (iconst_s ty -1) (uextend_maybe ty (ne rty x y))))
  ;; ISLE:     (sextend_maybe ty (spaceship_u rty x y)))
  ((select (icmp ult ?x ?y) (iconst (?ty) (?imm2)) (uextend (?ty3) (icmp ne ?x ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (and (eql (i64-sextend-imm64 ?ty ?imm2) -1) (eql ?ty3 ?ty))
       (when-let* ((?ty4 (ty-as-truthy ?ty0)))
         (when (eql ?ty4 ?ty1)
           (block c3
             (when (eql ?ty1 ?ty)
               (yield-rewrite (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp ugt ?x ?y) (icmp ult ?x ?y))))))))))
  ((select (icmp ult ?x ?y) (iconst (?ty) (?imm2)) (icmp ne ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) -1)
       (when-let* ((?ty5 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty5 ?ty1) (eql ?ty5 ?ty))
           (block c7
             (when (eql ?ty1 ?ty)
               (yield-rewrite (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)))
               (return-from c7))
             (yield-rewrite (sextend (?ty) (isub (icmp ugt ?x ?y) (icmp ult ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (ult rty x y) (iconst_s ty -1) (uextend_maybe ty (ugt rty x y))))
  ;; ISLE:     (sextend_maybe ty (spaceship_u rty x y)))
  ((select (icmp ult ?x ?y) (iconst (?ty) (?imm2)) (uextend (?ty3) (icmp ugt ?x ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (and (eql (i64-sextend-imm64 ?ty ?imm2) -1) (eql ?ty3 ?ty))
       (when-let* ((?ty4 (ty-as-truthy ?ty0)))
         (when (eql ?ty4 ?ty1)
           (block c3
             (when (eql ?ty4 ?ty)
               (yield-rewrite (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp ugt ?x ?y) (icmp ult ?x ?y))))))))))
  ((select (icmp ult ?x ?y) (iconst (?ty) (?imm2)) (icmp ugt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) -1)
       (when-let* ((?ty5 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty5 ?ty1) (eql ?ty5 ?ty))
           (block c7
             (when (eql ?ty5 ?ty)
               (yield-rewrite (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)))
               (return-from c7))
             (yield-rewrite (sextend (?ty) (isub (icmp ugt ?x ?y) (icmp ult ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (eq rty x y) (iconst_s ty 0) (select ty (ult rty x y) (iconst_s ty
  ;; ISLE:     -1) (iconst_s ty 1)))) (sextend_maybe ty (spaceship_u rty x y)))
  ((select (icmp eq ?x ?y) (iconst (?ty) (?imm2)) (select (icmp ult ?x ?y) (iconst (?ty4) (?imm5)) (iconst (?ty6) (?imm7))))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) 0)
       (when-let* ((?ty3 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty3 ?ty1) (eql ?ty4 ?ty) (eql (i64-sextend-imm64 ?ty4 ?imm5) -1) (eql ?ty6 ?ty) (eql (i64-sextend-imm64 ?ty6 ?imm7) 1) (eql ?ty4 ?ty))
           (block c3
             (when (eql ?ty3 ?ty)
               (yield-rewrite (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp ugt ?x ?y) (icmp ult ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (eq rty x y) (iconst_s ty 0) (select ty (ule rty x y) (iconst_s ty
  ;; ISLE:     -1) (iconst_s ty 1)))) (sextend_maybe ty (spaceship_u rty x y)))
  ((select (icmp eq ?x ?y) (iconst (?ty) (?imm2)) (select (icmp ule ?x ?y) (iconst (?ty4) (?imm5)) (iconst (?ty6) (?imm7))))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) 0)
       (when-let* ((?ty3 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty3 ?ty1) (eql ?ty4 ?ty) (eql (i64-sextend-imm64 ?ty4 ?imm5) -1) (eql ?ty6 ?ty) (eql (i64-sextend-imm64 ?ty6 ?imm7) 1) (eql ?ty4 ?ty))
           (block c3
             (when-let* ((?ty8 (ty-as-truthy ?ty0)))
               (when (eql ?ty8 ?ty)
                 (yield-rewrite (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)))
                 (return-from c3)))
             (yield-rewrite (sextend (?ty) (isub (icmp ugt ?x ?y) (icmp ult ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (eq rty x y) (iconst_s ty 0) (select ty (ugt rty x y) (iconst_s ty 1)
  ;; ISLE:     (iconst_s ty -1)))) (sextend_maybe ty (spaceship_u rty x y)))
  ((select (icmp eq ?x ?y) (iconst (?ty) (?imm2)) (select (icmp ugt ?x ?y) (iconst (?ty4) (?imm5)) (iconst (?ty6) (?imm7))))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) 0)
       (when-let* ((?ty3 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty3 ?ty1) (eql ?ty4 ?ty) (eql (i64-sextend-imm64 ?ty4 ?imm5) 1) (eql ?ty6 ?ty) (eql (i64-sextend-imm64 ?ty6 ?imm7) -1) (eql ?ty4 ?ty))
           (block c3
             (when (eql ?ty3 ?ty)
               (yield-rewrite (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp ugt ?x ?y) (icmp ult ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (eq rty x y) (iconst_s ty 0) (select ty (uge rty x y) (iconst_s ty 1)
  ;; ISLE:     (iconst_s ty -1)))) (sextend_maybe ty (spaceship_u rty x y)))
  ((select (icmp eq ?x ?y) (iconst (?ty) (?imm2)) (select (icmp uge ?x ?y) (iconst (?ty4) (?imm5)) (iconst (?ty6) (?imm7))))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) 0)
       (when-let* ((?ty3 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty3 ?ty1) (eql ?ty4 ?ty) (eql (i64-sextend-imm64 ?ty4 ?imm5) 1) (eql ?ty6 ?ty) (eql (i64-sextend-imm64 ?ty6 ?imm7) -1) (eql ?ty4 ?ty))
           (block c3
             (when-let* ((?ty8 (ty-as-truthy ?ty0)))
               (when (eql ?ty8 ?ty)
                 (yield-rewrite (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)))
                 (return-from c3)))
             (yield-rewrite (sextend (?ty) (isub (icmp ugt ?x ?y) (icmp ult ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (ugt rty x y) (iconst_s ty 1) (ineg rty (ult rty x y))))
  ;; ISLE:     (sextend_maybe ty (spaceship_u rty x y)))
  ((select (icmp ugt ?x ?y) (iconst (?ty) (?imm2)) (ineg (icmp ult ?x ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) 1)
       (when-let* ((?ty3 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty3 ?ty1) (eql ?ty3 ?ty1))
           (block c3
             (when (eql ?ty1 ?ty)
               (yield-rewrite (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp ugt ?x ?y) (icmp ult ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (ugt rty x y) (iconst_s ty 1) (bmask ty (ult rty x y))))
  ;; ISLE:     (sextend_maybe ty (spaceship_u rty x y)))
  ((select (icmp ugt ?x ?y) (iconst (?ty) (?imm2)) (bmask (?ty3) (icmp ult ?x ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (and (eql (i64-sextend-imm64 ?ty ?imm2) 1) (eql ?ty3 ?ty))
       (when-let* ((?ty4 (ty-as-truthy ?ty0)))
         (when (eql ?ty4 ?ty1)
           (block c3
             (when (eql ?ty1 ?ty)
               (yield-rewrite (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp ugt ?x ?y) (icmp ult ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (ugt rty x y) (iconst_s ty 1) (ineg rty (ne rty x y))))
  ;; ISLE:     (sextend_maybe ty (spaceship_u rty x y)))
  ((select (icmp ugt ?x ?y) (iconst (?ty) (?imm2)) (ineg (icmp ne ?x ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) 1)
       (when-let* ((?ty3 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty3 ?ty1) (eql ?ty3 ?ty1))
           (block c3
             (when (eql ?ty1 ?ty)
               (yield-rewrite (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp ugt ?x ?y) (icmp ult ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (ugt rty x y) (iconst_s ty 1) (bmask ty (ne rty x y))))
  ;; ISLE:     (sextend_maybe ty (spaceship_u rty x y)))
  ((select (icmp ugt ?x ?y) (iconst (?ty) (?imm2)) (bmask (?ty3) (icmp ne ?x ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (and (eql (i64-sextend-imm64 ?ty ?imm2) 1) (eql ?ty3 ?ty))
       (when-let* ((?ty4 (ty-as-truthy ?ty0)))
         (when (eql ?ty4 ?ty1)
           (block c3
             (when (eql ?ty1 ?ty)
               (yield-rewrite (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp ugt ?x ?y) (icmp ult ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (slt rty x y) (iconst_s ty -1) (uextend_maybe ty (ne rty x y))))
  ;; ISLE:     (sextend_maybe ty (spaceship_s rty x y)))
  ((select (icmp slt ?x ?y) (iconst (?ty) (?imm2)) (uextend (?ty3) (icmp ne ?x ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (and (eql (i64-sextend-imm64 ?ty ?imm2) -1) (eql ?ty3 ?ty))
       (when-let* ((?ty4 (ty-as-truthy ?ty0)))
         (when (eql ?ty4 ?ty1)
           (block c3
             (when (eql ?ty1 ?ty)
               (yield-rewrite (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp sgt ?x ?y) (icmp slt ?x ?y))))))))))
  ((select (icmp slt ?x ?y) (iconst (?ty) (?imm2)) (icmp ne ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) -1)
       (when-let* ((?ty5 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty5 ?ty1) (eql ?ty5 ?ty))
           (block c7
             (when (eql ?ty1 ?ty)
               (yield-rewrite (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)))
               (return-from c7))
             (yield-rewrite (sextend (?ty) (isub (icmp sgt ?x ?y) (icmp slt ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (slt rty x y) (iconst_s ty -1) (uextend_maybe ty (sgt rty x y))))
  ;; ISLE:     (sextend_maybe ty (spaceship_s rty x y)))
  ((select (icmp slt ?x ?y) (iconst (?ty) (?imm2)) (uextend (?ty3) (icmp sgt ?x ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (and (eql (i64-sextend-imm64 ?ty ?imm2) -1) (eql ?ty3 ?ty))
       (when-let* ((?ty4 (ty-as-truthy ?ty0)))
         (when (eql ?ty4 ?ty1)
           (block c3
             (when (eql ?ty4 ?ty)
               (yield-rewrite (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp sgt ?x ?y) (icmp slt ?x ?y))))))))))
  ((select (icmp slt ?x ?y) (iconst (?ty) (?imm2)) (icmp sgt ?x ?y))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) -1)
       (when-let* ((?ty5 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty5 ?ty1) (eql ?ty5 ?ty))
           (block c7
             (when (eql ?ty5 ?ty)
               (yield-rewrite (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)))
               (return-from c7))
             (yield-rewrite (sextend (?ty) (isub (icmp sgt ?x ?y) (icmp slt ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (eq rty x y) (iconst_s ty 0) (select ty (slt rty x y) (iconst_s ty
  ;; ISLE:     -1) (iconst_s ty 1)))) (sextend_maybe ty (spaceship_s rty x y)))
  ((select (icmp eq ?x ?y) (iconst (?ty) (?imm2)) (select (icmp slt ?x ?y) (iconst (?ty4) (?imm5)) (iconst (?ty6) (?imm7))))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) 0)
       (when-let* ((?ty3 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty3 ?ty1) (eql ?ty4 ?ty) (eql (i64-sextend-imm64 ?ty4 ?imm5) -1) (eql ?ty6 ?ty) (eql (i64-sextend-imm64 ?ty6 ?imm7) 1) (eql ?ty4 ?ty))
           (block c3
             (when (eql ?ty3 ?ty)
               (yield-rewrite (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp sgt ?x ?y) (icmp slt ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (eq rty x y) (iconst_s ty 0) (select ty (sle rty x y) (iconst_s ty
  ;; ISLE:     -1) (iconst_s ty 1)))) (sextend_maybe ty (spaceship_s rty x y)))
  ((select (icmp eq ?x ?y) (iconst (?ty) (?imm2)) (select (icmp sle ?x ?y) (iconst (?ty4) (?imm5)) (iconst (?ty6) (?imm7))))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) 0)
       (when-let* ((?ty3 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty3 ?ty1) (eql ?ty4 ?ty) (eql (i64-sextend-imm64 ?ty4 ?imm5) -1) (eql ?ty6 ?ty) (eql (i64-sextend-imm64 ?ty6 ?imm7) 1) (eql ?ty4 ?ty))
           (block c3
             (when-let* ((?ty8 (ty-as-truthy ?ty0)))
               (when (eql ?ty8 ?ty)
                 (yield-rewrite (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)))
                 (return-from c3)))
             (yield-rewrite (sextend (?ty) (isub (icmp sgt ?x ?y) (icmp slt ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (eq rty x y) (iconst_s ty 0) (select ty (sgt rty x y) (iconst_s ty 1)
  ;; ISLE:     (iconst_s ty -1)))) (sextend_maybe ty (spaceship_s rty x y)))
  ((select (icmp eq ?x ?y) (iconst (?ty) (?imm2)) (select (icmp sgt ?x ?y) (iconst (?ty4) (?imm5)) (iconst (?ty6) (?imm7))))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) 0)
       (when-let* ((?ty3 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty3 ?ty1) (eql ?ty4 ?ty) (eql (i64-sextend-imm64 ?ty4 ?imm5) 1) (eql ?ty6 ?ty) (eql (i64-sextend-imm64 ?ty6 ?imm7) -1) (eql ?ty4 ?ty))
           (block c3
             (when (eql ?ty3 ?ty)
               (yield-rewrite (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp sgt ?x ?y) (icmp slt ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (eq rty x y) (iconst_s ty 0) (select ty (sge rty x y) (iconst_s ty 1)
  ;; ISLE:     (iconst_s ty -1)))) (sextend_maybe ty (spaceship_s rty x y)))
  ((select (icmp eq ?x ?y) (iconst (?ty) (?imm2)) (select (icmp sge ?x ?y) (iconst (?ty4) (?imm5)) (iconst (?ty6) (?imm7))))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) 0)
       (when-let* ((?ty3 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty3 ?ty1) (eql ?ty4 ?ty) (eql (i64-sextend-imm64 ?ty4 ?imm5) 1) (eql ?ty6 ?ty) (eql (i64-sextend-imm64 ?ty6 ?imm7) -1) (eql ?ty4 ?ty))
           (block c3
             (when-let* ((?ty8 (ty-as-truthy ?ty0)))
               (when (eql ?ty8 ?ty)
                 (yield-rewrite (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)))
                 (return-from c3)))
             (yield-rewrite (sextend (?ty) (isub (icmp sgt ?x ?y) (icmp slt ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (sgt rty x y) (iconst_s ty 1) (ineg rty (slt rty x y))))
  ;; ISLE:     (sextend_maybe ty (spaceship_s rty x y)))
  ((select (icmp sgt ?x ?y) (iconst (?ty) (?imm2)) (ineg (icmp slt ?x ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) 1)
       (when-let* ((?ty3 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty3 ?ty1) (eql ?ty3 ?ty1))
           (block c3
             (when (eql ?ty1 ?ty)
               (yield-rewrite (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp sgt ?x ?y) (icmp slt ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (sgt rty x y) (iconst_s ty 1) (bmask ty (slt rty x y))))
  ;; ISLE:     (sextend_maybe ty (spaceship_s rty x y)))
  ((select (icmp sgt ?x ?y) (iconst (?ty) (?imm2)) (bmask (?ty3) (icmp slt ?x ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (and (eql (i64-sextend-imm64 ?ty ?imm2) 1) (eql ?ty3 ?ty))
       (when-let* ((?ty4 (ty-as-truthy ?ty0)))
         (when (eql ?ty4 ?ty1)
           (block c3
             (when (eql ?ty1 ?ty)
               (yield-rewrite (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp sgt ?x ?y) (icmp slt ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (sgt rty x y) (iconst_s ty 1) (ineg rty (ne rty x y))))
  ;; ISLE:     (sextend_maybe ty (spaceship_s rty x y)))
  ((select (icmp sgt ?x ?y) (iconst (?ty) (?imm2)) (ineg (icmp ne ?x ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (eql (i64-sextend-imm64 ?ty ?imm2) 1)
       (when-let* ((?ty3 (ty-as-truthy ?ty0)))
         (when (and (eql ?ty3 ?ty1) (eql ?ty3 ?ty1))
           (block c3
             (when (eql ?ty1 ?ty)
               (yield-rewrite (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp sgt ?x ?y) (icmp slt ?x ?y))))))))))

  ;; ISLE: (rule (simplify (select ty (sgt rty x y) (iconst_s ty 1) (bmask ty (ne rty x y))))
  ;; ISLE:     (sextend_maybe ty (spaceship_s rty x y)))
  ((select (icmp sgt ?x ?y) (iconst (?ty) (?imm2)) (bmask (?ty3) (icmp ne ?x ?y)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0)))
     (when (and (eql (i64-sextend-imm64 ?ty ?imm2) 1) (eql ?ty3 ?ty))
       (when-let* ((?ty4 (ty-as-truthy ?ty0)))
         (when (eql ?ty4 ?ty1)
           (block c3
             (when (eql ?ty1 ?ty)
               (yield-rewrite (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)))
               (return-from c3))
             (yield-rewrite (sextend (?ty) (isub (icmp sgt ?x ?y) (icmp slt ?x ?y))))))))))

  ;; ISLE: (rule (simplify (eq _ (spaceship_s ty x y) (iconst_s _ 0))) (eq ty x y))
  ((icmp eq (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 0))
       (yield-rewrite (icmp eq ?x ?y)))))

  ;; ISLE: (rule (simplify (eq _ (spaceship_u ty x y) (iconst_s _ 0))) (eq ty x y))
  ((icmp eq (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 0))
       (yield-rewrite (icmp eq ?x ?y)))))

  ;; ISLE: (rule (simplify (ne _ (spaceship_s ty x y) (iconst_s _ 0))) (ne ty x y))
  ((icmp ne (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 0))
       (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (ne _ (spaceship_u ty x y) (iconst_s _ 0))) (ne ty x y))
  ((icmp ne (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 0))
       (yield-rewrite (icmp ne ?x ?y)))))

  ;; ISLE: (rule (simplify (slt _ (spaceship_s ty x y) (iconst_s _ 0))) (slt ty x y))
  ((icmp slt (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 0))
       (yield-rewrite (icmp slt ?x ?y)))))

  ;; ISLE: (rule (simplify (slt _ (spaceship_u ty x y) (iconst_s _ 0))) (ult ty x y))
  ((icmp slt (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 0))
       (yield-rewrite (icmp ult ?x ?y)))))

  ;; ISLE: (rule (simplify (sle _ (spaceship_s ty x y) (iconst_s _ 0))) (sle ty x y))
  ((icmp sle (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 0))
       (yield-rewrite (icmp sle ?x ?y)))))

  ;; ISLE: (rule (simplify (sle _ (spaceship_u ty x y) (iconst_s _ 0))) (ule ty x y))
  ((icmp sle (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 0))
       (yield-rewrite (icmp ule ?x ?y)))))

  ;; ISLE: (rule (simplify (sgt _ (spaceship_s ty x y) (iconst_s _ 0))) (sgt ty x y))
  ((icmp sgt (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 0))
       (yield-rewrite (icmp sgt ?x ?y)))))

  ;; ISLE: (rule (simplify (sgt _ (spaceship_u ty x y) (iconst_s _ 0))) (ugt ty x y))
  ((icmp sgt (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 0))
       (yield-rewrite (icmp ugt ?x ?y)))))

  ;; ISLE: (rule (simplify (sge _ (spaceship_s ty x y) (iconst_s _ 0))) (sge ty x y))
  ((icmp sge (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 0))
       (yield-rewrite (icmp sge ?x ?y)))))

  ;; ISLE: (rule (simplify (sge _ (spaceship_u ty x y) (iconst_s _ 0))) (uge ty x y))
  ((icmp sge (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 0))
       (yield-rewrite (icmp uge ?x ?y)))))

  ;; ISLE: (rule (simplify (eq _ (spaceship_s ty x y) (iconst_s _ -1))) (slt ty x y))
  ((icmp eq (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) -1))
       (yield-rewrite (icmp slt ?x ?y)))))

  ;; ISLE: (rule (simplify (eq _ (spaceship_u ty x y) (iconst_s _ -1))) (ult ty x y))
  ((icmp eq (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) -1))
       (yield-rewrite (icmp ult ?x ?y)))))

  ;; ISLE: (rule (simplify (ne _ (spaceship_s ty x y) (iconst_s _ -1))) (sge ty x y))
  ((icmp ne (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) -1))
       (yield-rewrite (icmp sge ?x ?y)))))

  ;; ISLE: (rule (simplify (ne _ (spaceship_u ty x y) (iconst_s _ -1))) (uge ty x y))
  ((icmp ne (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) -1))
       (yield-rewrite (icmp uge ?x ?y)))))

  ;; ISLE: (rule (simplify (eq _ (spaceship_s ty x y) (iconst_s _ 1))) (sgt ty x y))
  ((icmp eq (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 1))
       (yield-rewrite (icmp sgt ?x ?y)))))

  ;; ISLE: (rule (simplify (eq _ (spaceship_u ty x y) (iconst_s _ 1))) (ugt ty x y))
  ((icmp eq (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 1))
       (yield-rewrite (icmp ugt ?x ?y)))))

  ;; ISLE: (rule (simplify (ne _ (spaceship_s ty x y) (iconst_s _ 1))) (sle ty x y))
  ((icmp ne (isub (icmp sgt ?x ?y) (icmp slt ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 1))
       (yield-rewrite (icmp sle ?x ?y)))))

  ;; ISLE: (rule (simplify (ne _ (spaceship_u ty x y) (iconst_s _ 1))) (ule ty x y))
  ((icmp ne (isub (icmp ugt ?x ?y) (icmp ult ?x ?y)) (iconst (?t3) (?imm4)))
   :eval
   (when-let* ((?ty0 (clif-type ?x))
               (?ty1 (ty-as-truthy ?ty0))
               (?ty2 (ty-as-truthy ?ty0)))
     (when (and (eql ?ty2 ?ty1) (eq ?ty1 'i8) (eql (i64-sextend-imm64 ?t3 ?imm4) 1))
       (yield-rewrite (icmp ule ?x ?y))))))


;;;; Translated from Cranelift's cranelift/codegen/src/opts/spectre.isle.

(defrw* spectre
  ;; ISLE: (rule (simplify (select_spectre_guard _ _ x x)) (subsume x))
  ((select_spectre_guard ?_0 ?x ?x)
   ?x)

  ;; ISLE: (rule (simplify (select_spectre_guard _ (iconst_u _ (u64_when_non_zero)) x _)) (subsume x))
  ((select_spectre_guard (iconst ?t0 (?k1)) ?x ?_3)
   :eval
   (when-let* ((?x2 (match-u64-matches-non-zero ?k1))) (yield-rewrite ?x)))

  ;; ISLE: (rule (simplify (select_spectre_guard _ (iconst_u _ 0) _ y)) (subsume y))
  ((select_spectre_guard (iconst ?t0 0) ?_1 ?y)
   ?y))


;;;; Translated from Cranelift's cranelift/codegen/src/opts/vector.isle.

(defrw* vector
  ;; ISLE: (rule (simplify (fcvt_from_uint float_vector_ty (splat _ x))) (splat float_vector_ty
  ;; ISLE:     (fcvt_from_uint (lane_type float_vector_ty) x)))
  ((fcvt_from_uint (?float_vector_ty) (splat ?t0 ?x))
   :eval
   (let ((?v1 (lane-type ?float_vector_ty)))
     (yield-rewrite (splat (?float_vector_ty) (fcvt_from_uint (?v1) ?x)))))

  ;; ISLE: (rule (simplify (fcvt_from_sint float_vector_ty (splat _ x))) (splat float_vector_ty
  ;; ISLE:     (fcvt_from_sint (lane_type float_vector_ty) x)))
  ((fcvt_from_sint (?float_vector_ty) (splat ?t0 ?x))
   :eval
   (let ((?v1 (lane-type ?float_vector_ty)))
     (yield-rewrite (splat (?float_vector_ty) (fcvt_from_sint (?v1) ?x)))))

  ;; ISLE: (rule (simplify (band ty (splat ty x) (splat ty y))) (if (ty_vector_not_float ty)) (splat ty
  ;; ISLE:     (band (lane_type ty) x y)))
  ((band (splat (?ty) ?x) (splat (?ty0) ?y))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?r1 (ty-vector-not-float ?ty))) (yield-rewrite (splat (?ty) (band ?x ?y))))))

  ;; ISLE: (rule (simplify (bor ty (splat ty x) (splat ty y))) (if (ty_vector_not_float ty)) (splat ty (bor
  ;; ISLE:     (lane_type ty) x y)))
  ((bor (splat (?ty) ?x) (splat (?ty0) ?y))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?r1 (ty-vector-not-float ?ty))) (yield-rewrite (splat (?ty) (bor ?x ?y))))))

  ;; ISLE: (rule (simplify (bxor ty (splat ty x) (splat ty y))) (if (ty_vector_not_float ty)) (splat ty
  ;; ISLE:     (bxor (lane_type ty) x y)))
  ((bxor (splat (?ty) ?x) (splat (?ty0) ?y))
   :eval
   (when (eql ?ty0 ?ty)
     (when-let* ((?r1 (ty-vector-not-float ?ty))) (yield-rewrite (splat (?ty) (bxor ?x ?y))))))

  ;; ISLE: (rule (simplify (bnot ty (splat ty x))) (if (ty_vector_not_float ty)) (splat ty (bnot (lane_type
  ;; ISLE:     ty) x)))
  ((bnot (splat (?ty) ?x))
   :eval
   (when-let* ((?r0 (ty-vector-not-float ?ty))) (yield-rewrite (splat (?ty) (bnot ?x)))))

  ;; ISLE: (rule (simplify (iadd ty (splat ty x) (splat ty y))) (splat ty (iadd (lane_type ty) x y)))
  ((iadd (splat (?ty) ?x) (splat (?ty0) ?y))
   (splat (?ty) (iadd ?x ?y))
   :guard (eql ?ty0 ?ty))

  ;; ISLE: (rule (simplify (isub ty (splat ty x) (splat ty y))) (splat ty (isub (lane_type ty) x y)))
  ((isub (splat (?ty) ?x) (splat (?ty0) ?y))
   (splat (?ty) (isub ?x ?y))
   :guard (eql ?ty0 ?ty))

  ;; ISLE: (rule (simplify (imul ty (splat ty x) (splat ty y))) (splat ty (imul (lane_type ty) x y)))
  ((imul (splat (?ty) ?x) (splat (?ty0) ?y))
   (splat (?ty) (imul ?x ?y))
   :guard (eql ?ty0 ?ty))

  ;; ISLE: (rule (simplify (smulhi ty (splat ty x) (splat ty y))) (splat ty (smulhi (lane_type ty) x y)))
  ((smulhi (splat (?ty) ?x) (splat (?ty0) ?y))
   (splat (?ty) (smulhi ?x ?y))
   :guard (eql ?ty0 ?ty))

  ;; ISLE: (rule (simplify (umulhi ty (splat ty x) (splat ty y))) (splat ty (umulhi (lane_type ty) x y)))
  ((umulhi (splat (?ty) ?x) (splat (?ty0) ?y))
   (splat (?ty) (umulhi ?x ?y))
   :guard (eql ?ty0 ?ty))

  ;; ISLE: (rule (simplify (ineg ty (splat ty x))) (splat ty (ineg (lane_type ty) x)))
  ((ineg (splat (?ty) ?x))
   (splat (?ty) (ineg ?x)))

  ;; ISLE: (rule (simplify (iabs ty (splat ty x))) (splat ty (iabs (lane_type ty) x)))
  ((iabs (splat (?ty) ?x))
   (splat (?ty) (iabs ?x)))

  ;; ISLE: (rule (simplify (popcnt ty (splat ty x))) (splat ty (popcnt (lane_type ty) x)))
  ((popcnt (splat (?ty) ?x))
   (splat (?ty) (popcnt ?x)))

  ;; ISLE: (rule (simplify (smin ty (splat ty x) (splat ty y))) (splat ty (smin (lane_type ty) x y)))
  ((smin (splat (?ty) ?x) (splat (?ty0) ?y))
   (splat (?ty) (smin ?x ?y))
   :guard (eql ?ty0 ?ty))

  ;; ISLE: (rule (simplify (umin ty (splat ty x) (splat ty y))) (splat ty (umin (lane_type ty) x y)))
  ((umin (splat (?ty) ?x) (splat (?ty0) ?y))
   (splat (?ty) (umin ?x ?y))
   :guard (eql ?ty0 ?ty))

  ;; ISLE: (rule (simplify (smax ty (splat ty x) (splat ty y))) (splat ty (smax (lane_type ty) x y)))
  ((smax (splat (?ty) ?x) (splat (?ty0) ?y))
   (splat (?ty) (smax ?x ?y))
   :guard (eql ?ty0 ?ty))

  ;; ISLE: (rule (simplify (umax ty (splat ty x) (splat ty y))) (splat ty (umax (lane_type ty) x y)))
  ((umax (splat (?ty) ?x) (splat (?ty0) ?y))
   (splat (?ty) (umax ?x ?y))
   :guard (eql ?ty0 ?ty))

  ;; ISLE: (rule (simplify (rotl ty (splat ty x) y)) (splat ty (rotl (lane_type ty) x y)))
  ((rotl (splat (?ty) ?x) ?y)
   (splat (?ty) (rotl ?x ?y)))

  ;; ISLE: (rule (simplify (rotr ty (splat ty x) y)) (splat ty (rotr (lane_type ty) x y)))
  ((rotr (splat (?ty) ?x) ?y)
   (splat (?ty) (rotr ?x ?y)))

  ;; ISLE: (rule (simplify (ishl ty (splat ty x) y)) (splat ty (ishl (lane_type ty) x y)))
  ((ishl (splat (?ty) ?x) ?y)
   (splat (?ty) (ishl ?x ?y)))

  ;; ISLE: (rule (simplify (ushr ty (splat ty x) y)) (splat ty (ushr (lane_type ty) x y)))
  ((ushr (splat (?ty) ?x) ?y)
   (splat (?ty) (ushr ?x ?y)))

  ;; ISLE: (rule (simplify (sshr ty (splat ty x) y)) (splat ty (sshr (lane_type ty) x y)))
  ((sshr (splat (?ty) ?x) ?y)
   (splat (?ty) (sshr ?x ?y)))

  ;; ISLE: (rule (simplify (swiden_high wide (splat _ x))) (splat wide (sextend (lane_type wide) x)))
  ((swiden_high (splat (?t0) ?x))
   :eval
   (when-let* ((?ty1 (ty-merge-lanes ?t0)))
     (let ((?v2 (lane-type ?ty1))) (yield-rewrite (splat (?ty1) (sextend (?v2) ?x))))))

  ;; ISLE: (rule (simplify (swiden_low wide (splat _ x))) (splat wide (sextend (lane_type wide) x)))
  ((swiden_low (splat (?t0) ?x))
   :eval
   (when-let* ((?ty1 (ty-merge-lanes ?t0)))
     (let ((?v2 (lane-type ?ty1))) (yield-rewrite (splat (?ty1) (sextend (?v2) ?x))))))

  ;; ISLE: (rule (simplify (uwiden_high wide (splat _ x))) (splat wide (uextend (lane_type wide) x)))
  ((uwiden_high (splat (?t0) ?x))
   :eval
   (when-let* ((?ty1 (ty-merge-lanes ?t0)))
     (let ((?v2 (lane-type ?ty1))) (yield-rewrite (splat (?ty1) (uextend (?v2) ?x))))))

  ;; ISLE: (rule (simplify (uwiden_low wide (splat _ x))) (splat wide (uextend (lane_type wide) x)))
  ((uwiden_low (splat (?t0) ?x))
   :eval
   (when-let* ((?ty1 (ty-merge-lanes ?t0)))
     (let ((?v2 (lane-type ?ty1))) (yield-rewrite (splat (?ty1) (uextend (?v2) ?x)))))))


;;;; Aggregate rulesets.

;; Rulesets defined in rules/*.lisp, one per ISLE file.
(defparameter +opt-rulesets+
  '(arithmetic bitops cprop extends icmp remat selects shifts skeleton
    spaceship spectre vector))

;; All of Cranelift's mid-end rules.
(defrw* cranelift
  arithmetic bitops cprop extends icmp remat selects shifts skeleton
  spaceship spectre vector)

;;; The benchmark

(defbenchmark :cranelift cranelift clif-cost
  :analyses (clif-type))
