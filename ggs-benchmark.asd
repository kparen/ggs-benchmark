(asdf:defsystem #:ggs-benchmark
  :depends-on (:ggs :alexandria :float-features :cl-conspack)
  :serial t
  :components ((:file "run")
               (:module "trig"
                :components ((:file "problem")))
               (:module "caviar"
                :components ((:file "problem")))
               (:module "matmul"
                :components ((:file "problem")))
               (:module "flip-graph"
                :components ((:file "problem")))
               (:module "e-syn"
                :components ((:file "problem")))
               (:module "cranelift"
                :components ((:file "problem")))))