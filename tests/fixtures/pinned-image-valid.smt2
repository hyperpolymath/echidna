; SPDX-License-Identifier: MPL-2.0
; A valid goal: z3 proves it instantly (the backend asserts its negation,
; which is unsatisfiable). Used by container-ci.yml to run a real proof
; against the solver binaries a built image pins. Each top-level assertion
; is a goal, so an unsatisfiable assertion set would be reported as
; inconsistent premises, not proved.
(set-logic QF_LIA)
(declare-fun x () Int)
(assert (= x x))
(check-sat)
