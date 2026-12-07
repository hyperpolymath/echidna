; SPDX-License-Identifier: MPL-2.0
; Trivially unsatisfiable: z3 proves it instantly. Used by container-ci.yml
; to run a real proof against the solver binaries a built image pins.
(set-logic QF_LIA)
(declare-const x Int)
(assert (> x 0))
(assert (< x 0))
(check-sat)
