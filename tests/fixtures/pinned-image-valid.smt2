; SPDX-License-Identifier: MPL-2.0
; The negation of a valid goal (x = x): z3 answers `unsat` instantly, which
; proves the goal. Used by container-ci.yml to run a real proof against the
; solver binaries a built image pins.
(set-logic QF_LIA)
(declare-fun x () Int)
(assert (not (= x x)))
(check-sat)
