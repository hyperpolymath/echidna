; SPDX-FileCopyrightText: 2025 ECHIDNA Project Team
; SPDX-License-Identifier: MPL-2.0

;; Factorial function with guards
;; Demonstrates ACL2's guard verification and executable specifications

(defun fact (n)
  (declare (xargs :guard (natp n)))
  (if (zp n)
      1
    (* n (fact (- n 1)))))

(defthm fact-positive
  (implies (natp n)
           (posp (fact n)))
  :hints (("Goal" :induct (fact n)))
  :rule-classes :type-prescription)

(defun fact-tail (n acc)
  (declare (xargs :guard (and (natp n) (posp acc))))
  (if (zp n)
      acc
    (fact-tail (- n 1) (* n acc))))

;; The step needs to move n past (fact (- n 1)).
(defthm times-commutes-2
  (equal (* x (* y z)) (* y (* x z)))
  :hints (("Goal" :use ((:instance associativity-of-* (x x) (y y) (z z))
                        (:instance associativity-of-* (x y) (y x) (z z)))
                  :in-theory (disable associativity-of-*))))

(defthm fact-tail-correct
  (implies (and (natp n) (posp acc))
           (equal (fact-tail n acc)
                  (* (fact n) acc)))
  :hints (("Goal" :induct (fact-tail n acc))))
