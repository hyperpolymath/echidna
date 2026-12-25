-- SPDX-License-Identifier: MPL-2.0
-- TrustLattice.lean — Lean recheck of proofs/agda/TrustLattice.agda.
--
-- Same five-level type, same fifteen-constructor order relation, same
-- five theorems: reflexivity, antisymmetry, transitivity, Level1 is
-- bottom, Level5 is top. Core Lean only, no Mathlib. Not in the lakefile.
-- Checked with Lean 4.37.1 only; not tested on the pinned v4.13.0.

namespace TrustLattice

inductive TrustLevel : Type where
  | Level1 | Level2 | Level3 | Level4 | Level5

open TrustLevel

inductive LeT : TrustLevel → TrustLevel → Prop where
  | le11 : LeT Level1 Level1
  | le12 : LeT Level1 Level2
  | le13 : LeT Level1 Level3
  | le14 : LeT Level1 Level4
  | le15 : LeT Level1 Level5
  | le22 : LeT Level2 Level2
  | le23 : LeT Level2 Level3
  | le24 : LeT Level2 Level4
  | le25 : LeT Level2 Level5
  | le33 : LeT Level3 Level3
  | le34 : LeT Level3 Level4
  | le35 : LeT Level3 Level5
  | le44 : LeT Level4 Level4
  | le45 : LeT Level4 Level5
  | le55 : LeT Level5 Level5

theorem leT_refl (a : TrustLevel) : LeT a a := by
  cases a <;> constructor

theorem leT_antisym {a b : TrustLevel} (h : LeT a b) (k : LeT b a) : a = b := by
  cases h <;> first | rfl | cases k

theorem leT_trans {a b c : TrustLevel} (h : LeT a b) (k : LeT b c) : LeT a c := by
  cases h <;> cases k <;> constructor

theorem level1_bottom (a : TrustLevel) : LeT Level1 a := by
  cases a <;> constructor

theorem level5_top (a : TrustLevel) : LeT a Level5 := by
  cases a <;> constructor

end TrustLattice

#print axioms TrustLattice.leT_refl
#print axioms TrustLattice.leT_antisym
#print axioms TrustLattice.leT_trans
#print axioms TrustLattice.level1_bottom
#print axioms TrustLattice.level5_top
