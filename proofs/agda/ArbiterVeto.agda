-- SPDX-License-Identifier: MPL-2.0
-- ArbiterVeto.agda — the disagreement veto in ResultArbiter::arbitrate
-- (src/rust/verification/result_arbiter.rs).  No library imports.
--
-- Source map (result_arbiter.rs unless stated):
--   Verdict               enum Verdict, bayesian_arbiter.rs
--   ov                    outcome_to_verdict, lines 222-232
--   dis a w               does attempt verdict a land in `disagreeing`
--                         when the policy's winning verdict is w,
--                         lines 441-453
--   final v d             the veto, lines 458-462
-- The winning verdict w and the policy's own `verified` value v are
-- left arbitrary, so the result holds for Portfolio, Bayesian and
-- Dempster-Shafer alike.  Nothing is claimed here about how a policy
-- chooses w.

{-# OPTIONS --safe --without-K #-}

module ArbiterVeto where

open import PortfolioReconcile

data Verdict : Set where
  Proven Refuted VTimeout VUnknown VError : Verdict

ov : Outcome → Verdict
ov Proved               = Proven
ov NoProofFound         = Refuted
ov Timeout              = VTimeout
ov InvalidInput         = VUnknown
ov UnsupportedFeature   = VUnknown
ov InconsistentPremises = VUnknown
ov ProverError          = VError
ov SystemError          = VError

dis : Verdict → Verdict → Bool
dis Proven  Proven  = false
dis Refuted Refuted = false
dis Proven  _       = true
dis Refuted _       = true
dis _       _       = false

or : Bool → Bool → Bool
or true  _ = true
or false b = b

anyDis : List Outcome → Verdict → Bool
anyDis []       w = false
anyDis (o ∷ os) w = or (dis (ov o) w) (anyDis os w)

final : Maybe Bool → Bool → Maybe Bool
final v false = v
final v true  = nothing

hasP : List Outcome → Bool
hasP []       = false
hasP (o ∷ os) = or (dis (ov o) Refuted) (hasP os)

hasR : List Outcome → Bool
hasR []       = false
hasR (o ∷ os) = or (dis (ov o) Proven) (hasR os)

-- hasP / hasR say "some outcome is Proved" / "some is NoProofFound".
hasP-head : ∀ os → hasP (Proved ∷ os) ≡ true
hasP-head os = refl
hasR-head : ∀ os → hasR (NoProofFound ∷ os) ≡ true
hasR-head os = refl

or-r : ∀ a {b} → b ≡ true → or a b ≡ true
or-r true  _ = refl
or-r false p = p

data NotProven : Verdict → Set where
  np-r : NotProven Refuted
  np-t : NotProven VTimeout
  np-u : NotProven VUnknown
  np-e : NotProven VError

lemP : ∀ os {w} → NotProven w → hasP os ≡ true → anyDis os w ≡ true
lemP [] _ ()
lemP (Proved ∷ os) np-r _ = refl
lemP (Proved ∷ os) np-t _ = refl
lemP (Proved ∷ os) np-u _ = refl
lemP (Proved ∷ os) np-e _ = refl
lemP (NoProofFound ∷ os) np-t _ = refl
lemP (NoProofFound ∷ os) np-u _ = refl
lemP (NoProofFound ∷ os) np-e _ = refl
lemP (NoProofFound ∷ os) np-r p = lemP os np-r p
lemP (Timeout ∷ os) n p = lemP os n p
lemP (InvalidInput ∷ os) n p = lemP os n p
lemP (UnsupportedFeature ∷ os) n p = lemP os n p
lemP (InconsistentPremises ∷ os) n p = lemP os n p
lemP (ProverError ∷ os) n p = lemP os n p
lemP (SystemError ∷ os) n p = lemP os n p

eqR : ∀ os → anyDis os Proven ≡ hasR os
eqR []       = refl
eqR (o ∷ os) = cong (or (dis (ov o) Proven)) (eqR os)

eqP : ∀ os → anyDis os Refuted ≡ hasP os
eqP []       = refl
eqP (o ∷ os) = cong (or (dis (ov o) Refuted)) (eqP os)

-- (2) Any Proved together with any NoProofFound puts something in
-- `disagreeing`, whatever verdict the policy picked ...
veto-fires : ∀ os w → hasP os ≡ true → hasR os ≡ true → anyDis os w ≡ true
veto-fires os Proven   _ r = trans (eqR os) r
veto-fires os Refuted  p _ = trans (eqP os) p
veto-fires os VTimeout p _ = lemP os np-t p
veto-fires os VUnknown p _ = lemP os np-u p
veto-fires os VError   p _ = lemP os np-e p

final-veto : ∀ v {d} → d ≡ true → final v d ≡ nothing
final-veto v refl = refl

-- ... so the final `verified` is None under every policy.
disagreement-no-verdict : ∀ os w v → hasP os ≡ true → hasR os ≡ true
                        → final v (anyDis os w) ≡ nothing
disagreement-no-verdict os w v p r = final-veto v (veto-fires os w p r)
