-- SPDX-License-Identifier: MPL-2.0
-- PortfolioReconcile.agda — model of PortfolioSolver::reconcile
-- (src/rust/verification/portfolio.rs, lines 108-162) and checked
-- facts about its verdict.  Self-contained: no library imports.
--
-- Source map (portfolio.rs):
--   Maybe Bool entry      SolverResult.verified : Option<bool>  (line 32)
--     nothing             timed out / did not complete          (line 32)
--     just true / false   solver completed with that answer
--   completed             filter verified.is_some()             (lines 109-110)
--   rec []                completed.is_empty() branch           (lines 116-125)
--   allEq b bs            the agreement loop                    (lines 128-138)
--   decide true  _        disagreeing.is_empty()                (lines 141-148)
--   decide false _        disagreement branch                   (lines 149-152)
--   CrossChecked          line 144;  SingleSolver  line 147
--   Inconclusive          line 151;  AllTimedOut   line 119
--
-- Not modelled: prover names, times, certificates, the agreeing /
-- disagreeing name lists, and how each backend fills `verified`.

{-# OPTIONS --safe --without-K #-}

module PortfolioReconcile where

data Bool : Set where
  true false : Bool

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

infixr 5 _∷_
data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

infix 4 _≡_
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

data Confidence : Set where
  CrossChecked SingleSolver Inconclusive AllTimedOut : Confidence

record Result : Set where
  constructor result
  field
    verified   : Maybe Bool
    confidence : Confidence
open Result

eqb : Bool → Bool → Bool
eqb true  true  = true
eqb false false = true
eqb _     _     = false

and : Bool → Bool → Bool
and true  b = b
and false _ = false

completed : List (Maybe Bool) → List Bool
completed []             = []
completed (nothing ∷ rs) = completed rs
completed (just b ∷ rs)  = b ∷ completed rs

allEq : Bool → List Bool → Bool
allEq b []       = true
allEq b (c ∷ cs) = and (eqb c b) (allEq b cs)

agreeConf : List Bool → Confidence
agreeConf []      = SingleSolver
agreeConf (_ ∷ _) = CrossChecked

decide : Bool → Bool → List Bool → Result
decide true  b bs = result (just b) (agreeConf bs)
decide false b bs = result nothing Inconclusive

rec : List Bool → Result
rec []       = result nothing AllTimedOut
rec (b ∷ bs) = decide (allEq b bs) b bs

reconcile : List (Maybe Bool) → Result
reconcile rs = rec (completed rs)

------------------------------------------------------------------------
-- Order-free description of the verdict
------------------------------------------------------------------------

hasT : List Bool → Bool
hasT []           = false
hasT (true  ∷ _)  = true
hasT (false ∷ bs) = hasT bs

hasF : List Bool → Bool
hasF []           = false
hasF (false ∷ _)  = true
hasF (true  ∷ bs) = hasF bs

spec : Bool → Bool → Maybe Bool
spec true  false = just true
spec false true  = just false
spec _     _     = nothing

decT : ∀ bs cs → verified (decide (allEq true bs) true cs) ≡ spec true (hasF bs)
decT []           cs = refl
decT (true  ∷ bs) cs = decT bs cs
decT (false ∷ bs) cs = refl

decF : ∀ bs cs → verified (decide (allEq false bs) false cs) ≡ spec (hasT bs) true
decF []           cs = refl
decF (false ∷ bs) cs = decF bs cs
decF (true  ∷ bs) cs = refl

-- The verdict depends only on whether some completed answer is true
-- and whether some completed answer is false.
verdict-spec : ∀ bs → verified (rec bs) ≡ spec (hasT bs) (hasF bs)
verdict-spec []           = refl
verdict-spec (true  ∷ bs) = decT bs bs
verdict-spec (false ∷ bs) = decF bs bs

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

spec-true : ∀ x y → spec x y ≡ just true → x ≡ true
spec-true true  false _ = refl
spec-true true  true  ()
spec-true false true  ()
spec-true false false ()

-- (1) A "verified = Some(true)" verdict needs a completed true answer.
proved-needs-true : ∀ rs → verified (reconcile rs) ≡ just true
                  → hasT (completed rs) ≡ true
proved-needs-true rs p =
  spec-true (hasT (completed rs)) (hasF (completed rs))
            (trans (sym (verdict-spec (completed rs))) p)

-- A timed-out entry at the front changes nothing (whole result).
timeout-neutral : ∀ rs → reconcile (nothing ∷ rs) ≡ reconcile rs
timeout-neutral rs = refl

-- No completed answer at all: never verified.
all-timeout : ∀ rs → completed rs ≡ [] → verified (reconcile rs) ≡ nothing
all-timeout rs p = cong (λ bs → verified (rec bs)) p

-- (3) Adding a disagreeing answer removes the verdict.
spec-TT : ∀ x → x ≡ true → spec x true ≡ nothing
spec-TT _ refl = refl

spec-TT' : ∀ y → y ≡ true → spec true y ≡ nothing
spec-TT' _ refl = refl

add-false : ∀ rs → hasT (completed rs) ≡ true
          → verified (reconcile (just false ∷ rs)) ≡ nothing
add-false rs p = trans (decF (completed rs) (completed rs)) (spec-TT _ p)

add-true : ∀ rs → hasF (completed rs) ≡ true
         → verified (reconcile (just true ∷ rs)) ≡ nothing
add-true rs p = trans (decT (completed rs) (completed rs)) (spec-TT' _ p)

------------------------------------------------------------------------
-- (2) Order: the verdict is the same for any reordering of the
-- completed answers.  (The confidence field is not covered here.)
------------------------------------------------------------------------

data Perm : List Bool → List Bool → Set where
  p-refl  : ∀ {xs} → Perm xs xs
  p-prep  : ∀ {x xs ys} → Perm xs ys → Perm (x ∷ xs) (x ∷ ys)
  p-swap  : ∀ {x y xs} → Perm (x ∷ y ∷ xs) (y ∷ x ∷ xs)
  p-trans : ∀ {xs ys zs} → Perm xs ys → Perm ys zs → Perm xs zs

hasT-perm : ∀ {xs ys} → Perm xs ys → hasT xs ≡ hasT ys
hasT-perm p-refl                        = refl
hasT-perm (p-prep {true}  p)            = refl
hasT-perm (p-prep {false} p)            = hasT-perm p
hasT-perm (p-swap {true}  {true})       = refl
hasT-perm (p-swap {true}  {false})      = refl
hasT-perm (p-swap {false} {true})       = refl
hasT-perm (p-swap {false} {false})      = refl
hasT-perm (p-trans p q)                 = trans (hasT-perm p) (hasT-perm q)

hasF-perm : ∀ {xs ys} → Perm xs ys → hasF xs ≡ hasF ys
hasF-perm p-refl                        = refl
hasF-perm (p-prep {false} p)            = refl
hasF-perm (p-prep {true}  p)            = hasF-perm p
hasF-perm (p-swap {true}  {true})       = refl
hasF-perm (p-swap {true}  {false})      = refl
hasF-perm (p-swap {false} {true})       = refl
hasF-perm (p-swap {false} {false})      = refl
hasF-perm (p-trans p q)                 = trans (hasF-perm p) (hasF-perm q)

cong₂ : {A B C : Set} (f : A → B → C) {x y : A} {u v : B}
      → x ≡ y → u ≡ v → f x u ≡ f y v
cong₂ f refl refl = refl

verdict-perm : ∀ {xs ys} → Perm xs ys → verified (rec xs) ≡ verified (rec ys)
verdict-perm {xs} {ys} p =
  trans (verdict-spec xs)
        (trans (cong₂ spec (hasT-perm p) (hasF-perm p)) (sym (verdict-spec ys)))

-- Repeating a completed answer leaves the verdict unchanged.
verdict-dup : ∀ b bs → verified (rec (b ∷ b ∷ bs)) ≡ verified (rec (b ∷ bs))
verdict-dup true  bs = trans (verdict-spec (true ∷ true ∷ bs)) (sym (verdict-spec (true ∷ bs)))
verdict-dup false bs = trans (verdict-spec (false ∷ false ∷ bs)) (sym (verdict-spec (false ∷ bs)))

------------------------------------------------------------------------
-- Outcome layer: src/rust/verification/result_arbiter.rs
--   outcome_to_verdict (lines 222-232) followed by the mapping to
--   SolverResult.verified in arbitrate (lines 331-335).
------------------------------------------------------------------------

data Outcome : Set where
  Proved               : Outcome  -- line 224, Proven  → Some(true)  (332)
  NoProofFound         : Outcome  -- line 225, Refuted → Some(false) (333)
  Timeout              : Outcome  -- line 226, → None (334)
  InvalidInput         : Outcome  -- line 227, Unknown → None (334)
  UnsupportedFeature   : Outcome  -- line 228
  InconsistentPremises : Outcome  -- line 229
  ProverError          : Outcome  -- line 230, Error → None (334)
  SystemError          : Outcome  -- line 230

toVerified : Outcome → Maybe Bool
toVerified Proved       = just true
toVerified NoProofFound = just false
toVerified _            = nothing

mapV : List Outcome → List (Maybe Bool)
mapV []       = []
mapV (o ∷ os) = toVerified o ∷ mapV os

anyProved : List Outcome → Bool
anyProved []            = false
anyProved (Proved ∷ _)  = true
anyProved (_ ∷ os)      = anyProved os

hasT-anyProved : ∀ os → hasT (completed (mapV os)) ≡ anyProved os
hasT-anyProved []                          = refl
hasT-anyProved (Proved ∷ os)               = refl
hasT-anyProved (NoProofFound ∷ os)         = hasT-anyProved os
hasT-anyProved (Timeout ∷ os)              = hasT-anyProved os
hasT-anyProved (InvalidInput ∷ os)         = hasT-anyProved os
hasT-anyProved (UnsupportedFeature ∷ os)   = hasT-anyProved os
hasT-anyProved (InconsistentPremises ∷ os) = hasT-anyProved os
hasT-anyProved (ProverError ∷ os)          = hasT-anyProved os
hasT-anyProved (SystemError ∷ os)          = hasT-anyProved os

-- (1) at outcome level: the categorical verdict is Some(true) only if
-- some attempt's outcome is Proved.
proved-needs-Proved : ∀ os → verified (reconcile (mapV os)) ≡ just true
                    → anyProved os ≡ true
proved-needs-Proved os p =
  trans (sym (hasT-anyProved os)) (proved-needs-true (mapV os) p)

data NoInfo : Outcome → Set where
  ni-timeout : NoInfo Timeout
  ni-invalid : NoInfo InvalidInput
  ni-unsupp  : NoInfo UnsupportedFeature
  ni-incons  : NoInfo InconsistentPremises
  ni-perr    : NoInfo ProverError
  ni-serr    : NoInfo SystemError

-- Timeouts, invalid (e.g. empty) input, unsupported, inconsistent
-- premises and errors leave the whole categorical result unchanged.
noinfo-neutral : ∀ {o} → NoInfo o → ∀ os
               → reconcile (mapV (o ∷ os)) ≡ reconcile (mapV os)
noinfo-neutral ni-timeout os = refl
noinfo-neutral ni-invalid os = refl
noinfo-neutral ni-unsupp  os = refl
noinfo-neutral ni-incons  os = refl
noinfo-neutral ni-perr    os = refl
noinfo-neutral ni-serr    os = refl
