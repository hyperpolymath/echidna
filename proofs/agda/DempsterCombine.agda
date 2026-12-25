-- SPDX-License-Identifier: MPL-2.0
-- DempsterCombine.agda — exact-arithmetic model of Dempster's rule as
-- used in src/rust/verification/dempster_shafer.rs.
--
-- Source map (dempster_shafer.rs):
--   Mass p r u            MassFunction over {Proven}, {Refuted}, Θ;
--                         built only by proven / refuted / ignorance
--                         (lines 111-131)
--   ignorance             MassFunction::ignorance, line 111
--   _⊗_                   the double loop of combine_two, lines 216-225,
--                         before the division at lines 230-232
--   conflict              k accumulated at line 220
--
-- Difference from the Rust: masses here are natural-number numerators
-- over an implicit common denominator and are NOT renormalised after
-- each step; the Rust divides by (1 - k) each step in f64.  In exact
-- arithmetic normalising once at the end gives the same ratios, but
-- f64 addition and division round, so the Rust result may differ in
-- the last bits with order.  That float effect is not modelled.

{-# OPTIONS --safe --without-K #-}

module DempsterCombine where

open import Data.Nat using (ℕ; _+_; _*_)
open import Data.Nat.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂)
open +-*-Solver

record Mass : Set where
  constructor mass
  field
    p r u : ℕ
open Mass

ignorance : Mass
ignorance = mass 0 0 1

infixl 7 _⊗_
_⊗_ : Mass → Mass → Mass
mass p r u ⊗ mass p′ r′ u′ =
  mass (p * p′ + p * u′ + u * p′) (r * r′ + r * u′ + u * r′) (u * u′)

conflict : Mass → Mass → ℕ
conflict (mass p r u) (mass p′ r′ u′) = p * r′ + r * p′

mass-≡ : ∀ {a b c a′ b′ c′} → a ≡ a′ → b ≡ b′ → c ≡ c′
       → mass a b c ≡ mass a′ b′ c′
mass-≡ refl refl refl = refl

-- (3) Order: combination is commutative and associative.
⊗-comm : ∀ a b → a ⊗ b ≡ b ⊗ a
⊗-comm (mass p r u) (mass p′ r′ u′) = mass-≡
  (solve 4 (λ p u p′ u′ → p :* p′ :+ p :* u′ :+ u :* p′ := p′ :* p :+ p′ :* u :+ u′ :* p) refl p u p′ u′)
  (solve 4 (λ p u p′ u′ → p :* p′ :+ p :* u′ :+ u :* p′ := p′ :* p :+ p′ :* u :+ u′ :* p) refl r u r′ u′)
  (solve 2 (λ u u′ → u :* u′ := u′ :* u) refl u u′)

⊗-assoc : ∀ a b c → (a ⊗ b) ⊗ c ≡ a ⊗ (b ⊗ c)
⊗-assoc (mass p r u) (mass p′ r′ u′) (mass p″ r″ u″) = mass-≡
  (solve 6 (λ p u p′ u′ p″ u″ →
      (p :* p′ :+ p :* u′ :+ u :* p′) :* p″ :+ (p :* p′ :+ p :* u′ :+ u :* p′) :* u″ :+ (u :* u′) :* p″
   := p :* (p′ :* p″ :+ p′ :* u″ :+ u′ :* p″) :+ p :* (u′ :* u″) :+ u :* (p′ :* p″ :+ p′ :* u″ :+ u′ :* p″))
     refl p u p′ u′ p″ u″)
  (solve 6 (λ p u p′ u′ p″ u″ →
      (p :* p′ :+ p :* u′ :+ u :* p′) :* p″ :+ (p :* p′ :+ p :* u′ :+ u :* p′) :* u″ :+ (u :* u′) :* p″
   := p :* (p′ :* p″ :+ p′ :* u″ :+ u′ :* p″) :+ p :* (u′ :* u″) :+ u :* (p′ :* p″ :+ p′ :* u″ :+ u′ :* p″))
     refl r u r′ u′ r″ u″)
  (solve 3 (λ u u′ u″ → (u :* u′) :* u″ := u :* (u′ :* u″)) refl u u′ u″)

-- (1) Ignorance (timeouts, errors, unknowns: result_arbiter.rs line 409)
-- changes nothing, and raises no conflict.
⊗-ignorance : ∀ a → a ⊗ ignorance ≡ a
⊗-ignorance (mass p r u) = mass-≡
  (solve 1 (λ p → p :* con 0 :+ p :* con 1 :+ con 0 := p) refl p |> fix p u)
  (solve 1 (λ r → r :* con 0 :+ r :* con 1 :+ con 0 := r) refl r |> fix r u)
  (solve 1 (λ u → u :* con 1 := u) refl u)
  where
    open import Data.Nat.Properties using (*-zeroʳ; +-identityʳ)
    open import Relation.Binary.PropositionalEquality using (trans; cong)
    fix : ∀ x u → x * 0 + x * 1 + 0 ≡ x → x * 0 + x * 1 + u * 0 ≡ x
    fix x u e = trans (cong (λ z → x * 0 + x * 1 + z) (*-zeroʳ u)) e
    _|>_ : ∀ {A B : Set} → A → (A → B) → B
    x |> f = f x

-- No mass on Proven in either input gives none in the output.
no-proven : ∀ r u r′ u′ → p (mass 0 r u ⊗ mass 0 r′ u′) ≡ 0
no-proven r u r′ u′ = solve 2 (λ u u′ → con 0 :* con 0 :+ con 0 :* u′ :+ u :* con 0 := con 0) refl u u′

-- Total conflict: full mass on Proven against full mass on Refuted
-- leaves no mass at all, so normalising would divide by zero.  The
-- Rust returns Err(HighConflict) at lines 227-229 before the division
-- at line 230 (read from the source, not run).
total-conflict : mass 1 0 0 ⊗ mass 0 1 0 ≡ mass 0 0 0
total-conflict = refl

total-conflict-k : conflict (mass 1 0 0) (mass 0 1 0) ≡ 1
total-conflict-k = refl
