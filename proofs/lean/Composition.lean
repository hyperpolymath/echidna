-- SPDX-License-Identifier: MPL-2.0
-- Composition.lean — Lean leg for meta-checker/src/Echidna/Composition.agda.
--
-- Statement-by-statement restatement of the five ledger theorems
-- CMP-1 `cut`, CMP-2 `explosion`, CMP-3 `compose-realised`,
-- CMP-4 `detector-cannot-miss`, CMP-5 `detector-must-flag`,
-- with the helper lemmas they use.
--
-- Kept proof-relevant, as in the Agda: satisfaction lands in `Type`
-- (Agda `Set`), negation is `X → Empty`, the existential is `Σ`, and a
-- decision is a sum. Nothing is truncated into `Prop`, so no statement
-- is weaker than its Agda source.
--
-- Naming: Agda `⊨*`, `⊩`, hyphens and subscripts have no direct Lean
-- spelling: `SatAll`, `Entails`, and underscores are used instead.
-- Agda `Dec (Conflicts Γ Δ)` is spelt as the sum
-- `Conflicts Γ Δ ⊕ Not' (Conflicts Γ Δ)`.
--
-- Not restated: the record `Proof`, `compose`, `weaken-left/right` and
-- the `Literals` example (none is a ledger row).
-- Not in the lakefile. Core Lean only.

namespace Echidna.Composition

universe u

/-- Agda `¬_` on `Set`. -/
def Not' (X : Type u) : Type u := X → Empty

/-- Every element satisfies `P` (Agda `All`). -/
inductive All {A : Type} (P : A → Type) : List A → Type where
  | nil  : All P []
  | cons : {x : A} → {xs : List A} → P x → All P xs → All P (x :: xs)

section Semantics

variable {Form Model : Type} (sat : Model → Form → Type)

/-- Agda `M ⊨* Γ`. -/
def SatAll (M : Model) (Γ : List Form) : Type := All (sat M) Γ

/-- Agda `Γ ⊩ φ`: every model of `Γ` satisfies `φ`. -/
def Entails (Γ : List Form) (φ : Form) : Type :=
  (M : Model) → SatAll sat M Γ → sat M φ

/-- Agda `Consistent Γ`. -/
def Consistent (Γ : List Form) : Type := (M : Model) × SatAll sat M Γ

def left {M : Model} : (Γ Δ : List Form) → SatAll sat M (Γ ++ Δ) → SatAll sat M Γ
  | [],     _, _            => .nil
  | _ :: Γ, Δ, .cons p h    => .cons p (left Γ Δ h)

def right {M : Model} : (Γ Δ : List Form) → SatAll sat M (Γ ++ Δ) → SatAll sat M Δ
  | [],     _, h            => h
  | _ :: Γ, Δ, .cons _ h    => right Γ Δ h

/-- CMP-1 `cut`. -/
def cut {Γ₁ Γ₂ : List Form} {φ ψ : Form}
    (h₁ : Entails sat Γ₁ φ) (h₂ : Entails sat (φ :: Γ₂) ψ) :
    Entails sat (Γ₁ ++ Γ₂) ψ :=
  fun M m => h₂ M (.cons (h₁ M (left sat Γ₁ Γ₂ m)) (right sat Γ₁ Γ₂ m))

/-- CMP-2 `explosion`. -/
def explosion {Γ : List Form} (nc : Not' (Consistent sat Γ)) (φ : Form) :
    Entails sat Γ φ :=
  fun M m => (nc ⟨M, m⟩).elim

/-- Agda `SoundDetector`. -/
def SoundDetector (Conflicts : List Form → List Form → Type) : Type :=
  (Γ Δ : List Form) → Not' (Conflicts Γ Δ) → Consistent sat (Γ ++ Δ)

/-- CMP-3 `compose-realised`. -/
def compose_realised {Conflicts : List Form → List Form → Type}
    (det : SoundDetector sat Conflicts)
    {Γ₁ Γ₂ : List Form} {φ ψ : Form}
    (h₁ : Entails sat Γ₁ φ) (h₂ : Entails sat (φ :: Γ₂) ψ)
    (nc : Not' (Conflicts Γ₁ Γ₂)) :
    (M : Model) × (SatAll sat M (Γ₁ ++ Γ₂) × sat M ψ) :=
  match det Γ₁ Γ₂ nc with
  | ⟨M, m⟩ => ⟨M, m, cut sat h₁ h₂ M m⟩

/-- CMP-4 `detector-cannot-miss`. -/
def detector_cannot_miss {Conflicts : List Form → List Form → Type}
    (det : SoundDetector sat Conflicts) (Γ Δ : List Form)
    (inc : Not' (Consistent sat (Γ ++ Δ))) : Not' (Not' (Conflicts Γ Δ)) :=
  fun noc => inc (det Γ Δ noc)

/-- CMP-5 `detector-must-flag`. -/
def detector_must_flag {Conflicts : List Form → List Form → Type}
    (det : SoundDetector sat Conflicts)
    (decide : (Γ Δ : List Form) → Conflicts Γ Δ ⊕ Not' (Conflicts Γ Δ))
    (Γ Δ : List Form) (inc : Not' (Consistent sat (Γ ++ Δ))) : Conflicts Γ Δ :=
  match decide Γ Δ with
  | .inl c  => c
  | .inr nc => (inc (det Γ Δ nc)).elim

end Semantics

end Echidna.Composition

#print axioms Echidna.Composition.cut
#print axioms Echidna.Composition.explosion
#print axioms Echidna.Composition.compose_realised
#print axioms Echidna.Composition.detector_cannot_miss
#print axioms Echidna.Composition.detector_must_flag
