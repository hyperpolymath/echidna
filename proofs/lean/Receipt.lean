-- SPDX-License-Identifier: MPL-2.0
-- Receipt.lean — Lean leg for meta-checker/src/Echidna/Receipt.agda.
--
-- Restates the ten ledger theorems RCP-1 to RCP-10 over the same
-- two-world model, proof-relevantly (`Type`, `Σ`, `X → Empty`), so no
-- statement is weaker than its Agda source.
--
-- Spelling changes: hyphens to underscores; `≈` is `Acc`, `≈′` is
-- `Acc'`; `⟦_⟧` is `Sem`; primes replace `′`. Agda implicit arguments
-- under a binder (`∀ {w′} →`, `∀ {frame φ w} →`) are explicit here.
-- `Vec`/`All` from the Agda standard library are defined locally.
-- Not in the lakefile. Core Lean only.

namespace Echidna.Receipt

inductive World : Type where
  | here | there

inductive Acc : World → World → Type where
  | here   : Acc .here .here
  | there  : Acc .there .there
  | cross  : Acc .here .there
  | cross' : Acc .there .here

def Acc.rfl' : (w : World) → Acc w w
  | .here => .here
  | .there => .there

inductive Atom : Type where
  | sound

def Sem : Atom → World → Type
  | .sound, .here  => Unit
  | .sound, .there => Empty

def Receipt (φ : Atom) (w : World) : Type := (w' : World) → Acc w w' → Sem φ w'

/-- RCP-1 `receipt-factive`. -/
def receipt_factive {φ : Atom} {w : World} (r : Receipt φ w) : Sem φ w :=
  r w (Acc.rfl' w)

inductive Evidence : Atom → Type where
  | sound : Evidence .sound

def grounds {φ : Atom} (_ : Evidence φ) : World := .here

def Warrant (φ : Atom) (w : World) : Type :=
  (e : Evidence φ) × (Acc w (grounds e) × Sem φ (grounds e))

def warrant_elsewhere : Warrant .sound .there := ⟨.sound, .cross', ()⟩

/-- RCP-2 `warrant-not-factive`. -/
def warrant_not_factive :
    (w : World) × (Warrant .sound w × (Sem .sound w → Empty)) :=
  ⟨.there, warrant_elsewhere, fun z => z⟩

/-- RCP-3 `warrant-not-receipt`. -/
def warrant_not_receipt (_ : Warrant .sound .there) (r : Receipt .sound .there) : Empty :=
  r .there .there

/-- RCP-4 `no-receipt-anywhere`. -/
def no_receipt_anywhere : (w : World) → Receipt .sound w → Empty
  | .here,  r => r .there .cross
  | .there, r => r .there .there

inductive Acc' : World → World → Type where
  | here  : Acc' .here .here
  | there : Acc' .there .there

def Acc'.rfl' : (w : World) → Acc' w w
  | .here => .here
  | .there => .there

def Receipt' (φ : Atom) (w : World) : Type := (w' : World) → Acc' w w' → Sem φ w'

def receipt_in_sharpened_frame : Receipt' .sound .here
  | .here, _ => ()
  | .there, h => nomatch h

/-- RCP-5 `receipt′-factive`. -/
def receipt'_factive {φ : Atom} {w : World} (r : Receipt' φ w) : Sem φ w :=
  r w (Acc'.rfl' w)

inductive Frame : Type where
  | coarse | sharpened

def Accessible : Frame → World → World → Type
  | .coarse    => Acc
  | .sharpened => Acc'

def FrameReceipt : Frame → Atom → World → Type
  | .coarse    => Receipt
  | .sharpened => Receipt'

/-- RCP-6 `frame-receipt-factive`. -/
def frame_receipt_factive : {frame : Frame} → {φ : Atom} → {w : World} →
    FrameReceipt frame φ w → Sem φ w
  | .coarse,    _, _ => receipt_factive
  | .sharpened, _, _ => receipt'_factive

def FrameWarrant (frame : Frame) (φ : Atom) (w : World) : Type :=
  (e : Evidence φ) × (Accessible frame w (grounds e) × Sem φ (grounds e))

inductive Vec (A : Type) : Nat → Type where
  | nil  : Vec A 0
  | cons : {n : Nat} → A → Vec A n → Vec A (n + 1)

inductive AllV {A : Type} (P : A → Type) : {n : Nat} → Vec A n → Type where
  | nil  : AllV P .nil
  | cons : {n : Nat} → {x : A} → {xs : Vec A n} → P x → AllV P xs → AllV P (.cons x xs)

structure TestEvidence (φ : Atom) : Type where
  extra_samples : Nat
  samples       : Vec World (extra_samples + 1)
  passed        : AllV (fun w => Sem φ w) samples

def one_passing_sample : TestEvidence .sound :=
  ⟨0, .cons .here .nil, .cons () .nil⟩

/-- The claim at the head sample, if there is one. -/
def HeadSem : {n : Nat} → Vec World n → Type
  | _, .nil      => Unit
  | _, .cons x _ => Sem .sound x

/-- RCP-7 `false-sample-rejected`. Written with the recursor: Lean's
pattern-match compiler would otherwise bring in `propext`. -/
noncomputable def false_sample_rejected {n : Nat} {rest : Vec World n}
    (h : AllV (fun w => Sem .sound w) (.cons .there rest)) : Empty :=
  AllV.rec (motive := fun {_} v _ => HeadSem v) () (fun p _ _ => p) h

inductive Axiom : Type where
  | funext | choice | em

inductive Verdict : Type where
  | proven | proven_with_postulates | tested_only | argued | no_claim

def Asserts (assumptions : Axiom → Type) (frame : Frame) :
    Verdict → Atom → World → Type
  | .proven,                 φ, w => FrameReceipt frame φ w
  | .proven_with_postulates, φ, w => (ax : Axiom) × (assumptions ax → FrameReceipt frame φ w)
  | .tested_only,            φ, _ => TestEvidence φ
  | .argued,                 φ, w => FrameWarrant frame φ w
  | .no_claim,               _, _ => Unit

/-- RCP-8 `no-free-promotion`. -/
def no_free_promotion {assumptions : Axiom → Type}
    (promote : (frame : Frame) → (φ : Atom) → (w : World) →
      Asserts assumptions frame .argued φ w → Asserts assumptions frame .proven φ w) :
    Empty :=
  (promote .coarse .sound .there warrant_elsewhere : Receipt .sound .there) .there .there

/-- RCP-9 `no-unconditional-postulate-promotion`. -/
def no_unconditional_postulate_promotion
    (promote : (assumptions : Axiom → Type) → (frame : Frame) → (φ : Atom) → (w : World) →
      Asserts assumptions frame .proven_with_postulates φ w →
      Asserts assumptions frame .proven φ w) : Empty :=
  (promote (fun _ => Empty) .sharpened .sound .there
    ⟨.em, fun impossible => impossible.elim⟩ : Receipt' .sound .there) .there .there

/-- RCP-10 `no-test-promotion`. -/
def no_test_promotion {assumptions : Axiom → Type}
    (promote : (frame : Frame) → (φ : Atom) → (w : World) →
      Asserts assumptions frame .tested_only φ w → Asserts assumptions frame .proven φ w) :
    Empty :=
  (promote .sharpened .sound .there one_passing_sample : Receipt' .sound .there) .there .there

end Echidna.Receipt

#print axioms Echidna.Receipt.receipt_factive
#print axioms Echidna.Receipt.warrant_not_factive
#print axioms Echidna.Receipt.warrant_not_receipt
#print axioms Echidna.Receipt.no_receipt_anywhere
#print axioms Echidna.Receipt.receipt'_factive
#print axioms Echidna.Receipt.frame_receipt_factive
#print axioms Echidna.Receipt.false_sample_rejected
#print axioms Echidna.Receipt.no_free_promotion
#print axioms Echidna.Receipt.no_unconditional_postulate_promotion
#print axioms Echidna.Receipt.no_test_promotion
#print axioms Echidna.Receipt.HeadSem
