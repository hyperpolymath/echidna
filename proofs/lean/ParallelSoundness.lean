-- SPDX-License-Identifier: MPL-2.0
-- ParallelSoundness.lean — Lean leg for
-- meta-checker/src/Echidna/ParallelSoundness.agda (PAR-1 to PAR-9).
--
-- Same model: a vector of prover results, the `speculative` disjunction,
-- and the race protocol (`start`, `step`, `run`) with its invariant.
--
-- Changes from the Agda, none weakening a ledger statement:
--   * hyphens to underscores; `Fin`, `Vec`, `Any` are defined locally
--     (`Fin'`, `Vec`, `AnyT`) by recursion on the length, which keeps
--     Lean's pattern-match compiler from bringing in `propext`;
--   * Agda `_≡_` is Lean `=`; `Good`, `Armed`, `Inv`, `IsSet` are
--     `Prop`-valued (each is an equation, `⊤` or `⊥` in the Agda);
--   * `∃` carrying an index is a subtype where it is used to compute.
-- Not restated: the closed examples at the end of the Agda file.
-- Not in the lakefile. Core Lean only.

namespace Echidna.ParallelSoundness

/-- Agda `Fin n`, by recursion on `n`. -/
def Fin' : Nat → Type
  | 0     => Empty
  | n + 1 => Option (Fin' n)

/-- Agda `Vec A n`, by recursion on `n`. -/
def Vec (A : Type) : Nat → Type
  | 0     => Unit
  | n + 1 => A × Vec A n

def fzero {n : Nat} : Fin' (n + 1) := (none : Option (Fin' n))
def fsuc {n : Nat} (i : Fin' n) : Fin' (n + 1) := (some i : Option (Fin' n))

def lookupAux {A : Type} : (n : Nat) → Vec A n → Fin' n → A
  | 0,     _, i => (i : Empty).elim
  | n + 1, v, i =>
    match (i : Option (Fin' n)) with
    | none   => (v : A × Vec A n).1
    | some j => lookupAux n (v : A × Vec A n).2 j

def lookup {A : Type} {n : Nat} (v : Vec A n) (i : Fin' n) : A := lookupAux n v i

def IsTrue : Bool → Type
  | true  => Unit
  | false => Empty

/-- Agda `Any IsTrue xs`. -/
def AnyT : (n : Nat) → Vec Bool n → Type
  | 0,     _ => Empty
  | n + 1, v => IsTrue (v : Bool × Vec Bool n).1 ⊕ AnyT n (v : Bool × Vec Bool n).2

def speculativeAux : (n : Nat) → Vec Bool n → Bool
  | 0,     _ => false
  | n + 1, v => (v : Bool × Vec Bool n).1 || speculativeAux n (v : Bool × Vec Bool n).2

def speculative {n : Nat} (v : Vec Bool n) : Bool := speculativeAux n v

def orCase : (b c : Bool) → IsTrue (b || c) → IsTrue b ⊕ IsTrue c
  | true,  _, _ => .inl ()
  | false, _, p => .inr p

def orL : (b c : Bool) → IsTrue b → IsTrue (b || c)
  | true,  _, _ => ()
  | false, _, h => (h : Empty).elim

def orR : (b c : Bool) → IsTrue c → IsTrue (b || c)
  | true,  _, _ => ()
  | false, _, h => h

theorem isTrue_eq : (b : Bool) → IsTrue b → b = true
  | true,  _ => rfl
  | false, h => (h : Empty).elim

def eq_isTrue (b : Bool) (h : b = true) : IsTrue b :=
  Eq.mpr (congrArg IsTrue h) ()

def speculative_soundAux : (n : Nat) → (xs : Vec Bool n) → IsTrue (speculativeAux n xs) → AnyT n xs
  | 0,     _,  p => (p : Empty).elim
  | n + 1, xs, p =>
    match orCase (xs : Bool × Vec Bool n).1 (speculativeAux n (xs : Bool × Vec Bool n).2) p with
    | .inl h => (Sum.inl h : IsTrue (xs : Bool × Vec Bool n).1 ⊕ AnyT n (xs : Bool × Vec Bool n).2)
    | .inr h => (Sum.inr (speculative_soundAux n _ h) : IsTrue (xs : Bool × Vec Bool n).1 ⊕ AnyT n (xs : Bool × Vec Bool n).2)

/-- PAR-1 `speculative-sound`. -/
def speculative_sound {n : Nat} (xs : Vec Bool n) (p : IsTrue (speculative xs)) : AnyT n xs :=
  speculative_soundAux n xs p

def speculative_completeAux : (n : Nat) → (xs : Vec Bool n) → AnyT n xs → IsTrue (speculativeAux n xs)
  | 0,     _,  a => (a : Empty).elim
  | n + 1, xs, a =>
    match (a : IsTrue (xs : Bool × Vec Bool n).1 ⊕ AnyT n (xs : Bool × Vec Bool n).2) with
    | .inl h => orL _ _ h
    | .inr h => orR (xs : Bool × Vec Bool n).1 _ (speculative_completeAux n _ h)

/-- PAR-2 `speculative-complete`. -/
def speculative_complete {n : Nat} (xs : Vec Bool n) (a : AnyT n xs) : IsTrue (speculative xs) :=
  speculative_completeAux n xs a

def any_indexAux : (n : Nat) → (xs : Vec Bool n) → AnyT n xs → { i : Fin' n // lookup xs i = true }
  | 0,     _,  a => (a : Empty).elim
  | n + 1, xs, a =>
    match (a : IsTrue (xs : Bool × Vec Bool n).1 ⊕ AnyT n (xs : Bool × Vec Bool n).2) with
    | .inl h => ⟨fzero, isTrue_eq _ h⟩
    | .inr h =>
      match any_indexAux n (xs : Bool × Vec Bool n).2 h with
      | ⟨i, eq⟩ => ⟨fsuc i, eq⟩

def any_index {n : Nat} (xs : Vec Bool n) (a : AnyT n xs) : { i : Fin' n // lookup xs i = true } :=
  any_indexAux n xs a

def index_anyAux : (n : Nat) → (xs : Vec Bool n) → (i : Fin' n) → lookup xs i = true → AnyT n xs
  | 0,     _,  i, _ => (i : Empty).elim
  | n + 1, xs, i, h =>
    match (i : Option (Fin' n)), h with
    | none,   h => (Sum.inl (eq_isTrue _ h) : IsTrue (xs : Bool × Vec Bool n).1 ⊕ AnyT n (xs : Bool × Vec Bool n).2)
    | some j, h => (Sum.inr (index_anyAux n (xs : Bool × Vec Bool n).2 j h) : IsTrue (xs : Bool × Vec Bool n).1 ⊕ AnyT n (xs : Bool × Vec Bool n).2)

def index_any {n : Nat} (xs : Vec Bool n) (i : Fin' n) (h : lookup xs i = true) : AnyT n xs :=
  index_anyAux n xs i h

def IsNone {A : Type} : Option A → Prop
  | none   => True
  | some _ => False

theorem none_ne_some {A : Type} {w : A} (h : (none : Option A) = some w) : False :=
  Eq.subst (motive := fun m => IsNone m) h True.intro

structure State (n : Nat) : Type where
  winner    : Option (Fin' n)
  cancelled : Bool

inductive Event (n : Nat) : Type where
  | done   : Fin' n → Event n
  | signal : Event n

variable {n : Nat}

def start : State n := ⟨none, false⟩

def cas : Option (Fin' n) → Fin' n → Option (Fin' n)
  | none,   i => some i
  | some w, _ => some w

def finish : Bool → Option (Fin' n) → Fin' n → Option (Fin' n)
  | true,  w, i => cas w i
  | false, w, _ => w

def signalled : Option (Fin' n) → Bool → Bool
  | some _, _ => true
  | none,   c => c

def step (rs : Vec Bool n) : State n → Event n → State n
  | ⟨w, c⟩, .done i => ⟨finish (!c && lookup rs i) w i, c⟩
  | ⟨w, c⟩, .signal => ⟨w, signalled w c⟩

def run (rs : Vec Bool n) : State n → List (Event n) → State n
  | s, []      => s
  | s, e :: es => run rs (step rs s e) es

def Good (rs : Vec Bool n) : Option (Fin' n) → Prop
  | none   => True
  | some w => lookup rs w = true

def Armed : Option (Fin' n) → Bool → Prop
  | none,   c => c = false
  | some _, _ => True

structure Inv (rs : Vec Bool n) (s : State n) : Prop where
  good  : Good rs s.winner
  armed : Armed s.winner s.cancelled

theorem start_inv (rs : Vec Bool n) : Inv rs start := ⟨True.intro, rfl⟩

theorem finish_just : (b : Bool) → (v i : Fin' n) → finish b (some v) i = some v
  | true,  _, _ => rfl
  | false, _, _ => rfl

theorem done_from_nothing (rs : Vec Bool n) (i : Fin' n) :
    (b : Bool) → lookup rs i = b → Inv rs ⟨finish b none i, false⟩
  | true,  eq => ⟨eq, True.intro⟩
  | false, _  => ⟨True.intro, rfl⟩

theorem step_inv (rs : Vec Bool n) : (s : State n) → (e : Event n) → Inv rs s → Inv rs (step rs s e)
  | ⟨some v, c⟩, .done i, inv =>
    ⟨Eq.subst (motive := fun m => Good rs m) (finish_just (!c && lookup rs i) v i).symm inv.good,
     Eq.subst (motive := fun m => Armed m c) (finish_just (!c && lookup rs i) v i).symm True.intro⟩
  | ⟨none, true⟩,  .done _, inv => Bool.noConfusion (inv.armed : true = false)
  | ⟨none, false⟩, .done i, _   => done_from_nothing rs i (lookup rs i) rfl
  | ⟨some _, _⟩,   .signal, inv => ⟨inv.good, True.intro⟩
  | ⟨none, _⟩,     .signal, inv => inv

theorem run_inv (rs : Vec Bool n) : (s : State n) → (es : List (Event n)) → Inv rs s → Inv rs (run rs s es)
  | _, [],      inv => inv
  | s, e :: es, inv => run_inv rs (step rs s e) es (step_inv rs s e inv)

/-- PAR-3 `race-sound`. -/
theorem race_sound (rs : Vec Bool n) (es : List (Event n)) {w : Fin' n}
    (eq : (run rs start es).winner = some w) : lookup rs w = true :=
  Eq.subst (motive := fun m => Good rs m) eq (run_inv rs start es (start_inv rs)).good

theorem step_keeps (rs : Vec Bool n) {w : Fin' n} :
    (s : State n) → (e : Event n) → s.winner = some w → (step rs s e).winner = some w
  | ⟨some v, c⟩, .done i, h => (finish_just (!c && lookup rs i) v i).trans h
  | ⟨some _, _⟩, .signal, h => h
  | ⟨none, _⟩,   _,       h => (none_ne_some (h : none = some w)).elim

/-- PAR-4 `winner-stable`. -/
theorem winner_stable (rs : Vec Bool n) {w : Fin' n} :
    (s : State n) → (es : List (Event n)) → s.winner = some w → (run rs s es).winner = some w
  | _, [],      eq => eq
  | s, e :: es, eq => winner_stable rs (step rs s e) es (step_keeps rs s e eq)

/-- PAR-5 `preempted-inert`. -/
theorem preempted_inert (rs : Vec Bool n) (w : Option (Fin' n)) (i : Fin' n) :
    step rs ⟨w, true⟩ (.done i) = ⟨w, true⟩ := rfl

/-- PAR-6 `cancel-after-win`. -/
theorem cancel_after_win (rs : Vec Bool n) (es : List (Event n)) :
    Armed (run rs start es).winner (run rs start es).cancelled :=
  (run_inv rs start es (start_inv rs)).armed

inductive Mem (e : Event n) : List (Event n) → Type where
  | now   : {es : List (Event n)} → Mem e (e :: es)
  | later : {e' : Event n} → {es : List (Event n)} → Mem e es → Mem e (e' :: es)

def IsSet : Option (Fin' n) → Prop
  | none   => False
  | some _ => True

theorem set_stays (rs : Vec Bool n) (s : State n) (es : List (Event n)) {w : Fin' n}
    (eq : s.winner = some w) : IsSet (run rs s es).winner :=
  Eq.subst (motive := fun m => IsSet m) (winner_stable rs s es eq).symm True.intro

theorem done_sets (rs : Vec Bool n) (i : Fin' n) (ok : lookup rs i = true) :
    (s : State n) → Inv rs s → ∃ w, (step rs s (.done i)).winner = some w
  | ⟨some v, c⟩,   _   => ⟨v, finish_just (!c && lookup rs i) v i⟩
  | ⟨none, true⟩,  inv => Bool.noConfusion (inv.armed : true = false)
  | ⟨none, false⟩, _   => ⟨i, congrArg (fun b => finish b none i) ok⟩

/-- PAR-7 `race-complete`. -/
theorem race_complete (rs : Vec Bool n) {i : Fin' n} (ok : lookup rs i = true) :
    (es : List (Event n)) → (s : State n) → Inv rs s → Mem (.done i) es →
    IsSet (run rs s es).winner
  | _ :: es, s, inv, .now =>
    match done_sets rs i ok s inv with
    | ⟨_, eq⟩ => set_stays rs (step rs s (.done i)) es eq
  | e :: es, s, inv, .later p =>
    race_complete rs ok es (step rs s e) (step_inv rs s e inv) p

def pick : Bool → Fin' n → Option (Fin' n) → Option (Fin' n)
  | true,  i, _    => some i
  | false, _, rest => rest

def first (rs : Vec Bool n) : List (Event n) → Option (Fin' n)
  | []            => none
  | .signal :: es => first rs es
  | .done i :: es => pick (lookup rs i) i (first rs es)

theorem winner_is_first_go (rs : Vec Bool n) (i : Fin' n) (es : List (Event n))
    (ih : (run rs start es).winner = first rs es) :
    (b : Bool) → (run rs ⟨finish b none i, false⟩ es).winner = pick b i (first rs es)
  | true  => winner_stable rs ⟨some i, false⟩ es rfl
  | false => ih

/-- PAR-8 `winner-is-first`. -/
theorem winner_is_first (rs : Vec Bool n) :
    (es : List (Event n)) → (run rs start es).winner = first rs es
  | []            => rfl
  | .signal :: es => winner_is_first rs es
  | .done i :: es => winner_is_first_go rs i es (winner_is_first rs es) (lookup rs i)

def Covers (es : List (Event n)) : Type := (i : Fin' n) → Mem (.done i) es

def isSet_just : (m : Option (Fin' n)) → IsSet m → { w : Fin' n // m = some w }
  | some w, _ => ⟨w, rfl⟩
  | none,   h => (h : False).elim

/-- PAR-9 `race-agrees` (one direction). -/
theorem race_agrees (rs : Vec Bool n) (es : List (Event n)) (cov : Covers es)
    (p : IsTrue (speculative rs)) : IsSet (run rs start es).winner :=
  match any_index rs (speculative_sound rs p) with
  | ⟨i, ok⟩ => race_complete rs ok es start (start_inv rs) (cov i)

/-- PAR-9 `race-agrees-sound` (the other direction). -/
def race_agrees_sound (rs : Vec Bool n) (es : List (Event n))
    (set : IsSet (run rs start es).winner) : IsTrue (speculative rs) :=
  match isSet_just (run rs start es).winner set with
  | ⟨w, eq⟩ => speculative_complete rs (index_any rs w (race_sound rs es eq))

end Echidna.ParallelSoundness

#print axioms Echidna.ParallelSoundness.speculative_sound
#print axioms Echidna.ParallelSoundness.speculative_complete
#print axioms Echidna.ParallelSoundness.race_sound
#print axioms Echidna.ParallelSoundness.winner_stable
#print axioms Echidna.ParallelSoundness.preempted_inert
#print axioms Echidna.ParallelSoundness.cancel_after_win
#print axioms Echidna.ParallelSoundness.race_complete
#print axioms Echidna.ParallelSoundness.winner_is_first
#print axioms Echidna.ParallelSoundness.race_agrees
#print axioms Echidna.ParallelSoundness.race_agrees_sound
