module

public import ShortGCD.Choice.Orbit

@[expose] public section

/-! # Deterministic calls on an unknown marked address

The control may inspect all registers and branch on all answers
in one step. It may save the entire store across a recursive call,
receive a new store and an exit label, and use values from either
store in the continuation. Addresses cannot be compared with one
another or inspected except for the mark.
-/

namespace ShortGCD.Choice

abbrev Oracle := Word → Option Bool

def mark (w : Word) (b : Bool) : Oracle := fun x => if x = w then some b else none

variable {α ι β : Type}

abbrev Resume (α ι β : Type) := β → α × (ι → Atom (ι ⊕ ι))

inductive Command (α ι β : Type) where
  | halt : β → Command α ι β
  | jump : α → Block ι → Command α ι β
  | call : α → Block ι → Resume α ι β → Command α ι β

structure Machine (α ι β : Type) where
  act : α → (ι → Option Bool) → Command α ι β

namespace Machine

variable (p : Machine α ι β)

def blind (a : α) := p.act a (fun _ => none)

def read (o : Oracle) (a : α) (r : Store ι) := p.act a (fun i => o (r i))

def resume (h : Resume α ι β) (b : β) (r s : Store ι) :=
  applyBlock (h b).2 (Sum.elim r s)

/-- Big-step evaluation with a positive cost for every instruction.
A call costs one plus the sum of the two child costs. -/
inductive Run (o : Oracle) : α → Store ι → β → Store ι → ℕ → Prop
  | halt {a : α} {r : Store ι} {b : β} :
    p.read o a r = .halt b → Run o a r b r 1
  | jump {a a' : α} {r s : Store ι} {b : β} {m : ℕ} {t : Block ι} :
    p.read o a r = .jump a' t → Run o a' (applyBlock t r) b s m →
    Run o a r b s (m+1)
  | call {a a' : α} {r s q : Store ι} {b d : β} {m n : ℕ} {t : Block ι} {h : Resume α ι β} :
    p.read o a r = .call a' t h → Run o a' (applyBlock t r) d q m →
    Run o (h d).1 (resume h d r q) b s n → Run o a r b s (m+n+1)

variable {p} {o : Oracle} {a a' : α} {r s q : Store ι} {b d : β}
    {m n : ℕ} {t : Block ι} {h : Resume α ι β}

lemma Run.jump_inv (u : p.Run o a r b s m) (he : p.read o a r = .jump a' t) :
    ∃ j < m, p.Run o a' (applyBlock t r) b s j := by
  cases u with
  | halt e => rw [e] at he; contradiction
  | jump e hy =>
    rw [e] at he
    cases he
    exact ⟨_,Nat.lt_succ_self _,hy⟩
  | call e => rw [e] at he; contradiction

lemma Run.call_inv (u : p.Run o a r b s m) (he : p.read o a r = .call a' t h) :
    ∃ d q j k, j < m ∧ k < m ∧ p.Run o a' (applyBlock t r) d q j ∧
      p.Run o (h d).1 (resume h d r q) b s k := by
  cases u with
  | halt e => rw [e] at he; contradiction
  | jump e => rw [e] at he; contradiction
  | call e hy hz =>
    rw [e] at he
    cases he
    exact ⟨_,_,_,_,by omega,by omega,hy,hz⟩

lemma Run.unique (u : p.Run o a r b s m) (v : p.Run o a r d q n) : b = d ∧ s = q := by
  induction u generalizing d q n with
  | halt e =>
    cases v with
    | halt e' => rw [e] at e'; cases e'; exact ⟨rfl,rfl⟩
    | jump e' => rw [e] at e'; contradiction
    | call e' => rw [e] at e'; contradiction
  | jump e _ ih =>
    obtain ⟨_,_,hr⟩ := v.jump_inv e
    exact ih hr
  | call e _ _ ih ih' =>
    obtain ⟨_,_,_,_,_,_,hr,hs⟩ := v.call_inv e
    obtain ⟨rfl,rfl⟩ := ih hr
    exact ih' hs

end Machine

open Finset

/-- No address in a finite list of probes returns a mark. -/
def Blank (o : Oracle) (E : Finset (Atom ι)) (r : Store ι) : Prop :=
  ∀ e ∈ E, o (e.eval r) = none

variable {o : Oracle} {E F : Finset (Atom ι)} {r : Store ι}

theorem blank_of_miss {w : Word} (h : w ∉ addresses E r) (b : Bool) : Blank (mark w b) E r := by
  intro e he
  exact ite_eq_right (fun he' => h ⟨e,he,he'.symm⟩)

variable [Fintype ι] [DecidableEq ι]

def inputs (ι : Type) [Fintype ι] [DecidableEq ι] : Finset (Atom ι) := univ.image Atom.var

lemma Blank.read {p : Machine α ι β} {a : α} (h : Blank o (inputs ι) r) :
    p.read o a r = p.blind a := by
  have he (i : ι) : o (r i) = none := h (Atom.var i) (mem_image_of_mem _ (mem_univ i))
  exact congrArg (p.act a) (funext he)

omit [Fintype ι] in
lemma Blank.split (h : Blank o (E ∪ F) r) : Blank o E r ∧ Blank o F r :=
  ⟨fun e he => h e (mem_union_left _ he),fun e he => h e (mem_union_right _ he)⟩

def pull (s : Block ι) (E : Finset (Atom ι)) := E.image fun e => e.sub s

omit [Fintype ι] in
lemma Blank.pull {s : Block ι} (h : Blank o (Choice.pull s E) r) :
    Blank o E (applyBlock s r) := by
  intro e he
  have he' := h (e.sub s) (mem_image_of_mem (fun e => e.sub s) he)
  rw [Atom.sub_eval] at he'
  exact he'

end ShortGCD.Choice
