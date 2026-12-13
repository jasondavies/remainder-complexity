module

public import ShortGCD.Parallel.Digits

@[expose] public section

/-! # Local threshold computations on polynomially many possible values
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

/-- The size bound is squared at each level. A fixed level costs polynomial size.
The first row consists of Boolean inputs. -/
structure Context (X : Type) where
  input : (X → ℕ) → Prop
  bit : ∀ f, input f → ∀ x, f x ≤ 1
  cap : ℕ → ℕ
  large : 32 ≤ cap 0
  grow : ∀ d, cap (d+1) = cap d * cap d

variable {X α : Type} {A : Context X} {d e k n m a b p : ℕ} {f g : X → ℕ}

theorem Context.room (A : Context X) (d : ℕ) : 32 ≤ A.cap d := by
  induction d with
  | zero => exact A.large
  | succ d ih => rw [A.grow]; nlinarith

theorem Context.pos (A : Context X) (d : ℕ) : 0 < A.cap d := by have := A.room d; omega

theorem Context.mono (A : Context X) : Monotone A.cap := by
  apply monotone_nat_of_le_succ
  intro d
  rw [A.grow]
  exact Nat.le_mul_of_pos_left _ (A.pos _)

theorem Context.double (A : Context X) (d : ℕ) : 2*A.cap d ≤ A.cap (d+1) := by
  rw [A.grow]
  exact Nat.mul_le_mul_right _ (le_trans (by decide) (A.room d))

/-- One node sums a lookup from each child and decodes the total. Only the
lookup values are bounded. A decoded value may be a large integer. -/
inductive Tiny (A : Context X) : ℕ → (X → ℕ) → Prop
  | const (d c : ℕ) : Tiny A d (fun _ => c)
  | leaf (d : ℕ) {u : X → ℕ} (h : A.input u) (out : ℕ → ℕ) : Tiny A d (fun x => out (u x))
  | node {ι : Type} [Fintype ι] {d : ℕ} {u : ι → X → ℕ}
      (hcard : Fintype.card ι ≤ A.cap d)
      (h : ∀ i, Tiny A d (u i)) (w : ι → ℕ → ℕ)
      (hw : ∀ i x, w i (u i x) ≤ A.cap d) (out : ℕ → ℕ) :
      Tiny A (d+1) (fun x => out (∑ i, w i (u i x)))

namespace Tiny

theorem map (h : Tiny A d f) (w : ℕ → ℕ) : Tiny A d (fun x => w (f x)) := by
  cases h with
  | const _ _ => exact const _ _
  | leaf _ h v => exact leaf _ h (w ∘ v)
  | node hc h u hu v => exact node hc h u hu (w ∘ v)

theorem up (h : Tiny A d f) (e : ℕ) : Tiny A (d+e) f := by
  induction h with
  | const _ _ => exact const _ _
  | leaf _ h v => exact leaf _ h v
  | @node ι _ d u hc _ w hw v ih =>
    rw [Nat.succ_add]
    have hl := A.mono (Nat.le_add_right d e)
    exact node (hc.trans hl) ih w (fun i x => (hw i x).trans hl) v

theorem raise (h : Tiny A d f) (he : d ≤ e) : Tiny A e f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  exact h.up _

theorem sum [Fintype α] {u : α → X → ℕ} (h : ∀ i, Tiny A d (u i))
    (hc : Fintype.card α ≤ A.cap d) (hw : ∀ i x, u i x ≤ A.cap d) :
    Tiny A (d+1) (fun x => ∑ i, u i x) :=
  node hc h (fun _ => id) hw id

theorem pair (h : Tiny A d f) (h' : Tiny A d g) (w : ℕ → ℕ → ℕ)
    (hf : ∀ x, f x < A.cap d) (hg : ∀ x, g x < A.cap d) :
    Tiny A (d+2) (fun x => w (f x) (g x)) := by
  let u : Bool → X → ℕ := fun t => if t then (fun x => A.cap d * g x) else f
  have hs : Tiny A (d+2) (fun x => ∑ i, u i x) := by
    apply sum
    · rintro (_|_)
      · exact h.up 1
      exact (h'.map (A.cap d * ·)).up 1
    · rw [Fintype.card_bool]
      exact le_trans (by decide) (A.room _)
    · rintro (_|_) x
      · exact (hf x).le.trans (A.mono (by omega))
      rw [A.grow]
      exact Nat.mul_le_mul_left _ (hg x).le
  have hh := hs.map (fun v => w (v % A.cap d) (v / A.cap d))
  have he (x) : (∑ i, u i x) = f x + A.cap d * g x := by
    simp [u,add_comm]
  simpa only [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf _),
    Nat.add_mul_div_left _ _ (A.pos _),Nat.div_eq_of_lt (hf _),zero_add] using hh

end Tiny

end ShortGCD.TC
