module

public import ShortGCD.TC.Families
public import ShortGCD.Bezout.Choice

@[expose] public section

/-! # Selecting all the entries of a first minimizer
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

open TC

variable {X α : Type} {A : Context X} {d : ℕ}
  {P : X → Prop} {Q : α → X → Prop} {f g : X → ℕ}

def mark (P : Prop) : ℕ := if P then 1 else 0

lemma mark_le (p : Prop) : mark p ≤ 1 := by unfold mark; split <;> decide

lemma mark_not (p : Prop) : mark (¬ p) = 1-mark p := by by_cases hp : p <;> simp [mark,hp]

theorem negate (h : Tiny A d (fun x => mark (P x))) : Tiny A d (fun x => mark (¬P x)) := by
  simp_rw [mark_not]
  exact h.map (fun x => 1-x)

theorem compare_word (hf : Word A d f) (hg : Word A d g) :
    Tiny A (d+30) (fun x => mark (f x ≤ g x)) := by
  have he (x) : mark (f x ≤ g x) = if f x ≤ g x then 1 else 0 := by
    by_cases h : f x ≤ g x <;> simp [mark,h]
  simp_rw [he]
  exact hf.le hg

variable [Fintype α]

theorem every (h : ∀ i, Tiny A d (fun x => mark (Q i x))) (hc : Fintype.card α ≤ A.cap d) :
    Tiny A (d+1) (fun x => mark (∀ i, Q i x)) := by
  have he (x : X) : (∀ i, Q i x) ↔ (∑ i, mark (¬ Q i x)) = 0 := by
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp [mark]
  simp_rw [he]
  exact (Tiny.sum (fun i => negate (h i)) hc
    (fun i x => (mark_le _).trans (le_trans (by decide) (A.room _)))).map (fun v => mark (v = 0))

variable [Nonempty α] [LinearOrder α] {score value : X → α → ℕ}

lemma wins (f : α → ℕ) (i : α) :
    first f = i ↔ ∀ j, if j < i then ¬ (f j ≤ f i) else f i ≤ f j := by
  rw [first_iff]
  constructor
  · rintro ⟨hm,ht⟩ j
    split
    · exact (ht j ‹_›).not_ge
    exact hm j
  intro h
  constructor
  · intro j
    specialize h j
    split at h
    · exact (lt_of_not_ge h).le
    exact h
  intro j hj
  simpa [hj] using h j

theorem winning (hf : ∀ i, Word A d (fun x => score x i)) (hc : Fintype.card α ≤ A.cap d)
    (i : α) : Tiny A (d+31) (fun x => mark (first (score x) = i)) := by
  simp_rw [wins]
  apply every _ (hc.trans (A.mono (by omega)))
  intro j
  by_cases h : j < i
  · simp only [h,ite_true]
    exact negate (compare_word (hf j) (hf i))
  simp only [h,ite_false]
  exact compare_word (hf i) (hf j)

theorem retrieve (hf : ∀ i, Word A d (fun x => score x i))
    (hv : ∀ i, Word A d (fun x => value x i)) (hc : Fintype.card α ≤ A.cap d) :
    Word A (d+43) (fun x => value x (first (score x))) := by
  have he (x : X) : value x (first (score x)) =
      ∑ i, mark (first (score x) = i) * value x i := by
    simp [mark,ite_mul]
  simp_rw [he]
  exact Word.sum (fun i => ((hv i).up 31).mask (winning hf hc i)
    (fun _ => mark_le _)) (hc.trans (A.mono (by omega)))

end ShortGCD.Bezout
