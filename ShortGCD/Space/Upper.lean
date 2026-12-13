module

public import ShortGCD.Space.Depth

@[expose] public section

/-! # Generation with reloading of the two inputs

Two free slots suffice to reconstruct any data pair along any
specified path. Save the left child's result while building the
right child, then overwrite a child with the return value.
The choice of moves here may depend on the whole input.
-/

namespace ShortGCD.Space

open Finset TotalGuess

variable {B k a b x y : ℕ} {P : Finset ℕ}

def Pair (B k a b x y : ℕ) : Prop :=
  ∀ P, Live B k a b P → P.card+2 ≤ k → Live B k a b (insert x (insert y P))

lemma pair_card (x y : ℕ) (P : Finset ℕ) : (insert x (insert y P)).card ≤ P.card + 2 := by
  have := card_insert_le y P
  have := card_insert_le x (insert y P)
  omega

lemma Pair.start (B k a b : ℕ) : Pair B k a b a b := by
  intro P hp hk
  exact (hp.add .second (by omega)).add .first (by have := card_insert_le b P; omega)

lemma Pair.child {z : ℕ} (h : Pair B k a b x y) (hz : z = x ∨ z = y) :
    Pair B k a b z (x%y) := by
  intro P hp hk
  have hu := h P hp hk
  have hx : x ∈ insert x (insert y P) := mem_insert_self ..
  have hy : y ∈ insert x (insert y P) := mem_insert_of_mem (mem_insert_self ..)
  refine hu.step (.mod hx hy) ?_ ((pair_card ..).trans hk)
  intro i hi
  simp at hi ⊢
  rcases hz with rfl|rfl <;> tauto

lemma merge {u v : ℕ} (h : Live B k a b (insert u (insert v P))) (hk : P.card < k) :
    Live B k a b (insert (u%v) P) := by
  refine h.step (.mod (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)))
    (insert_subset_insert _ ?_) ((card_insert_le ..).trans hk)
  exact (subset_insert ..).trans (subset_insert ..)

theorem generate (n : ℕ) (h : Pair B k a b x y) (hp : Live B k a b P)
    (hk : P.card+n+2 ≤ k) : Live B k a b (insert (combine n x y) P) := by
  induction n generalizing x y P with
  | zero =>
    rw [combine]
    exact merge (h P hp hk) (by omega)
  | succ n ih =>
    have hl := ih (h.child (.inl rfl)) hp (by omega)
    have hr := ih (h.child (.inr rfl)) hl (by
      have := card_insert_le (combine n x (x%y)) P
      omega)
    rw [insert_comm] at hr
    rw [combine]
    exact merge hr (by omega)

lemma clock_count (u v : ℕ) : clock u v = divisions u v / 2 := by
  rw [clock]
  rcases v.eq_zero_or_pos with rfl|hv
  · rw [dite_eq_left (.inl rfl),divisions_zero]
  rw [divisions_step _ hv.ne']
  rcases (u%v).eq_zero_or_pos with hz|hp
  · rw [dite_eq_left (.inr hz),hz,divisions_zero]
  rw [dite_eq_right (show ¬(v=0 ∨ u%v=0) by omega),divisions_step _ hp.ne',
    clock_count (u%v) (v%(u%v))]
  omega
termination_by v
decreasing_by exact (Nat.mod_lt _ hp).trans (Nat.mod_lt _ hv)

lemma input_count (a b : ℕ) (hb : 0 < b) (hr : 0 < a%b) :
    clock (a%b) (b%(a%b)) + 2 = divisions a b / 2 + 1 := by
  rw [clock_count,divisions_step a hb.ne',divisions_step b hr.ne']
  omega

/-- Sufficiency at every division count, including exact division. -/
theorem sufficient (B a b : ℕ) (hb : 0 < b) (hk : divisions a b / 2 + 1 ≤ k) :
    Live B k a b {separate a b} := by
  rcases (a%b).eq_zero_or_pos with he|he
  · have ht : clock 0 b = 0 := by rw [clock,dite_eq_left (.inr (Nat.zero_mod _))]
    rw [separate,value,he,Nat.mod_zero,ht,combine,he]
    exact Live.empty.add (.small (by omega)) (by simp; omega)
  unfold separate value
  exact generate _ (Pair.start B k a b) Live.empty (by
    rw [card_empty,zero_add,input_count a b hb he]
    exact hk)

end ShortGCD.Space
