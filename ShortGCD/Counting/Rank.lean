module

public import Mathlib

@[expose] public section

/-! # Ranks within a finite partition

Each point has a natural label. Order the nonempty fibers by decreasing
size, breaking ties by increasing label. The rank is then bounded both
by the number of fibers and by the inverse frequency of its own fiber.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

namespace Rank

def ahead (size : ℕ → ℕ) (p q : ℕ) : Prop :=
  size q < size p ∨ size q = size p ∧ p < q

noncomputable def index (s : Finset ℕ) (size : ℕ → ℕ) (q : ℕ) : ℕ :=
  (s.filter (fun p => ahead size p q)).card

variable {s : Finset ℕ} {p q : ℕ} {size : ℕ → ℕ}

lemma index_lt (hp : p ∈ s) (h : ahead size p q) : index s size p < index s size q := by
  refine card_lt_card ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨hr, h'⟩ := mem_filter.1 hr
    exact mem_filter.2 ⟨hr, by unfold ahead at *; omega⟩
  · intro hsub
    have := (mem_filter.1 (hsub (mem_filter.2 ⟨hp, h⟩))).2
    unfold ahead at this
    omega

lemma index_inj (hp : p ∈ s) (hq : q ∈ s) (he : index s size p = index s size q) : p = q := by
  have h1 : ¬ ahead size p q := fun h => (index_lt hp h).ne he
  have h2 : ¬ ahead size q p := fun h => (index_lt hq h).ne he.symm
  unfold ahead at *
  omega

lemma index_lt_card (hq : q ∈ s) : index s size q < s.card := by
  refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
  have := (mem_filter.1 (h hq)).2
  unfold ahead at this
  omega

variable {α : Type} {S : Finset α} {f : α → ℕ}

def sizeOf (S : Finset α) (f : α → ℕ) (p : ℕ) : ℕ :=
  (S.filter (fun z => f z = p)).card

noncomputable def position (S : Finset α) (f : α → ℕ) := index (S.image f) (sizeOf S f)

lemma frequency (hq : q ∈ S.image f) :
    (1 + position S f q) * sizeOf S f q ≤ S.card := by
  let g := sizeOf S f
  let T := (S.image f).filter fun p => ahead g p q
  have hqT : q ∉ T := by
    intro h
    have := (mem_filter.1 h).2
    unfold ahead at this
    omega
  have hcard : 1 + position S f q = (insert q T).card := by
    rw [card_insert_of_notMem hqT, add_comm]
    rfl
  have hsub : insert q T ⊆ S.image f := insert_subset hq (filter_subset _ _)
  have hsum : ∑ p ∈ S.image f, g p = S.card := by
    exact (card_eq_sum_card_image f S).symm
  rw [hcard]
  calc (insert q T).card * g q
      = ∑ _ ∈ insert q T, g q := by simp
    _ ≤ ∑ p ∈ insert q T, g p := by
      refine sum_le_sum fun p hp => ?_
      rcases mem_insert.1 hp with rfl | hp
      · exact le_rfl
      · have := (mem_filter.1 hp).2
        unfold ahead at this
        omega
    _ ≤ ∑ p ∈ S.image f, g p := sum_le_sum_of_subset hsub
    _ = _ := hsum

/-- Even labels store q−1. Odd labels store the zero-based rank. -/
def pick (q i : ℕ) : ℕ := min (2 * (q-1)) (2 * i + 1)

lemma price {q i : ℕ} (hq : 0 < q) :
    1 + pick q i ≤ 2 * min q (1 + i) := by unfold pick; omega

lemma decode {i j : ℕ} (hp : 0 < p) (hq : 0 < q) (he : pick p i = pick q j) :
    p = q ∨ i = j := by unfold pick at he; omega

end Rank
end ShortGCD.Counting
