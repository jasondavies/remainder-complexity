module

public import ShortGCD.Packed.Selection

@[expose] public section

/-! # Parallel selection with a fixed tie rule
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

abbrev Label (k : ℕ) := WithBot (Fin k ×ₗ Bool)

variable {α : Type} [Fintype α] [Nonempty α]

def minima (f : α → ℕ) := univ.filter (fun i => ∀ j, f i ≤ f j)

lemma has_minimum (f : α → ℕ) : (minima f).Nonempty := by
  obtain ⟨i,hi,h⟩ := exists_min_image univ f univ_nonempty
  exact ⟨i,mem_filter.mpr ⟨hi,fun j => h j (mem_univ _)⟩⟩

variable [LinearOrder α]

def first (f : α → ℕ) := (minima f).min' (has_minimum f)

lemma first_le (f : α → ℕ) (j : α) : f (first f) ≤ f j :=
  (mem_filter.mp (min'_mem _ (has_minimum f))).2 j

/-- The choice can be made by simultaneous comparisons, even with ties. -/
theorem first_iff (f : α → ℕ) (i : α) :
    first f = i ↔ (∀ j, f i ≤ f j) ∧ (∀ j < i, f i < f j) := by
  constructor
  · rintro rfl
    refine ⟨first_le f,fun j hj => ?_⟩
    by_contra! he
    have hm : j ∈ minima f := mem_filter.mpr ⟨mem_univ _,fun k => he.trans (first_le f k)⟩
    exact hj.not_ge (min'_le _ _ hm)
  rintro ⟨hm,he⟩
  have hi : i ∈ minima f := mem_filter.mpr ⟨mem_univ _,hm⟩
  exact le_antisymm (min'_le _ _ hi) (le_of_not_gt fun h =>
    (he _ h).not_ge (first_le f i))

end ShortGCD.Bezout
