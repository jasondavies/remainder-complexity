module

public import Mathlib

@[expose] public section

/-! # Geometry of a grid of ratios

Points need not be reduced. Inputs with the same ratio remain together
throughout each quotient history.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

abbrev Point := ℕ × ℕ
abbrev Row := ℤ × ℤ

def Box (X : ℕ) (x : Point) : Prop :=
  2 < x.1 ∧ x.1 ≤ X ∧ 0 < x.2 ∧ x.2 < x.1

def ratio (x : Point) : ℚ := x.2 / (x.1 : ℚ)

def Intervals (G S : Finset Point) : Prop :=
  S ⊆ G ∧ ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ G, ratio x ≤ ratio y → ratio y ≤ ratio z → y ∈ S

namespace Row

def atPoint (u : Row) (x : Point) : ℤ := u.1 * x.1 + u.2 * x.2
def form (u : Row) (t : ℚ) : ℚ := u.1 + u.2 * t

def reduce (u v : Row) (q : ℕ) : Row :=
  (u.1 - q * v.1, u.2 - q * v.2)

lemma reduce_at (u v : Row) (q : ℕ) (x : Point) :
    (reduce u v q).atPoint x = u.atPoint x - q * v.atPoint x := by
  simp only [reduce, atPoint]
  ring

lemma scale (u : Row) {x : Point} (h : 0 < x.1) :
    (u.atPoint x : ℚ) = x.1 * u.form (ratio x) := by
  unfold ratio form atPoint
  push_cast
  have hp : 0 < (x.1 : ℚ) := by exact_mod_cast h
  field_simp

lemma pos_iff (u : Row) {x : Point} (h : 0 < x.1) :
    0 < u.atPoint x ↔ 0 < u.form (ratio x) := by
  have hp : 0 < (x.1 : ℚ) := by exact_mod_cast h
  rw [← Int.cast_pos (R := ℚ), scale u h, mul_pos_iff_of_pos_left hp]

lemma middle {x y z : Point} (hx : 0 < x.1) (hy : 0 < y.1) (hz : 0 < z.1)
    (hxy : ratio x ≤ ratio y) (hyz : ratio y ≤ ratio z) {u : Row}
    (h1 : 0 < u.atPoint x) (h2 : 0 < u.atPoint z) : 0 < u.atPoint y := by
  rw [pos_iff u hx] at h1
  rw [pos_iff u hz] at h2
  rw [pos_iff u hy]
  unfold form at *
  rcases le_total (0 : ℚ) u.2 with h|h
  · exact h1.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left hxy h) _)
  · exact h2.trans_le (add_le_add_right (mul_le_mul_of_nonpos_left hyz h) _)

end Row

variable {G S T : Finset Point} {x y : Point}

lemma inter_intervals (hS : Intervals G S) (hT : Intervals G T) : Intervals G (S ∩ T) := by
  refine ⟨inter_subset_left.trans hS.1, ?_⟩
  intro x hx z hz y hy h1 h2
  exact mem_inter.2 ⟨hS.2 x (mem_inter.1 hx).1 z (mem_inter.1 hz).1 y hy h1 h2,
    hT.2 x (mem_inter.1 hx).2 z (mem_inter.1 hz).2 y hy h1 h2⟩

/-- Choose the two extreme points by the ratio, with fixed choices among ties. -/
noncomputable def left (S : Finset Point) : Point :=
  if h : S.Nonempty then (exists_min_image S ratio h).choose else (0, 0)
noncomputable def right (S : Finset Point) : Point :=
  if h : S.Nonempty then (exists_max_image S ratio h).choose else (0, 0)

lemma endpoints (h : S.Nonempty) :
    (left S ∈ S ∧ ∀ z ∈ S, ratio (left S) ≤ ratio z) ∧
    (right S ∈ S ∧ ∀ z ∈ S, ratio z ≤ ratio (right S)) := by
  simp only [left, right, h, ↓reduceDIte]
  exact ⟨(exists_min_image S ratio h).choose_spec, (exists_max_image S ratio h).choose_spec⟩

/-- An intersecting interval at least as large must contain an endpoint.
This is the two-way choice needed to recover the other parent. -/
theorem endpoint (hS : Intervals G S) (hT : Intervals G T) (hx : x ∈ S) (ht : x ∈ T)
    (hle : S.card ≤ T.card) : left S ∈ T ∨ right S ∈ T := by
  obtain ⟨⟨hl, hL⟩, hr, hR⟩ := endpoints (show S.Nonempty from ⟨x, hx⟩)
  by_contra! hn
  have hsub : T ⊆ S := by
    intro y hy
    refine hS.2 _ hl _ hr y (hT.1 hy) ?_ ?_
    · exact le_of_not_gt fun h => hn.1 (hT.2 y hy x ht _ (hS.1 hl) h.le (hL x hx))
    · exact le_of_not_gt fun h => hn.2 (hT.2 x ht y hy _ (hS.1 hr) (hR x hx) h.le)
  exact hn.1 ((eq_of_subset_of_card_le hsub hle).symm ▸ hl)

end ShortGCD.Counting
