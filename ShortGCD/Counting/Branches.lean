module

public import ShortGCD.Counting.History
public import ShortGCD.Counting.Rank

@[expose] public section

/-! # Charging the next quotient

Among the points in the intersection of the two parent histories,
retain those making a productive call. Rank their quotients by frequency.
One parity bit allows the cheaper of the quotient and the rank.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

namespace Expr

def quo (u v : Expr) (x : Point) := u.val x / v.val x

noncomputable def branch (G : Finset Point) (u v : Expr) (x : Point) :=
  (u.cell G x ∩ v.cell G x).filter (fun y => (rem u v).Strict y)

noncomputable def order (G : Finset Point) (u v : Expr) (x : Point) :=
  Rank.position (branch G u v x) (quo u v) (quo u v x)

noncomputable def charge (G : Finset Point) (u v : Expr) (x : Point) :=
  min (quo u v x) (1 + order G u v x)

noncomputable def digit (G : Finset Point) (u v : Expr) (x : Point) :=
  Rank.pick (quo u v x) (order G u v x)

variable {u v : Expr} {x y : Point} {G : Finset Point}

lemma quo_pos (h : (rem u v).Strict x) : 0 < quo u v x :=
  Nat.div_pos h.2.2.2.1.le h.2.2.1

lemma branch_mem (hx : x ∈ G) (h : (rem u v).Strict x) : x ∈ branch G u v x :=
  mem_filter.2 ⟨mem_inter.2 ⟨self hx h.1, self hx h.2.1⟩, h⟩

lemma digit_cost (h : (rem u v).Strict x) :
    1 + digit G u v x ≤ 2 * charge G u v x := Rank.price (quo_pos h)

lemma decode_digit (hx : x ∈ G) (hy : y ∈ G) (h : (rem u v).Strict x) (k : (rem u v).Strict y)
    (hu : u.hist x = u.hist y) (hv : v.hist x = v.hist y) (hd : digit G u v x = digit G u v y) :
    (rem u v).hist x = (rem u v).hist y := by
  have he : quo u v x = quo u v y := by
    rcases Rank.decode (quo_pos h) (quo_pos k) hd with e|e
    · exact e
    have hbr : branch G u v x = branch G u v y := by
      unfold branch
      rw [cell_eq hu, cell_eq hv]
    unfold order Rank.position at e
    rw [hbr] at e
    exact Rank.index_inj (mem_image_of_mem _ (hbr ▸ branch_mem hx h))
      (mem_image_of_mem _ (branch_mem hy k)) e
  unfold quo at he
  simp only [hist, hu, hv, he]

lemma charge_le_quotient : charge G u v x ≤ quo u v x := min_le_left _ _

lemma charge_le_count (hx : x ∈ G) (h : (rem u v).Strict x) :
    charge G u v x ≤ ((branch G u v x).image (quo u v)).card := by
  refine le_trans (min_le_right _ _) ?_
  rw [add_comm]
  exact Rank.index_lt_card (mem_image_of_mem _ (branch_mem hx h))

lemma charge_le_frequency (hx : x ∈ G) (h : (rem u v).Strict x) :
    charge G u v x * ((rem u v).cell G x).card ≤ (u.cell G x ∩ v.cell G x).card := by
  have he : (rem u v).cell G x =
      (branch G u v x).filter (fun z => quo u v z = quo u v x) := by
    ext z
    rw [mem_filter, branch, mem_filter, mem_inter]
    simp only [mem_cell, quo, Strict, hist, Hist.call.injEq]
    tauto
  rw [he]
  refine le_trans (Nat.mul_le_mul_right _ (min_le_right _ _)) ?_
  exact (Rank.frequency (mem_image_of_mem _ (branch_mem hx h))).trans
    (card_le_card (filter_subset _ _))

end Expr
end ShortGCD.Counting
