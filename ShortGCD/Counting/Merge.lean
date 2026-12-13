module

public import ShortGCD.Counting.History

@[expose] public section

/-! # Recovering a pair of operand histories

It suffices to encode the smaller parent cell, with one bit for the
choice and one bit for which endpoint belongs to the other cell.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

noncomputable def side (S T : Finset Point) : ℕ :=
  if left S ∈ T then 0 else 1

lemma side_le (S T : Finset Point) : side S T ≤ 1 := by unfold side; split <;> decide

variable {G : Finset Point} {X : ℕ} {x y : Point} {u v : Expr}

/-- Having identified the smaller parent, recover the other history
by its common endpoint. -/
lemma other (hS : Intervals G (u.cell G x)) (hx : x ∈ G) (hy : y ∈ G)
    (hTx : Intervals G (v.cell G x)) (hTy : Intervals G (v.cell G y))
    (hux : u.Strict x) (huy : u.Strict y) (hvx : v.Strict x) (hvy : v.Strict y)
    (hsx : (u.cell G x).card ≤ (v.cell G x).card) (hsy : (u.cell G y).card ≤ (v.cell G y).card)
    (he : u.hist x = u.hist y)
    (hs : side (u.cell G x) (v.cell G x) = side (u.cell G y) (v.cell G y)) :
    v.hist x = v.hist y := by
  have h1 := endpoint hS hTx (Expr.self hx hux) (Expr.self hx hvx) hsx
  have h2 := endpoint (Expr.cell_eq (G := G) he ▸ hS) hTy (Expr.self hy huy) (Expr.self hy hvy) hsy
  rw [← Expr.cell_eq he] at hs h2
  unfold side at hs
  by_cases h : left (u.cell G x) ∈ v.cell G x <;>
    by_cases k : left (u.cell G x) ∈ v.cell G y <;>
    simp only [h, k, ↓reduceIte] at hs
  · exact Expr.shared h k
  · contradiction
  · contradiction
  · exact Expr.shared (h1.resolve_left h) (h2.resolve_left k)

noncomputable def smaller {α : Type} (S T : Finset Point) (a b : α) :=
  if S.card ≤ T.card then a else b

noncomputable def tag (S T : Finset Point) : ℕ :=
  smaller S T (side S T) (2 + side T S)

lemma tag_lt (S T : Finset Point) : tag S T < 4 := by
  have := side_le S T
  have := side_le T S
  unfold tag smaller
  split <;> omega

def Determines {α : Type} (G : Finset Point) (u : Expr) (a : Point → α) :=
  ∀ x ∈ G, ∀ y ∈ G, u.Strict x → u.Strict y → a x = a y → u.hist x = u.hist y

theorem join_determines {α : Type} {a b : Point → α} (hG : ∀ z ∈ G, Box X z)
    (ha : Determines G u a) (hb : Determines G v b) (hx : x ∈ G) (hy : y ∈ G)
    (hux : u.Strict x) (huy : u.Strict y) (hvx : v.Strict x) (hvy : v.Strict y)
    (ht : tag (u.cell G x) (v.cell G x) = tag (u.cell G y) (v.cell G y))
    (he : smaller (u.cell G x) (v.cell G x) (a x) (b x) =
      smaller (u.cell G y) (v.cell G y) (a y) (b y)) :
    u.hist x = u.hist y ∧ v.hist x = v.hist y := by
  have h1 := Expr.cell_intervals hG hux
  have h2 := Expr.cell_intervals hG huy
  have h3 := Expr.cell_intervals hG hvx
  have h4 := Expr.cell_intervals hG hvy
  have sx := side_le (u.cell G x) (v.cell G x)
  have sy := side_le (u.cell G y) (v.cell G y)
  unfold tag smaller at ht
  unfold smaller at he
  by_cases h : (u.cell G x).card ≤ (v.cell G x).card <;>
    by_cases k : (u.cell G y).card ≤ (v.cell G y).card <;>
    simp only [h, k, ↓reduceIte] at ht he
  · have hu := ha x hx y hy hux huy he
    exact ⟨hu, other h1 hx hy h3 h4 hux huy hvx hvy h k hu ht⟩
  · omega
  · omega
  · have hv := hb x hx y hy hvx hvy he
    exact ⟨other h3 hx hy h1 h2 hvx hvy hux huy (le_of_not_ge h) (le_of_not_ge k) hv
      (Nat.add_left_cancel ht), hv⟩

end ShortGCD.Counting
