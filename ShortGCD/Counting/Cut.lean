module

public import ShortGCD.Counting.Spacing
public import ShortGCD.Counting.Backward
public import ShortGCD.Counting.Forward

@[expose] public section

/-! # A cut of arbitrary width

Any finite list of affine rows taking prescribed integer values
determines an affine row taking their gcd. For the history of a set
of vertices we use one reference cell and one side bit per vertex.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

variable {α : Type} {k X : ℕ} {x y : Point}

lemma combine_eval {r s : Row} {u v : ℕ} (h : r.atPoint x = u) (h' : s.atPoint x = v) :
    (combine r s u v).row.atPoint x = (Nat.gcd u v : ℕ) := by
  dsimp only [combine, Row.atPoint]
  rw [Nat.gcd_eq_gcd_ab, ← h, ← h']
  unfold Row.atPoint
  ring

lemma exists_row (S : Finset α) (f : α → Row) (w : α → ℕ) :
    ∃ r : Row, ∀ x, (∀ v ∈ S, (f v).atPoint x = w v) → r.atPoint x = S.gcd w := by
  induction S using Finset.induction_on with
  | empty => exact ⟨(0,0), fun _ _ => by simp [Row.atPoint]⟩
  | @insert i t _ ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨(combine (f i) r (w i) (t.gcd w)).row, fun x h => ?_⟩
    rw [gcd_insert]
    exact combine_eval (h i (mem_insert_self ..)) (hr x fun v hv => h v (mem_insert_of_mem hv))

noncomputable def combineSet (S : Finset α) (f : α → Row) (w : α → ℕ) : Constraint :=
  ⟨(exists_row S f w).choose, S.gcd w⟩

namespace Graph

variable {g : Graph k} {G : Finset Point} {u v : Vertex k} {S : Finset (Vertex k)}

def Anchor (g : Graph k) (G : Finset Point) (x : Point) (u : Vertex k) (S : Finset (Vertex k)) :=
  ∀ v ∈ S, ((g.term u).cell G x).card ≤ ((g.term v).cell G x).card

/-- No membership condition on u is needed. -/
lemma exists_anchor (g : Graph k) (G : Finset Point) (x : Point)
    {S : Finset (Vertex k)} (h : S.Nonempty) : ∃ u ∈ S, g.Anchor G x u S :=
  exists_min_image S (fun v => ((g.term v).cell G x).card) h

noncomputable def bits (g : Graph k) (G : Finset Point) (u : Vertex k) (x : Point) :
    Vertex k → Fin 2 := fun v =>
  ⟨side ((g.term u).cell G x) ((g.term v).cell G x), Nat.lt_succ_of_le (side_le ..)⟩

lemma decode_cut (hG : ∀ x ∈ G, Box X x) (hx : x ∈ G) (hy : y ∈ G)
    (hs : g.Strict x) (ht : g.Strict y) (ha : g.Anchor G x u S) (hb : g.Anchor G y u S)
    (he : (g.term u).hist x = (g.term u).hist y) (hd : g.bits G u x = g.bits G u y) :
    ∀ v ∈ S, (g.term v).hist x = (g.term v).hist y := by
  intro v hv
  exact other (Expr.cell_intervals hG (hs _)) hx hy (Expr.cell_intervals hG (hs _))
    (Expr.cell_intervals hG (ht _)) (hs _) (ht _) (hs _) (ht _) (ha v hv) (hb v hv)
    he (congrArg Fin.val (congrFun hd v))

def rows (g : Graph k) (S : Finset (Vertex k)) (x : Point) (v : Vertex k) :=
  if v ∈ S then (g.term v).row x else (0,0)

def values (g : Graph k) (S : Finset (Vertex k)) (x : Point) (v : Vertex k) :=
  if v ∈ S then g.val x v else 0

noncomputable def condense (g : Graph k) (S : Finset (Vertex k)) (x : Point) : Constraint :=
  combineSet S (g.rows S x) (g.values S x)

lemma condense_holds (h : S.Nonempty) (hx : Box X x) (hs : g.Strict x)
    (hg : S.gcd (g.val x) ≤ 2) : (g.condense S x).holds x := by
  have hz : S.gcd (g.values S x) = S.gcd (g.val x) := by
    exact gcd_congr rfl fun v hv => by simp [values, hv]
  have hp : 0 < S.gcd (g.val x) := by
    obtain ⟨v,hv⟩ := h
    exact Nat.pos_of_ne_zero fun he =>
      (Expr.pos hx (hs v)).ne' ((gcd_eq_zero_iff.1 he) v hv)
  refine ⟨hp.trans_eq hz.symm, hz.trans_le hg, ?_⟩
  refine (exists_row S (g.rows S x) (g.values S x)).choose_spec x fun v hv => ?_
  simp only [rows, values, hv, ↓reduceIte, val, Expr.eval_row]

lemma condense_eq (hf : ∀ v ∈ S, (g.term v).hist x = (g.term v).hist y)
    (hb : ∀ v ∈ S, g.val x v = g.val y v) : g.condense S x = g.condense S y := by
  have hr : g.rows S x = g.rows S y := by
    funext v
    by_cases h : v ∈ S
    · simp [rows, h, Expr.row_eq (hf _ h)]
    · simp [rows, h]
  have hv : g.values S x = g.values S y := by
    funext v
    by_cases h : v ∈ S
    · simp [values, h, hb _ h]
    · simp [values, h]
  unfold condense
  rw [hr,hv]

end Graph
end ShortGCD.Counting
