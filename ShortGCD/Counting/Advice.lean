module

public import ShortGCD.Counting.Backward

@[expose] public section

/-! # Extending a backward guide at the last use of an operand

A call with both operands still known costs nothing. With the dividend
alone known we can choose the better of the two ranks. With the divisor
alone known we need the quotient. Otherwise we supply the divisor too.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

namespace Graph

variable {k X : ℕ} {g : Graph k} {x : Point} {d : Guide k}
  {v r : Vertex k} {i : Fin k} {S : Finset (Vertex k)}

noncomputable def bill (g : Graph k) (x : Point) (d : Guide k) (i : Fin k) :=
  (1 + g.first d x i) * (1 + g.second d x i)

lemma price_eq (hx : Box X x) (hs : g.Strict x) (d : Guide k) :
    g.price d x = (∏ v ∈ d.1, g.val x v) * ∏ i, g.bill x d i := by
  rw [price, data, weight_append, weight_append]
  unfold weight Modulus.Transfer.qProd
  rw [← prod_mul_distrib]
  congr 1
  trans ∏ v, if v ∈ d.1 then g.val x v else 1
  swap
  · rw [← prod_filter, filter_mem_eq_inter, univ_inter]
  refine prod_congr rfl fun v _ => ?_
  have hp : 0 < g.val x v := Expr.pos hx (hs v)
  simp only [supplied]
  split <;> omega

/-- Add one more equation, and supply its divisor if required. -/
def extend (g : Graph k) (d : Guide k) (i : Fin k) (m : Fin 4) (s : Prop) [Decidable s] :
    Guide k :=
  (if s then insert (g.rhs i) d.1 else d.1, Function.update d.2 i m)

lemma Known.extend {m : Fin 4} {s : Prop} [Decidable s] (h : g.Known d r v) (hi : d.2 i = 0) :
    g.Known (g.extend d i m s) r v := by
  induction h with
  | start => exact .start
  | given v hv =>
    apply Known.given
    simp only [Graph.extend]
    split
    · exact mem_insert_of_mem hv
    · exact hv
  | forward j _ _ hl hr => exact .forward j hl hr
  | dividend j hj _ _ hr hz =>
    have hne : j ≠ i := by intro he; subst j; omega
    exact .dividend j (by simp [Graph.extend,hne,hj]) hr hz
  | divisor j hj _ _ hl hz =>
    have hne : j ≠ i := by intro he; subst j; omega
    exact .divisor j (by simpa [Graph.extend,hne] using hj) hl hz

lemma extra (hx : Box X x) (hs : g.Strict x) (i : Fin k) (d : Guide k)
    (m : Fin 4) (s : Prop) [Decidable s] :
    g.price (g.extend d i m s) x ≤ g.price d x *
      ((if s then g.val x (g.rhs i) else 1) * g.bill x (g.extend d i m s) i) := by
  let e := g.extend d i m s
  have ha : (∏ v ∈ e.1, g.val x v) ≤
      (∏ v ∈ d.1, g.val x v) * (if s then g.val x (g.rhs i) else 1) := by
    by_cases h : s
    · by_cases hv : g.rhs i ∈ d.1
      · simp only [e, extend, h, ↓reduceIte, insert_eq_of_mem hv]
        exact Nat.le_mul_of_pos_right _ (Expr.pos hx (hs _))
      · simp [e, extend, h, prod_insert hv, mul_comm]
    · simp [e, extend, h]
  have hb : (∏ j, g.bill x e j) ≤ (∏ j, g.bill x d j) * g.bill x e i := by
    rw [← prod_erase_mul _ _ (mem_univ i)]
    apply Nat.mul_le_mul_right
    apply le_trans (b := ∏ j ∈ univ.erase i, g.bill x d j)
    · exact le_of_eq (prod_congr rfl fun j hj => by
        have hji := (mem_erase.1 hj).1
        simp [bill, first, second, e, extend, hji])
    · rw [← prod_erase_mul univ (g.bill x d) (mem_univ i)]
      exact Nat.le_mul_of_pos_right _ (by unfold bill; positivity)
  rw [price_eq hx hs, price_eq hx hs]
  exact (Nat.mul_le_mul ha hb).trans_eq (by dsimp only [e]; ring)

noncomputable def localFee (g : Graph k) (x : Point) (i : Fin k) :=
  (1 + Divisor.scale (g.val x (g.rhs i)) (g.val x (g.out i))) *
  (1 + Divisor.place (g.val x (g.lhs i)) (g.val x (g.rhs i)) (g.val x (g.out i)) true)

noncomputable def globalFee (g : Graph k) (x : Point) (i : Fin k) :=
  1 + Divisor.place (g.val x (g.lhs i)) (g.val x (g.rhs i)) (g.val x (g.out i)) false

noncomputable def mode (g : Graph k) (x : Point) (S : Finset (Vertex k)) (i : Fin k) : Fin 4 :=
  if g.lhs i ∈ S then
    if g.rhs i ∈ S then 0 else if g.globalFee x i ≤ g.localFee x i then 2 else 3
  else 1

noncomputable def update (g : Graph k) (x : Point) (d : Guide k) (S : Finset (Vertex k))
    (i : Fin k) :=
  g.extend d i (g.mode x S i) (g.lhs i ∉ S ∧ g.rhs i ∉ S)

noncomputable def rankFee (g : Graph k) (x : Point) (S : Finset (Vertex k)) (i : Fin k) :=
  if g.lhs i ∈ S ∧ g.rhs i ∉ S then min (g.globalFee x i) (g.localFee x i) else 1

noncomputable def payment (g : Graph k) (x : Point) (S : Finset (Vertex k)) (i : Fin k) :=
  if g.lhs i ∈ S then g.rankFee x S i
  else (if g.rhs i ∈ S then 1 else g.val x (g.rhs i)) * (g.val x (g.lhs i) / g.val x (g.rhs i))

theorem price_update (hx : Box X x) (hs : g.Strict x)
    (d : Guide k) (S : Finset (Vertex k)) (i : Fin k) :
    g.price (g.update x d S i) x ≤ g.price d x * g.payment x S i := by
  apply (extra hx hs _ _ _ _).trans_eq
  congr 1
  by_cases hl : g.lhs i ∈ S
  · by_cases hr : g.rhs i ∈ S
    · simp [bill, first, second, extend, mode, payment, rankFee, hl, hr, Divisor.band]
    by_cases he : g.globalFee x i ≤ g.localFee x i
    · simp [bill, first, second, extend, mode, payment, rankFee, hl, hr, he, Divisor.band]
      rfl
    · simp [bill, first, second, extend, mode, payment, rankFee, hl, hr, he,
        min_eq_right (le_of_not_ge he), Divisor.band]
      rfl
  · obtain ⟨hy, hyx⟩ := inputs hs i
    have hq := Nat.div_pos hyx.le hy
    have he : 1 + (g.val x (g.lhs i) / g.val x (g.rhs i) - 1) =
        g.val x (g.lhs i) / g.val x (g.rhs i) := by omega
    by_cases hr : g.rhs i ∈ S <;>
      simp [bill, first, second, extend, mode, payment, hl, hr, he]

def expand (g : Graph k) (S : Finset (Vertex k)) (i : Fin k) :=
  insert (g.lhs i) (insert (g.rhs i) (S.erase (g.out i)))

lemma known_update (h : ∀ v ∈ S, g.Known d r v) (hz : g.out i ∈ S)
    (hi : d.2 i = 0) (x : Point) :
    ∀ v ∈ g.expand S i, g.Known (g.update x d S i) r v := by
  have h' : ∀ v ∈ S, g.Known (g.update x d S i) r v :=
    fun v hv => (h v hv).extend hi
  have hu : g.Known (g.update x d S i) r (g.rhs i) := by
    by_cases hr : g.rhs i ∈ S
    · exact h' _ hr
    by_cases hl : g.lhs i ∈ S
    · refine .divisor i ?_ (h' _ hl) (h' _ hz)
      simp [update, extend, mode, hl, hr]
      exact le_or_gt ..
    exact .given _ (by simp [update, extend, hl, hr])
  have hv : g.Known (g.update x d S i) r (g.lhs i) := by
    by_cases hl : g.lhs i ∈ S
    · exact h' _ hl
    exact .dividend i (by simp [update, extend, mode, hl]) hu (h' _ hz)
  intro v hh
  simp only [expand, mem_insert, mem_erase] at hh
  rcases hh with rfl|rfl|⟨_,hh⟩
  · exact hv
  · exact hu
  · exact h' _ hh

end Graph
end ShortGCD.Counting
