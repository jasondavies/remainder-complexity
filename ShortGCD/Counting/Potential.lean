module

public import ShortGCD.Counting.Advice

@[expose] public section

/-! # An accounting identity for last uses

Distinguish one exposed vertex. When that vertex is expanded,
distinguish its divisor in turn. The potential is the product
of exposed values divided by the distinguished value.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

namespace Graph

variable {k X : ℕ} {g : Graph k} {x : Point} {p : Vertex k} {i : Fin k}
  {S : Finset (Vertex k)}

def follow (g : Graph k) (p : Vertex k) (i : Fin k) :=
  if p = g.out i then g.rhs i else p

def charged (g : Graph k) (x : Point) (p : Vertex k) (i : Fin k) :=
  if p = g.out i then g.val x (g.rhs i) else g.val x (g.out i)

def share (g : Graph k) (x : Point) (S : Finset (Vertex k)) (p : Vertex k) (i : Fin k) :=
  if g.lhs i ∈ S ∧ g.rhs i ∈ S then g.charged x p i else 1

def pool (g : Graph k) (x : Point) (S : Finset (Vertex k)) := ∏ v ∈ S, g.val x v

def newValue (g : Graph k) (x : Point) (S : Finset (Vertex k)) (v : Vertex k) :=
  if v ∈ S then 1 else g.val x v

lemma follow_mem (hp : p ∈ S) (i : Fin k) : g.follow p i ∈ g.expand S i := by
  by_cases h : p = g.out i <;> simp [follow, expand, h, hp]

lemma follow_eq (g : Graph k) (x : Point) (p : Vertex k) (i : Fin k) :
    g.val x (g.follow p i) * g.val x (g.out i) = g.val x p * g.charged x p i := by
  unfold follow charged
  split
  · rename_i h; rw [h, mul_comm]
  · rfl

lemma result_lt (hs : g.Strict x) (i : Fin k) : g.val x (g.out i) < g.val x (g.rhs i) := by
  rw [← g.eval]
  exact Nat.mod_lt _ (inputs hs i).1

lemma pool_insert (g : Graph k) (x : Point) (S : Finset (Vertex k)) (v : Vertex k) :
    g.pool x (insert v S) = g.newValue x S v * g.pool x S := by
  by_cases h : v ∈ S <;> simp [pool, newValue, h]

lemma pool_expand (hs : g.Strict x) (hi : g.out i ∈ S) :
    g.pool x (g.expand S i) * g.val x (g.out i) =
      g.newValue x S (g.lhs i) * g.newValue x S (g.rhs i) * g.pool x S := by
  have hlr : g.lhs i ≠ g.rhs i := fun h => (inputs hs i).2.ne (congrArg (g.val x) h.symm)
  have hrz : g.rhs i ≠ g.out i := fun h => (result_lt hs i).ne (congrArg (g.val x) h.symm)
  have hlz : g.lhs i ≠ g.out i := fun h =>
    ((result_lt hs i).trans (inputs hs i).2).ne (congrArg (g.val x) h.symm)
  have he : g.pool x (S.erase (g.out i)) * g.val x (g.out i) = g.pool x S :=
    prod_erase_mul _ _ hi
  rw [expand, pool_insert, pool_insert, mul_assoc, mul_assoc, he, ← mul_assoc]
  simp [newValue, hlr, hrz, hlz]

lemma pay_bound (hs : g.Strict x) (S : Finset (Vertex k)) (p : Vertex k) (i : Fin k) :
    g.payment x S i * g.charged x p i ≤
      g.newValue x S (g.lhs i) * g.newValue x S (g.rhs i) *
        g.share x S p i * g.rankFee x S i := by
  have hc : g.charged x p i ≤ g.val x (g.rhs i) := by
    unfold charged; split
    · exact le_rfl
    · exact (result_lt hs i).le
  by_cases hl : g.lhs i ∈ S
  · by_cases hr : g.rhs i ∈ S
    · simp [payment, newValue, share, rankFee, hl, hr]
    · simpa [payment, newValue, share, hl, hr, mul_comm]
        using Nat.mul_le_mul_left (g.rankFee x S i) hc
  have he := (Nat.mul_le_mul_left (g.val x (g.lhs i) / g.val x (g.rhs i)) hc).trans
    (Nat.div_mul_le_self ..)
  by_cases hr : g.rhs i ∈ S
  · simpa [payment, newValue, share, hl, hr, rankFee] using he
  · simpa [payment, newValue, share, hl, hr, rankFee, mul_comm, mul_assoc, mul_left_comm]
      using Nat.mul_le_mul_left (g.val x (g.rhs i)) he

theorem step_bound (hx : Box X x) (hs : g.Strict x) (hi : g.out i ∈ S) (p : Vertex k) :
    g.payment x S i * g.pool x S * g.val x (g.follow p i) ≤
      g.pool x (g.expand S i) * g.val x p * g.share x S p i * g.rankFee x S i := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < g.val x (g.out i) from Expr.pos hx (hs _))
  calc
    _ = (g.payment x S i * g.charged x p i) * (g.pool x S * g.val x p) := by
      rw [mul_assoc, follow_eq]; ring
    _ ≤ _ := by
      apply (Nat.mul_le_mul_right _ (pay_bound hs S p i)).trans_eq
      rw [show ∀ a b c d e f : ℕ, a*b*c*d*(e*f) = a*b*e*f*c*d from fun _ _ _ _ _ _ => by ring,
        ← pool_expand hs hi]
      ring

end Graph
end ShortGCD.Counting
