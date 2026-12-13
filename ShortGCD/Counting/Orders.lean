module

public import ShortGCD.Counting.Potential
public import ShortGCD.Counting.Main

@[expose] public section

/-! # Reversing a list of calls

The list is given in evaluation order, but expansions proceed from
right to left. Only the output vertex has to be exposed when a call
is expanded. Consequently the argument works on a prefix of a reverse
traversal, without any assumption on the number of exposed vertices.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

namespace Graph

variable {k X : ℕ} {g : Graph k} {x : Point} {r : Vertex k} {i : Fin k} {L : List (Fin k)}

def exposed (g : Graph k) (r : Vertex k) : List (Fin k) → Finset (Vertex k)
  | [] => {r}
  | i :: L => g.expand (g.exposed r L) i

def focus (g : Graph k) (r : Vertex k) : List (Fin k) → Vertex k
  | [] => r
  | i :: L => g.follow (g.focus r L) i

lemma focus_mem (g : Graph k) (r : Vertex k) (L : List (Fin k)) :
    g.focus r L ∈ g.exposed r L := by
  induction L with
  | nil => exact mem_singleton_self _
  | cons i L ih => exact follow_mem ih i

def Legal (g : Graph k) (r : Vertex k) : List (Fin k) → Prop
  | [] => True
  | i :: L => g.out i ∈ g.exposed r L ∧ i ∉ L ∧ g.Legal r L

lemma Legal.nodup (h : g.Legal r L) : L.Nodup := by
  induction L with
  | nil => exact .nil
  | cons i L ih => exact List.nodup_cons.2 ⟨h.2.1, ih h.2.2⟩

noncomputable def backwards (g : Graph k) (x : Point) (r : Vertex k) : List (Fin k) → Guide k
  | [] => emptyGuide k
  | i :: L => g.update x (g.backwards x r L) (g.exposed r L) i

def sharedCost (g : Graph k) (x : Point) (r : Vertex k) : List (Fin k) → ℕ
  | [] => 1
  | i :: L => g.sharedCost x r L * g.share x (g.exposed r L) (g.focus r L) i

noncomputable def rankCost (g : Graph k) (x : Point) (r : Vertex k) : List (Fin k) → ℕ
  | [] => 1
  | i :: L => g.rankCost x r L * g.rankFee x (g.exposed r L) i

/-- All common divisors of the exposed values divide the output. -/
lemma common_dvd (g : Graph k) (x : Point) (r : Vertex k) (L : List (Fin k)) (d : ℕ)
    (h : ∀ v ∈ g.exposed r L, d ∣ g.val x v) : d ∣ g.val x r := by
  induction L with
  | nil => exact h _ (mem_singleton_self _)
  | cons i L ih =>
    apply ih
    intro v hv
    by_cases he : v = g.out i
    · rw [he, ← eval]
      exact (Nat.dvd_mod_iff (h _ (by simp [exposed, expand]))).2
        (h _ (by simp [exposed, expand]))
    exact h _ (by simp [exposed, expand, he, hv])

lemma exposed_gcd (g : Graph k) (x : Point) (r : Vertex k) (L : List (Fin k)) :
    (g.exposed r L).gcd (g.val x) ∣ g.val x r :=
  common_dvd g x r L _ (fun _ h => gcd_dvd h)

lemma untouched (g : Graph k) (x : Point) (r : Vertex k) (hi : i ∉ L) :
    (g.backwards x r L).2 i = 0 := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp only [List.mem_cons, not_or] at hi
    simp [backwards, update, extend, hi.1, ih hi.2]

lemma recover_exposed (h : g.Legal r L) (x : Point) :
    ∀ v ∈ g.exposed r L, g.Known (g.backwards x r L) r v := by
  induction L with
  | nil => simpa [exposed] using (Known.start : g.Known (g.backwards x r []) r r)
  | cons i L ih => exact known_update (ih h.2.2) h.1 (untouched g x r h.2.1) x

private lemma multiply {a b c u v w d e f m n : ℕ}
    (hv : 0 < v) (ha : a*v ≤ b*d*e) (hc : c*b*w ≤ u*v*f*m) (hn : n ≤ a*c) :
    n*w ≤ u*(d*f)*(e*m) := by
  apply Nat.le_of_mul_le_mul_right _ hv
  calc
    _ ≤ a*c*w*v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
    _ = a*v*(c*w) := by ring
    _ ≤ b*d*e*(c*w) := Nat.mul_le_mul_right _ ha
    _ = c*b*w*(d*e) := by ring
    _ ≤ u*v*f*m*(d*e) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

theorem price_backwards (hx : Box X x) (hs : g.Strict x) (h : g.Legal r L) :
    g.price (g.backwards x r L) x * g.val x (g.focus r L) ≤
      g.pool x (g.exposed r L) * g.sharedCost x r L * g.rankCost x r L := by
  induction L with
  | nil => simp [backwards, no_advice, exposed, pool, sharedCost, rankCost, focus]
  | cons i L ih =>
    exact multiply (Expr.pos hx (hs (g.focus r L))) (ih h.2.2)
      (step_bound hx hs h.1 _) (price_update hx hs _ _ _)

end Graph
end ShortGCD.Counting
