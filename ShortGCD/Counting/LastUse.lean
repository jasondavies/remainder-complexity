module

public import ShortGCD.Counting.Orders

@[expose] public section

/-! # A last-use bound at every cut

Multiply the forward price of any smallest exposed history by all
exposed values except the distinguished one, the shared-value product
and the divisor-rank product. The result pays for a joint description.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

namespace Graph

variable {k X Y : ℕ} {x : Point} {G : Finset Point} {g : Graph k}
  {r u v : Vertex k} {L : List (Fin k)}

def reserve (g : Graph k) (x : Point) (r : Vertex k) (L : List (Fin k)) :=
  g.pool x ((g.exposed r L).erase (g.focus r L))

lemma reserve_bound (hx : Box X x) (hs : g.Strict x) (h : g.Legal r L) :
    g.price (g.backwards x r L) x ≤
      g.reserve x r L * g.sharedCost x r L * g.rankCost x r L := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < g.val x (g.focus r L) from Expr.pos hx (hs _))
  apply (price_backwards hx hs h).trans_eq
  have hh : g.reserve x r L * g.val x (g.focus r L) = g.pool x (g.exposed r L) :=
    prod_erase_mul _ _ (focus_mem ..)
  rw [← hh]
  ring

theorem last_uses (hG : ∀ x ∈ G, Box X x) (hx : x ∈ G) (hs : g.Strict x) (he : x ∉ g.cheap G Y)
    (hr : g.val x r = 1 ∨ g.val x r = 2) (h : g.Legal r L)
    (hu : g.Anchor G x u (g.exposed r L)) :
    Y < (g.term u).price G x * (g.reserve x r L * g.sharedCost x r L * g.rankCost x r L) := by
  obtain ⟨t, ht⟩ : ∃ t : Fin 2, g.val x r = t.val + 1 := by
    rcases hr with h|h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have hg := (Nat.le_of_dvd (show 0 < g.val x r by omega) (exposed_gcd g x r L)).trans
    (by omega : g.val x r ≤ 2)
  have hh := high_cost hx hs he ⟨r,u,g.exposed r L,t,g.backwards x r L⟩ ht
    ⟨_, focus_mem ..⟩ hu (recover_exposed h x) hg
  exact hh.trans_le (Nat.mul_le_mul_left _ (reserve_bound (hG _ hx) hs h))

/-- If only the two original inputs can still be exposed, the reserve
is at most the larger input and the forward factor is one. -/
theorem whole (hG : ∀ x ∈ G, Box X x) (hx : x ∈ G) (hs : g.Strict x) (he : x ∉ g.cheap G Y)
    (hr : g.val x r = 1 ∨ g.val x r = 2) (h : g.Legal r L)
    (ha : g.term u = .a) (hb : g.term v = .b) (hf : g.exposed r L ⊆ {u,v}) :
    Y < X * (g.sharedCost x r L * g.rankCost x r L) := by
  have hu : g.Anchor G x u (g.exposed r L) := by
    intro w hw
    have hh := hf hw
    simp only [mem_insert, mem_singleton] at hh
    rcases hh with rfl|rfl <;> simp [ha,hb,Expr.cell,Expr.Strict,Expr.hist]
  have hl := last_uses hG hx hs he hr h hu
  rw [ha, Expr.price, one_mul, mul_assoc] at hl
  apply hl.trans_le
  apply Nat.mul_le_mul_right
  have hp := focus_mem g r L
  have hbnd := hG x hx
  by_cases h' : ((g.exposed r L).erase (g.focus r L)).Nonempty
  · obtain ⟨w,hw⟩ := h'
    have heq : (g.exposed r L).erase (g.focus r L) = {w} := by
      refine eq_singleton_iff_unique_mem.2 ⟨hw, fun z hz => ?_⟩
      have h1 := hf hp
      have h2 := hf (mem_erase.1 hw).2
      have h3 := hf (mem_erase.1 hz).2
      simp only [mem_erase, mem_insert, mem_singleton] at hw hz h1 h2 h3
      grind
    have hval := hf (mem_erase.1 hw).2
    simp only [reserve, pool, heq, prod_singleton]
    simp only [mem_insert, mem_singleton] at hval
    rcases hval with rfl|rfl
    · simpa [val, ha, Expr.val] using hbnd.2.1
    · simpa [val, hb, Expr.val] using hbnd.2.2.2.le.trans hbnd.2.1
  · simp only [reserve, pool, not_nonempty_iff_eq_empty.1 h', prod_empty]
    unfold Box at hbnd
    omega

end Graph
end ShortGCD.Counting
