module

public import ShortGCD.Counting.Families

@[expose] public section

/-! # Many optimal hits have no low-cost joint description

One and the same set of pairs avoids inexpensive descriptions on
all straight-line programs up to the packed size bound. The size of
this set is measured even after fixing a single optimal program.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

open Deterministic Packed Packed.Graph Filter
noncomputable section

variable {K Y k n : ℕ} {G : Finset Point} {c : Code} {x : Point}

namespace Graph

def emptyGuide (k : ℕ) : Guide k := (∅, fun _ => 0)

lemma no_advice (g : Graph k) (x : Point) : g.price (emptyGuide k) x = 1 := by
  rw [price, data, weight_append, weight_append]
  simp [weight, Modulus.Transfer.qProd, emptyGuide,
    supplied, first, second, Divisor.band]

theorem high_cost {g : Graph k} (hx : x ∈ G) (hs : g.Strict x) (he : x ∉ g.cheap G Y)
    (a : Flags k) (h : g.val x a.root = a.target.val + 1) (hne : a.cut.Nonempty)
    (hle : g.Anchor G x a.anchor a.cut) (hk : ∀ v ∈ a.cut, g.Known a.guide a.root v)
    (hg : a.cut.gcd (g.val x) ≤ 2) : Y < g.cost G x a := by
  by_contra! hh
  exact he (mem_cheap.2 ⟨hx,a,hs,h,hne,hle,hk,hg,hh⟩)

theorem high_forward {g : Graph k} (hx : x ∈ G) (hs : g.Strict x) (he : x ∉ g.cheap G Y)
    {r : Vertex k} (h : g.val x r = 1 ∨ g.val x r = 2) :
    Y < (g.term r).price G x := by
  obtain ⟨t, ht⟩ : ∃ t : Fin 2, g.val x r = t.val + 1 := by
    rcases h with h|h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have hg : ({r} : Finset _).gcd (g.val x) ≤ 2 := by simp; omega
  have ha : g.Anchor G x r {r} := by simp [Anchor]
  have hk : ∀ v ∈ ({r} : Finset _), g.Known (emptyGuide k) r v := by
    simpa using (Known.start : g.Known (emptyGuide k) r r)
  have := high_cost hx hs he ⟨r,r,{r},t,emptyGuide k⟩ ht (singleton_nonempty r) ha hk hg
  simpa [cost, no_advice] using this

theorem high_backward {g : Graph k} (hx : x ∈ G) (hs : g.Strict x) (he : x ∉ g.cheap G Y)
    (hc : x.1.Coprime x.2) {r u v : Vertex k} (h : g.val x r = 1)
    (ha : g.term u = .a) (hb : g.term v = .b) (d : Guide k)
    (hu : g.Known d r u) (hv : g.Known d r v) : Y < g.price d x := by
  have hg : ({u,v} : Finset _).gcd (g.val x) ≤ 2 := by
    rw [gcd_insert, gcd_singleton, normalize_eq]
    change Nat.gcd (g.val x u) (g.val x v) ≤ 2
    simp [val, ha, hb, Expr.val, hc.gcd_eq_one]
  have hk : ∀ i ∈ ({u,v} : Finset _), g.Known d r i := by simp [hu,hv]
  have hc' : g.Anchor G x u {u,v} := by
    simp [Anchor, ha, hb, Expr.cell, Expr.Strict, Expr.hist]
  have := high_cost hx hs he ⟨r,u,{u,v},0,d⟩ h (insert_nonempty ..) hc' hk hg
  simpa [cost, ha, Expr.price] using this

end Graph

def loss (n : ℕ) := (sizeCost (2^n)+2)*bitLength n
def threshold (n : ℕ) := 2^(2*n-100*loss n)

def hard (n : ℕ) (c : Code) :=
  hits n c \ covered (pairs n) (sizeCost (2^n)) (threshold n)

lemma loss_pos (n : ℕ) : 0 < loss n := Nat.mul_pos (by omega) (bitLength_pos _)

theorem many_hard :
    ∀ᶠ n : ℕ in atTop, ∃ c : Code, c.length ≤ sizeCost (2^n) ∧
      2^(2*n) ≤ 2^(11*loss n) * (hard n c).card := by
  filter_upwards [eventually_ge_atTop 4, negligible 100] with n hn hlim
  obtain ⟨c,hc,hpop⟩ := popular hn
  rw [mul_assoc 10] at hpop
  rw [mul_assoc 100] at hlim
  let K := sizeCost (2^n)
  let S := covered (pairs n) K (threshold n)
  let A := loss n
  have hsmall : 100*A < n := hlim
  have ha : 0 < A := loss_pos n
  have hl : (K+1)*bitLength n ≤ A :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hl' : 70*(sizeCost (2^n)+1)*bitLength n ≤ 70*A := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hl
  have hb : 2^(10*A+1) * S.card ≤ 2^(2*n) := by
    apply restricted_lower (by omega) (elementary n) _ _ _ (fun _ h => pairs_box hn h)
    · omega
    · unfold threshold
      exact Nat.pow_le_pow_right (by decide) (by change 2*n-100*A ≤ _; omega)
    · unfold threshold; positivity
  have hh : 2^(10*A+1) * S.card ≤ 2^(10*A) * (hits n c).card := hb.trans hpop
  rw [pow_succ, mul_assoc] at hh
  have hhalf : 2*S.card ≤ (hits n c).card :=
    Nat.le_of_mul_le_mul_left hh (by positivity)
  have ht : (hits n c).card ≤ 2 * (hard n c).card := by
    have : (hits n c).card - S.card ≤ (hard n c).card := le_card_sdiff ..
    omega
  refine ⟨c,hc,hpop.trans ((Nat.mul_le_mul_left _ ht).trans ?_)⟩
  rw [← mul_assoc, ← pow_succ]
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by decide) (by change 10*A+1 ≤ 11*A; omega)

/-- The bound is simultaneous over all programs in the budget, all
choices of the root, and all admissible sets of recovered values. -/
theorem all_costly (hx : x ∈ hard n c) {d : Code} (hd : d ∈ codes (sizeCost (2^n)))
    (hs : (compile d).Strict x) (a : Flags d.length)
    (h : (compile d).val x a.root = a.target.val + 1)
    (hne : a.cut.Nonempty) (hle : (compile d).Anchor (pairs n) x a.anchor a.cut)
    (hk : ∀ v ∈ a.cut, (compile d).Known a.guide a.root v)
    (hg : a.cut.gcd ((compile d).val x) ≤ 2) :
    threshold n < (compile d).cost (pairs n) x a := by
  obtain ⟨hh,he⟩ := mem_sdiff.1 hx
  exact Graph.high_cost (mem_hits.1 hh).1 hs
    (fun hm => he (mem_biUnion.2 ⟨d,hd,hm⟩)) a h hne hle hk hg

/-- Both extremes on an optimal graph. The empty guide suffices when
the chosen set consists of the root alone. The two inputs have price
one on the forward side and can always be supplied on the backward side. -/
theorem hard_hit (hx : x ∈ hard n c) :
    x ∈ pairs n ∧ c.length = ShortGCD.G x.1 x.2 ∧
    (compile c).Strict x ∧ (compile c).val x 0 = 1 ∧
    threshold n < ((compile c).term 0).price (pairs n) x ∧
    ∃ u v, (compile c).term u = .a ∧ (compile c).term v = .b ∧
      ∀ d : Guide c.length, (compile c).Known d 0 u → (compile c).Known d 0 v →
        threshold n < (compile c).price d x := by
  obtain ⟨hh,he⟩ := mem_sdiff.1 hx
  obtain ⟨hp,hg,hit⟩ := mem_hits.1 hh
  obtain ⟨hs,hw⟩ := compile_hit hit
  obtain ⟨_,hab,ha,hcop⟩ := mem_pairs.1 hp
  have hk := hg.trans_le (G_le_sizeCost ha.le (hab.trans ha).le)
  obtain ⟨v,hv⟩ := hit
  have ho : x ∉ (compile c).cheap (pairs n) (threshold n) :=
    fun hy => he (covered_of_run hv hk hy)
  obtain ⟨i,j,hi,hj⟩ := has_inputs c
  exact ⟨hp,hg,hs,hw,Graph.high_forward hp hs ho (.inl hw),
    i,j,hi,hj,Graph.high_backward hp hs ho hcop hw hi hj⟩

end
end ShortGCD.Counting
