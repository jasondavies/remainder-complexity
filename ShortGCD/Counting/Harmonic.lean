module

public import ShortGCD.Counting.BitBound

@[expose] public section

/-! # The original history charge and a graph-independent exceptional set

The rank estimate controls the possibly nonintegral three-way charge
in the packed-divisors paper, with either backward rank convention.
The exceptional set uses only the grid and a slope threshold.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

variable {X T n k Y : ℕ} {G : Finset Point} {x : Point}

namespace Expr

noncomputable def harmonicCharge (G : Finset Point) (u v : Expr) (x : Point) : ℝ :=
  min (quo u v x : ℝ) (min (((branch G u v x).image (quo u v)).card : ℝ)
    (((u.cell G x ∩ v.cell G x).card : ℝ) / ((rem u v).cell G x).card))

noncomputable def harmonic (G : Finset Point) (x : Point) : Expr → ℝ
  | a | b => 1
  | rem u v => harmonicCharge G u v x *
      smaller (u.cell G x) (v.cell G x) (u.harmonic G x) (v.harmonic G x)

theorem charge_le_harmonic {u v : Expr} (hx : x ∈ G) (h : (rem u v).Strict x) :
    (charge G u v x : ℝ) ≤ harmonicCharge G u v x := by
  have hp : 0 < ((rem u v).cell G x).card := card_pos.mpr ⟨x,self hx h⟩
  refine le_min ?_ (le_min ?_ ((le_div_iff₀ (by exact_mod_cast hp)).mpr ?_))
  · exact_mod_cast (charge_le_quotient (G := G) (u := u) (v := v) (x := x))
  · exact_mod_cast charge_le_count hx h
  · exact_mod_cast charge_le_frequency hx h

theorem price_le_harmonic {u : Expr} (hx : x ∈ G) (h : u.Strict x) :
    (u.price G x : ℝ) ≤ u.harmonic G x := by
  induction u with
  | a | b => simp [price, harmonic]
  | rem u v hu hv =>
    have hc := charge_le_harmonic hx h
    rw [price, harmonic, Nat.cast_mul]
    apply mul_le_mul hc _ (by positivity) (le_trans (Nat.cast_nonneg _) hc)
    unfold smaller
    split
    · exact hu h.1
    · exact hv h.2.1

end Expr

noncomputable def exceptional (G : Finset Point) (T : ℕ) :=
  G.filter fun x => ∃ F : Constraint, F.holds x ∧ F.row.2.natAbs < T

/-- One exclusion works for all graphs and all lengths. -/
theorem card_exceptional (hG : ∀ x ∈ G, Box X x) (ht : 0 < T) :
    (exceptional G T).card ≤ 12 * X * T := by
  let S := exceptional G T
  have hs : ∀ x ∈ S, Box X x := fun x hx => hG x (mem_filter.mp hx).1
  have h : ∀ x ∈ S, ∃ F : Constraint, F.holds x ∧ F.row.2.natAbs < T :=
    fun _ hx => (mem_filter.mp hx).2
  choose f hf using h
  let F : Point → Constraint := fun x => if hx : x ∈ S then f x hx else ⟨(0,0),0⟩
  have hF : ∀ x ∈ S, (F x).holds x ∧ (F x).row.2.natAbs < T := by
    intro x hx
    simpa only [F,hx, ↓reduceDIte] using hf x hx
  let R : Recording S S := ⟨id,F,fun _ h => h,fun x hx => (hF x hx).1,
    fun _ _ _ _ he => congrArg F he⟩
  have he : (S.filter fun x => (R.form x).row.2.natAbs < T) = S :=
    filter_true_of_mem fun x hx => (hF x hx).2
  exact (congrArg card he.symm).trans_le (R.short hs ht)

namespace Graph

/-- For two vertices, put a smaller cell first. Both orders are
allowed in a tie. The root can have value one or two. -/
noncomputable def harmonicHits (g : Graph k) (G : Finset Point) (Y : ℕ) :=
  G.filter fun x => g.Strict x ∧
    ∃ (r u v : Vertex k) (w : Fin 2) (a : Guide k),
      g.val x r = w.val + 1 ∧ g.Known a r u ∧ g.Known a r v ∧
      (g.val x u).gcd (g.val x v) ≤ 2 ∧
      ((g.term u).cell G x).card ≤ ((g.term v).cell G x).card ∧
      (g.term u).harmonic G x * g.price a x ≤ (Y : ℝ)

theorem harmonic_subset (g : Graph k) (G : Finset Point) (Y : ℕ) :
    g.harmonicHits G Y ⊆ g.cheap G Y := by
  intro x hx
  obtain ⟨hx,hs,r,u,v,w,a,hr,hu,hv,hg,hc,hp⟩ := mem_filter.mp hx
  refine mem_cheap.mpr ⟨hx,⟨r,u,{u,v},w,a⟩,hs,hr,insert_nonempty ..,?_,?_,?_,?_⟩
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact le_rfl
    · exact hc
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hu
    · exact hv
  · simpa [gcd_insert, gcd_singleton, gcd_eq_nat_gcd] using hg
  · have h := (mul_le_mul_of_nonneg_right (Expr.price_le_harmonic hx (hs u))
      (Nat.cast_nonneg (α := ℝ) (g.price a x))).trans hp
    change (g.term u).price G x * g.price a x ≤ Y
    exact_mod_cast h

theorem outside (g : Graph k) (hG : ∀ x ∈ G, Box X x) (ht : 0 < T) (Y : ℕ) :
    (g.cheap G Y \ exceptional G T).card ≤ count k Y * (2 * X / T + 1) := by
  obtain ⟨R⟩ := g.encoding hG Y
  have hp := R.multiplicity (fun x hx => hG x (mem_cheap.mp hx).1) ht
  rw [card_records] at hp
  apply le_trans _ hp
  apply card_le_card
  intro x hx
  obtain ⟨hx,he⟩ := mem_sdiff.mp hx
  exact mem_filter.mpr ⟨hx,fun hb => he (mem_filter.mpr
    ⟨(mem_cheap.mp hx).1,R.form x,R.holds x hx,hb⟩)⟩

open Deterministic

/-- Endpoint estimate with the three-way cost from the packed-divisors paper.
Choose T = ceil(X^(1-γ)). The first bound is independent of the graph. -/
theorem harmonic_endpoint (g : Graph k) (hG : ∀ x ∈ G, Box (2^n) x) (ht : 0 < T)
    (hn : 0 < n) (hk : k ≤ 2*n) (hY : 0 < Y) (hy : Y ≤ 2^(2*n)) :
    (exceptional G T).card ≤ 12 * 2^n * T ∧
    (g.harmonicHits G Y \ exceptional G T).card ≤
      Y * 2^(40*(k+1)*bitLength n) * (2 * 2^n / T + 1) := by
  refine ⟨card_exceptional hG ht, ?_⟩
  have sub : g.harmonicHits G Y \ exceptional G T ⊆ g.cheap G Y \ exceptional G T := by
    intro x hx
    obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨g.harmonic_subset G Y hx,hh⟩
  exact (card_le_card sub).trans ((g.outside hG ht Y).trans
    (Nat.mul_le_mul_right _ (count_bits hn hk hY hy)))

end Graph
end ShortGCD.Counting
