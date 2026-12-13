module

public import ShortGCD.Acceleration.LogPivot
public import ShortGCD.Acceleration.Operands

@[expose] public section

/-! # Two nearby points produce independent rows
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

open Real

variable {S : ℕ → Prop} {e : ℕ → ℕ} {i j N n k l h t a b H w g x y P : ℕ}

/-- Work on the integer scale. The small endpoint is necessarily a
residue, while the large one may be the pivot value itself. -/
theorem close_points (s : Sample S e n w g) (p : Pivot e n h k l)
    (ha : k ≤ a) (hH : H+2 ≤ k)
    (hl : a*l^strength H ≤ left e h 0) (hr : a*l^strength H ≤ right e h n)
    (hi : i ≤ h) (hj : j ≤ h)
    (hs : j = h ∨ 4 ≤ |width e i h - width e j h|)
    (hxy : point e h i < point e h j)
    (hx : e h ≤ 2^a*point e h i)
    (hg : mag a l (strength H)*(point e h j - point e h i) ≤ e h) :
    Success S H w g := by
  have hu := point_le e h j (s.seg.pos _ p.loc)
  have hi' : i < h := lt_of_le_of_ne hi (by
    intro he
    rw [point,ite_eq_left he] at hxy
    omega)
  have hh : 0 < h := by omega
  have he : point e h i = e i % e h := ite_eq_right hi'.ne
  obtain ⟨c,hc⟩ := coefficient s.seg hi' p.loc
  have hc' := hc.bound s.seg p.loc (s.ratio (hi.trans p.loc) p.loc)
  have hi'' : Get S 1 (point e h i) := he.symm ▸ s.res_get (hi.trans p.loc) p.loc
  have hp : Row (e h) (prev e h) (point e h i) c := he.symm ▸ hc.residue
  by_cases hj' : j = h
  · have he' : point e h j = e h := ite_eq_left hj'
    have hd : Row (e h) (prev e h) (point e h j) (↑(0:ℕ)) := ⟨1,by simp [he']⟩
    have hj'' : Get S 1 (point e h j) := he'.symm ▸ Get.leaf (s.source _ p.loc)
    exact s.small_gap p ha hH hl hr hh hxy hu hx hp hd hc' (Nat.zero_le _) hc.pos.ne'
      (.inr (by omega)) hi'' hj'' hg
  have hj₀ := lt_of_le_of_ne hj hj'
  obtain ⟨d,hd⟩ := coefficient s.seg hj₀ p.loc
  have hd' := hd.bound s.seg p.loc (s.ratio (hj.trans p.loc) p.loc)
  have ht := separated_lg s.seg p.loc hi' hj₀ (hs.resolve_left hj')
  have ht' := (ratio_of_lg (t:=0) s.seg p.loc hi' hj₀ hc hd ht).large (by decide)
  have hne : c ≠ d := by have := hc.pos; omega
  have he' : point e h j = e j % e h := ite_eq_right hj'
  have hj'' : Get S 1 (point e h j) := he'.symm ▸ s.res_get (hj.trans p.loc) p.loc
  have hq : Row (e h) (prev e h) (point e h j) d := he'.symm ▸ hd.residue
  exact s.small_gap p ha hH hl hr hh hxy hu hx hp hq hc' hd' hne ht' hi'' hj'' hg
def precision (H a l : ℕ) := a*l^(strength H+1)

/-- The gap test in unscaled units. Multiplying the normalized conditions
by the pivot and clearing powers of two gives precisely these bounds. -/
theorem tiny_gap {C : ℕ} (hc : 0 < C) (hH : 0 < H)
    (s : Window.Bounded C e N) (hr : EnoughRoom C n (depth H) N)
    (hl : 1024 ≤ l) (hk : l ≤ k) (hk' : H+2 ≤ k)
    (ha : k ≤ a) (p : Controlled e n h k l)
    (hL : 10*(precision H a l:ℝ) ≤ width e 0 h)
    (hR : 10*(precision H a l:ℝ) ≤ width e h n)
    (hi : i ≤ h) (hj : j ≤ h)
    (hs : j = h ∨ 10*(precision H a l:ℝ) ≤ |width e i h - width e j h|)
    (hxy : point e h i < point e h j)
    (hx : e h ≤ 2^a * point e h i)
    (hg : 2^precision H a l * (point e h j - point e h i) ≤ e h) :
    OpeningAt e n (e N) H (budget H) := by
  have ht := sample_of_room hc s hr
  have f := p.pivot ht.seg hl hk
  have hp : (1:ℝ) ≤ precision H a l := by
    have : 0 < a := by omega
    have : 0 < l := by omega
    exact_mod_cast (show 1 ≤ precision H a l from
      Nat.one_le_iff_ne_zero.mpr (by unfold precision; positivity))
  have he : (a+1)*l^strength H ≤ precision H a l := gap_scale (by omega) (by omega) _
  apply from_success hc hH s hr
  apply close_points ht f (Nat.succ_le_succ ha) (by omega) _ _ hi hj _ hxy
  · exact hx.trans (Nat.mul_le_mul_right _ (exp_le (by omega)))
  · exact (Nat.mul_le_mul_right _ (exp_le he)).trans hg
  · exact he.trans (length_lower ht.seg (Nat.zero_le h) p.loc (by linarith))
  · exact he.trans (length_lower ht.seg p.loc le_rfl (by linarith))
  · exact hs.imp_right (fun hw => by linarith)

def normalized (e : ℕ → ℕ) (h i : ℕ) : ℝ := (point e h i:ℝ) / e h

theorem unscale {U : ℕ} (hu : 0 < U)
    (h : (x:ℝ)/U < (y:ℝ)/U)
    (hx : (1:ℝ)/2^a ≤ (x:ℝ)/U)
    (hd : (y:ℝ)/U - (x:ℝ)/U ≤ 1/2^P) :
    x < y ∧ U ≤ 2^a*x ∧ 2^P*(y-x) ≤ U := by
  have hp : (0:ℝ) < U := by exact_mod_cast hu
  rw [div_lt_div_iff_of_pos_right hp] at h
  have he : x < y := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) hp,one_mul,mul_comm] at hx
  rw [← sub_div,← Nat.cast_sub he.le,div_le_div_iff₀ hp (by positivity),
    one_mul,mul_comm] at hd
  exact ⟨he,by exact_mod_cast hx,by exact_mod_cast hd⟩

/-- The small-gap lemma in units of the pivot. Index h denotes the
unit. Otherwise index i denotes the residue at distance h-i steps. -/
theorem small_gap_list (hH : 0 < H) :
    ∃ E K : ℕ, 4 ≤ E ∧ ∀ k l a : ℕ, K ≤ k → 2^l ≤ k → k ≤ 2^(2*l) → k ≤ a →
    ∀ (e : ℕ → ℕ) (N n h : ℕ) (p : ℝ), Segment e N → 2 ≤ n → 1 ≤ p →
    (∀ j ≤ N, Real.logb 2 ((e 0:ℝ)/e j) ≤ p*j) →
    (n:ℝ)*(100*p)^(depth H+3) ≤ N →
    Controlled e n h k l →
    let P := a*l^E
    10*(P:ℝ) ≤ width e 0 h → 10*(P:ℝ) ≤ width e h n →
    ∀ i j, i ≤ h → j ≤ h →
    (j = h ∨ 10*(P:ℝ) ≤ |width e i h - width e j h|) →
    normalized e h i < normalized e h j →
    1/2^a ≤ normalized e h i → normalized e h j - normalized e h i ≤ 1/2^P →
    OpeningAt e n (e N) H (budget H) := by
  refine ⟨strength H+1,2^(2*1024)+(H+2),by unfold strength rounds; omega,?_⟩
  intro k l a h₁ h₂ h₃ ha e N n h p s hn hp hw hr f P hL hR i j hi hj hs hxy hx hg
  have hl : 1024 ≤ l := by
    have h₄ := le_exponent (show 2^(2*1024) ≤ (2:ℕ)^(2*l) from
      (Nat.le_add_right ..).trans (h₁.trans h₃))
    omega
  have hk := Nat.lt_two_pow_self.le.trans h₂
  have hc : 0 < ⌈p⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have h₄ := log_bound s hw
  have h₅ := reserve_scale hp hn hr
  have hu := (sample_of_room hc h₄ h₅).seg.pos _ f.loc
  obtain ⟨hxy',hx',hg'⟩ := unscale hu hxy hx hg
  exact tiny_gap hc hH h₄ h₅ hl hk (by omega) ha f hL hR hi hj hs hxy' hx' hg'

end ShortGCD.Acceleration.Formal
