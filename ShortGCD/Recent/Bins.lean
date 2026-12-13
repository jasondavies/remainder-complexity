module

public import ShortGCD.SlopeGrid

@[expose] public section

/-! # Geometric summation over dyadic layers
-/

noncomputable section

namespace ShortGCD.Recent

open Finset Real Slope
open scoped Classical


variable {α β : Type} {S : Finset α} {C B r J σ : ℝ}

/-- Sum over just the nonempty fibers. -/
lemma fibers [DecidableEq β] (S : Finset α) (g : α → β) (f : α → ℝ) :
    ∑ i ∈ S, f i = ∑ j ∈ S.image g, ∑ i ∈ S with g i = j, f i :=
  (sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem g hi) f).symm

lemma fiber_bound [DecidableEq β] (f : α → ℝ) (g : α → β)
    (h : ∀ j ∈ S.image g, ∑ i ∈ S with g i = j, f i ≤ C) :
    ∑ i ∈ S, f i ≤ #(S.image g) * C := by
  rw [fibers S g f]
  apply le_trans (sum_le_sum h)
  simp

lemma geo_le (hr : 0 ≤ r) (hu : r < 1) (T : Finset ℕ) :
    ∑ j ∈ T, r^j ≤ (1-r)⁻¹ := by
  rw [←tsum_geometric_of_lt_one hr hu]
  exact (summable_geometric_of_lt_one hr hu).sum_le_tsum _ fun _ _ => by positivity

/-- Only finite sums are needed, even for unbounded quantities. -/
theorem dyadic (f size : α → ℝ) (hj : 0 < J) (hl : ∀ i ∈ S, J ≤ size i)
    (hb : 0 ≤ B) (hr : 0 ≤ r) (hu : r < 1)
    (h : ∀ (n : ℕ) (T : Finset α), T ⊆ S →
      (∀ i ∈ T, J*2^n ≤ size i ∧ size i < 2*(J*2^n)) →
      ∑ i ∈ T, f i ≤ B*r^n) :
    ∑ i ∈ S, f i ≤ B*(1-r)⁻¹ := by
  have hs : ∀ i ∈ S, ∃ n : ℕ, J*2^n ≤ size i ∧ size i < 2*(J*2^n) := by
    intro i hi
    obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hj).mpr (hl i hi))
      (by norm_num : (1:ℝ) < 2)
    rw [le_div_iff₀ hj,mul_comm] at hn
    rw [div_lt_iff₀ hj,pow_succ'] at hn'
    exact ⟨_,hn,hn'.trans_eq (by ring)⟩
  choose! g hg using hs
  rw [fibers S g f]
  refine le_trans (b := ∑ n ∈ S.image g, B*r^n) ?_ ?_
  · apply sum_le_sum
    intro n hn
    refine h n _ (filter_subset ..) ?_
    intro i hi
    obtain ⟨hs,rfl⟩ := mem_filter.mp hi
    exact hg i hs
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (geo_le hr hu _) hb

def ratio (σ : ℝ) := (2:ℝ)^(σ-1)

lemma ratio_pos (σ : ℝ) : 0 < ratio σ := by unfold ratio; positivity
lemma ratio_lt (h : σ < 1) : ratio σ < 1 :=
  rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

lemma ratio_pow (σ : ℝ) (n : ℕ) :
    ratio σ ^ n = ((2:ℝ)^n)^σ / (2:ℝ)^n := by
  rw [ratio, ← rpow_mul_natCast (by norm_num), mul_comm (σ-1),
    rpow_natCast_mul (by norm_num), rpow_sub (by positivity), rpow_one]

lemma below {M : ℝ} (hj : 0 < J) (hm : J ≤ M) :
    ∃ L : ℝ, L ≤ M ∧ M < 2*L ∧ (L = J ∨ 2*J ≤ L) := by
  obtain ⟨n,h,h'⟩ := exists_nat_pow_near ((one_le_div hj).mpr hm)
    (by norm_num : (1:ℝ) < 2)
  refine ⟨2^n*J,(le_div_iff₀ hj).mp h,?_,?_⟩
  · rw [div_lt_iff₀ hj,pow_succ',mul_assoc] at h'
    exact h'
  cases n with
  | zero => simp
  | succ n => exact Or.inr (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num) (by omega)) hj.le)

lemma scale_cases {L : ℝ} (hj : 0 < J) (h : L = J ∨ 2*J ≤ L) (n : ℕ) :
    L*2^n = J ∨ 2*J ≤ L*2^n := by
  cases n with
  | zero => simpa using h
  | succ n =>
    have hn : (2:ℝ) ≤ 2^(n+1) := le_self_pow₀ (by norm_num) (by omega)
    have hl : J ≤ L := by rcases h with h|h <;> linarith
    right
    rw [mul_comm L]
    exact mul_le_mul hn hl hj.le (by positivity)

end ShortGCD.Recent
