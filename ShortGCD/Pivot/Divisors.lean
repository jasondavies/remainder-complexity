module

public import ShortGCD.Pivot.Angle

@[expose] public section

/-! # A polynomial bound for the weighted divisor sum
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

open Deterministic

variable {L J n k A : ℕ} {S : Finset ℕ} {R : Rules}

lemma prime_estimate (h : 0 < L) (hp : ∀ p ∈ S, Nat.Prime p) (hs : #S ≤ 2^L) :
    ∑ p ∈ S, down (index L) p ≤ 1 + 4 * (√(2*(L:ℝ)) * log (8*L)) := by
  have hb : ∀ p ∈ S, down (index L) p ≤
      2 * √(2*L) * down (1+arc L) p + ((2:ℝ)^L)⁻¹ := by
    intro p h₁
    rcases le_total p ((2^L)^2) with h₂|h₂
    · exact (compare_small h (hp p h₁) h₂).trans (le_add_of_nonneg_right (by positivity))
    · exact (compare_large h (hp p h₁) h₂).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (down_nn ..)))
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  obtain ⟨hg,hg',hv⟩ := small_exponent h
  have he := prime_sum hp hg hg'
  rw [hv] at he
  have hl : (#S:ℝ) * ((2:ℝ)^L)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact_mod_cast hs
  have hm := mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2 * √(2*L))
  linarith

lemma prime_cost (h : 0 < L) (hp : ∀ p ∈ S, Nat.Prime p) (hs : #S ≤ 2^L) :
    ∑ p ∈ S, down (index L) p ≤ 33 * L := by
  linarith [prime_estimate h hp hs,sqrt_price h,show (1:ℝ) ≤ L by exact_mod_cast h]

theorem rankin (h : 0 < L) (hj : J ≤ 2^L) (ha : 0 < A) (hu : A ≤ 2^J) :
    divisorSum (index L) A ≤ exp (132 * L) := by
  have hs := prime_cost h (S:=A.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    ((factors_card ha hu).trans hj)
  exact (divisor_bound (index_ge h) ha).trans (exp_le_exp.mpr (by linarith))

lemma unit_exp (L : ℕ) : (2:ℝ)^L ≤ exp L := by
  simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (show (2:ℝ) ≤ exp 1 by linarith [Real.add_one_le_exp (1:ℝ)]) L

lemma base_exp (h : 0 < L) : 8 / tilt L ≤ exp (8 * L) := by
  let x := (L:ℝ)
  have hx : 1 ≤ x := by unfold x; exact_mod_cast h
  have h₀ : 0 < x := by linarith
  have ht : (1:ℝ) ≤ bitLength L := by exact_mod_cast bitLength_pos L
  calc
    _ ≤ 64*x := by
      rw [div_le_iff₀ (tilt_pos h),tilt]
      unfold x
      field_simp
      linarith
    _ ≤ exp (8*L) := by
      apply (log_le_iff_le_exp (by positivity : (0:ℝ) < 64*x)).mp
      rw [log_mul (by norm_num) (by positivity),show (64:ℝ) = 2^6 by norm_num,log_pow]
      have := Real.log_le_self (zero_le_one.trans hx)
      change _ ≤ 8*x
      norm_num
      linarith [log_two_lt_d9]

lemma budget_exp (h : 0 < L) (hj : J ≤ 2^L) (B : R.Fits J) (q : State) :
    toll R (tilt L) (index L) J q ≤ exp (144 * L) := by
  have he : (J:ℝ) ≤ exp L :=
    le_trans (by exact_mod_cast hj : (J:ℝ) ≤ 2^L) (unit_exp L)
  have hc : (#(R.menu q):ℝ) ≤ exp L :=
    (by exact_mod_cast (B.2.2 q).1 : (#(R.menu q):ℝ) ≤ J).trans he
  have hp : 0 ≤ ∑ e ∈ R.menu q, divisorSum (index L) e.1 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => down_nn ..
  have hs : ∑ e ∈ R.menu q, divisorSum (index L) e.1 ≤ exp L * exp (132*L) := calc
    _ ≤ ∑ _ ∈ R.menu q, exp (132*L) := by
      apply sum_le_sum
      intro e hm
      have h₁ := (B.2.2 q).2 e hm
      exact rankin h hj h₁.1 h₁.2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (exp_pos _).le
  have ht := tilt_pos h
  unfold toll
  calc
    _ ≤ 1 + exp (8*L) * (exp L)^2 * (exp L * exp (132*L)) := by
      gcongr
      exact base_exp h
    _ = 1 + exp (143*L) := by
      rw [sq,← exp_add,← exp_add,← exp_add,← exp_add]
      ring_nf
    _ ≤ exp L * exp (143*L) := by
      have h₁ : 1 ≤ exp (143*L) := one_le_exp_iff.mpr (by positivity)
      have h₂ : 2 ≤ exp L := by
        linarith [Real.add_one_le_exp (L:ℝ),show (1:ℝ) ≤ L by exact_mod_cast h]
      nlinarith
    _ = _ := by rw [← exp_add]; ring_nf

end ShortGCD.Pivot
