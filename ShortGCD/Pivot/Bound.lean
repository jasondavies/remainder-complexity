module

public import ShortGCD.Pivot.Credit
public import ShortGCD.Pivot.Divisors

@[expose] public section

/-! # The size of the successful set
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

open Deterministic

variable {n k L J : ℕ} {R : Rules} {V : Finset State} {p : State}

lemma full_mass (h : 0 < L) (hp : Valid p) (hx : p.1 ≤ 2^n) :
    1 ≤ exp ((2 - tilt L)*n*log 2) * mass (tilt L) (index L) p := by
  have h₁ := tilt_pos h
  have h₂ := (fits_range h).nn
  have he : exp ((2 - tilt L)*n*log 2) =
      ((2^n:ℕ):ℝ)^(1+tilt L + index L) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,rpow_def_of_pos (by positivity),log_pow]
    unfold index
    ring_nf
  rw [he]
  refine le_trans (down_cancel (1+tilt L+index L) (2^n) (by positivity)).symm.le ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [down_add (by positivity : 0 < 2^n)]
  exact mul_le_mul (down_anti (by positivity) (hp.1.trans hp.2) hx)
    (down_anti h₂ hp.1 (hp.2.le.trans hx)) (down_nn ..) (down_nn ..)

/-- Each path may select its own entries at each step. In particular
the count already includes the union over all such selections. -/
theorem finite_count (h : 0 < L) (hj : J ≤ 2^L) (B : R.Fits J)
    (hv : ∀ p ∈ V, p.1 ≤ 2^n ∧ R.Hits k p) :
    (#V:ℝ) ≤ exp ((2-tilt L)*n*log 2 + 144*(k+1)*L) := by
  let K := exp (144*L)
  let a := exp ((2-tilt L)*n*log 2)
  have ha : 0 < a := exp_pos _
  have hk : 1 ≤ K := one_le_exp_iff.mpr (by positivity)
  have hk' : 0 < K := exp_pos _
  have H := fits_range h
  have hq (p) (hp : p ∈ V) : Credit R (toll R (tilt L) (index L) J) k p (K^k)⁻¹ :=
    (hv _ hp).2.credit hk (budget_exp h hj B) (by positivity)
      (mul_inv_cancel₀ (by positivity)).le (H.toll_ge R J)
  have hm := H.total (B.1.trans B.2.1) B.2.1 (r:=fun _ => (K^k)⁻¹) hq (fun _ _ => by positivity)
  have he : (8:ℝ)/tilt L ≤ K := by
    exact (base_exp h).trans (exp_le_exp.mpr (by linarith [show (0:ℝ) ≤ L by positivity]))
  calc
    _ = ∑ _ ∈ V, (1:ℝ) := by simp
    _ ≤ ∑ p ∈ V, a * K^k * ((K^k)⁻¹ * mass (tilt L) (index L) p) := by
      apply sum_le_sum
      intro p hp
      rw [mul_assoc,← mul_assoc (K^k),mul_inv_cancel₀ (by positivity),one_mul]
      exact full_mass h (hv p hp).2.valid (hv p hp).1
    _ ≤ a * K^k * K := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hm.trans he) (by positivity)
    _ = _ := by
      unfold a K
      rw [← exp_nat_mul,← exp_add,← exp_add]
      ring_nf

lemma rate {r : ℕ} (h : 0 < L) (hk : 4096 * (k+1) * L^2 ≤ n * bitLength L)
    (hr : 16 * r * L ≤ n * bitLength L) :
    (r:ℝ)*log 2 + ((2-tilt L)*n*log 2 + 144*(k+1)*L) ≤ 2*n*log 2 := by
  have h₀ := (show (0:ℝ) < L by exact_mod_cast h)
  have h₁ : 4096 * ((k:ℝ)+1) * L^2 ≤ n * (bitLength L:ℝ) := by exact_mod_cast hk
  have h₂ : 16 * (r:ℝ) * L ≤ n * (bitLength L:ℝ) := by exact_mod_cast hr
  have h₃ : 0 ≤ (4096:ℝ)*((k:ℝ)+1)*L^2 := by positivity
  have h₄ : (3:ℝ)/5 ≤ log 2 := by linarith [log_two_gt_d9]
  have h₅ := mul_le_mul_of_nonneg_right h₄ h₃
  have h₆ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ log 2 by linarith)
  have h₇ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ log 2 by linarith)
  unfold tilt
  field_simp
  linarith only [h₃,h₅,h₆,h₇]

theorem saving {r : ℕ} (h : 0 < L) (hj : J ≤ 2^L) (B : R.Fits J)
    (hv : ∀ p ∈ V, p.1 ≤ 2^n ∧ R.Hits k p)
    (hk : 4096 * (k+1) * L^2 ≤ n * bitLength L)
    (hr : 16 * r * L ≤ n * bitLength L) :
    2^r * #V ≤ 2^(2*n) := by
  have he (i : ℕ) : exp (i * log 2) = (2:ℝ)^i := by
    rw [exp_nat_mul,exp_log (by norm_num)]
  have hu := exp_le_exp.mpr (rate h hk hr)
  rw [exp_add,he,show (2:ℝ)*n = ((2*n:ℕ):ℝ) by push_cast; rfl,he] at hu
  have hc := (mul_le_mul_of_nonneg_left (finite_count h hj B hv)
    (by positivity : 0 ≤ (2:ℝ)^r)).trans hu
  exact_mod_cast hc

end ShortGCD.Pivot
