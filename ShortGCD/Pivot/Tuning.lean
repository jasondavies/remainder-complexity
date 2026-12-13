module

public import ShortGCD.Pivot.Divisors

@[expose] public section

/-! # Subpolynomial cost per fixed instruction
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

open Deterministic

variable {L H J A : ℕ} {S : Finset ℕ}

structure Precision (L H : ℕ) : Prop where
  pos : 1 ≤ H
  size : H^4 ≤ L

namespace Precision

variable (h : Precision L H)
include h

lemma large : 1 ≤ L := (one_le_pow₀ h.pos).trans h.size

lemma small : (H:ℝ)^2 ≤ √(L:ℝ) := by
  rw [Real.le_sqrt (by positivity) (by positivity),← pow_mul]
  exact_mod_cast h.size

lemma prod : (H:ℝ) * √(L:ℝ) ≤ L := by
  have hh : (H:ℝ) ≤ (H:ℝ)^2 := by
    have he : (1:ℝ) ≤ H := by exact_mod_cast h.pos
    nlinarith
  exact (mul_le_mul_of_nonneg_right (hh.trans h.small) (sqrt_nonneg _)).trans_eq
    (mul_self_sqrt (by positivity))

lemma root_log :
    √(2*(L:ℝ)) * log (8*L) ≤ 12*L/H := by
  have h₁ : (0:ℝ) < H := by exact_mod_cast h.pos
  have h₂ : (0:ℝ) < L := by exact_mod_cast h.large
  have he : log (8*L) ≤ 2*((H:ℝ)+√(8*L)/H) := by
    have ht := log_le_self (by positivity : (0:ℝ) ≤ √(8*L)/H)
    rw [Real.log_div (by positivity) h₁.ne',log_sqrt (by positivity)] at ht
    linarith [log_le_self h₁.le]
  apply (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans
  rw [le_div_iff₀ h₁]
  have hb : √(2*(L:ℝ)) * (H:ℝ)^2 ≤ 2*L := by
    apply le_trans (mul_le_mul_of_nonneg_left h.small (sqrt_nonneg _))
    apply le_trans _ (mul_self_sqrt (by positivity : (0:ℝ) ≤ 2*L)).le
    gcongr
    linarith
  have hc : √(2*(L:ℝ))*√(8*L) = 4*L := by
    rw [← sqrt_mul (by positivity),show 2*(L:ℝ)*(8*L)=(4*L)^2 by ring,
      sqrt_sq (by positivity)]
  rw [show √(2*(L:ℝ)) * (2*((H:ℝ)+√(8*L)/H)) * H =
    2*√(2*(L:ℝ)) * (H:ℝ)^2 + 2*(√(2*L)*√(8*L)) by field_simp]
  linarith

lemma price :
    8 / tilt L ≤ exp (16*L/H) := by
  have h₁ : (0:ℝ) < H := by exact_mod_cast h.pos
  have h₂ : (0:ℝ) < L := by exact_mod_cast h.large
  have ht : (1:ℝ) ≤ bitLength L := by exact_mod_cast bitLength_pos L
  calc
    _ ≤ 64*(L:ℝ) := by
      rw [div_le_iff₀ (tilt_pos h.large),tilt]
      field_simp
      linarith
    _ ≤ exp (16*L/H) := by
      rw [log_le_iff_le_exp (by positivity : (0:ℝ) < 64*L) |>.symm,le_div_iff₀ h₁]
      have hh := log_le_self (by positivity : (0:ℝ) ≤ √(64*L))
      rw [log_sqrt (by positivity),sqrt_mul (by positivity),
        show √(64:ℝ) = 8 by norm_num] at hh
      nlinarith [h.prod]

lemma unit : (1:ℝ) ≤ (L:ℝ)/H := by
  have hh : H ≤ L := (show H ≤ H^4 by
    simpa using Nat.pow_le_pow_right h.pos (show 1 ≤ 4 by decide)).trans h.size
  exact (one_le_div (by exact_mod_cast h.pos : (0:ℝ) < H)).mpr (by exact_mod_cast hh)

lemma divisor (hj : J ≤ 2^L) (ha : 0 < A) (hu : A ≤ 2^J) :
    divisorSum (index L) A ≤ exp (200 * L / H) := by
  have hs := prime_estimate h.large (S:=A.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    ((factors_card ha hu).trans hj)
  refine (divisor_bound (index_ge h.large) ha).trans (exp_le_exp.mpr ?_)
  have he := h.root_log
  rw [mul_div_assoc] at he ⊢
  linarith [h.unit]

end Precision

end ShortGCD.Pivot
