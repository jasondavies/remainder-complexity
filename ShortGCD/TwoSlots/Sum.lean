module

public import Mathlib

@[expose] public section

/-! # Summing the cost of the quotient classes

No infinite-series estimates are needed. The denominator in one summand is
`q √q`. Removing the first summand and telescoping gives the factor three.
-/

namespace ShortGCD.TwoSlots

open Finset

open Real

noncomputable section

lemma step {n : ℕ} (hn : 0 < n) :
    1 / (((n+1:ℕ):ℝ)*√((n+1:ℕ):ℝ)) ≤
      2 / √(n:ℝ) - 2 / √((n+1:ℕ):ℝ) := by
  let s := √(n:ℝ)
  let t := √((n+1:ℕ):ℝ)
  have hs : 0 < s := by unfold s; positivity
  have ht : 0 < t := by unfold t; positivity
  have es : s^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have et : t^2 = ((n+1:ℕ):ℝ) := Real.sq_sqrt (by positivity)
  have diff : (t-s)*(t+s) = 1 := by
    push_cast at et
    nlinarith
  have hl : s ≤ t := by nlinarith
  change 1 / (((n+1:ℕ):ℝ)*t) ≤ 2 / s - 2 / t
  rw [← et]
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < t+s by positivity)
  nlinarith only [congrArg (fun z : ℝ => t^2*z) diff,
    mul_le_mul_of_nonneg_left hl hs.le,mul_le_mul_of_nonneg_right hl ht.le]

lemma reciprocal {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ∑ q ∈ Icc m n, (1 / ((q:ℝ)*√(q:ℝ))) ≤ 3 / √(m:ℝ) - 2 / √(n:ℝ) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [Icc_self,sum_singleton]
    field_simp
    norm_num
    exact_mod_cast (show 1 ≤ m from hm)
  | succ n hn ih =>
    rw [show Icc m (n+1) = insert (n+1) (Icc m n) by
      ext i
      simp only [mem_Icc,mem_insert]
      omega, sum_insert (by simp)]
    linarith [step (hm.trans_le hn)]

/-- The factor paid for branching on all quotients of a nonempty
history class, in units of the parent scale. -/
theorem quotient_sum {m n : ℕ} {H : ℝ} (hm : 0 < m) (hmn : m ≤ n) (hH : 0 ≤ H) :
    ∑ q ∈ Icc m n, √(4*m*H/q)/(q:ℝ) ≤ 6*√H := by
  have hp : 0 < √(m:ℝ) := by positivity
  calc
    _ = 2*√(m:ℝ)*√H * ∑ q ∈ Icc m n, (1 / ((q:ℝ)*√(q:ℝ))) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro q hq
      rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num)]
      rw [show √(4:ℝ) = 2 by norm_num]
      ring
    _ ≤ 2*√(m:ℝ)*√H * (3 / √(m:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (reciprocal hm hmn).trans (sub_le_self _ (by positivity))
    _ = _ := by field_simp; ring

end
end ShortGCD.TwoSlots
