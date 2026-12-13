module

public import Mathlib

@[expose] public section

/-! # An integer polynomial for rounding the exponential

Write x = c a / S. Clearing the denominators in a Taylor sum
gives a polynomial in the integer a. A uniform absolute error
below one quarter suffices for our application.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset Polynomial

variable {x : ℝ} {a M c S h n : ℕ}

def taylor (x : ℝ) (n : ℕ) := ∑ j ∈ range n, x^j / j.factorial

lemma tail (hx : 0 ≤ x) (h : x / (n.succ:ℝ) ≤ 1/2) :
    |Real.exp x - taylor x n| ≤ x^n / n.factorial * 2 := by
  have h' : ‖(x:ℂ)‖ / (n.succ:ℝ) ≤ 1/2 := by simpa [abs_of_nonneg hx] using h
  have hh := Complex.exp_bound' h'
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  unfold taylor
  push_cast
  simpa [abs_of_nonneg hx] using hh

lemma factorial_lower (h : ℕ) : h^h ≤ (2*h).factorial := by
  calc
    _ ≤ (2*h+1-h)^h := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2*h).descFactorial h := Nat.pow_sub_le_descFactorial ..
    _ ≤ _ := by
      have ht := Nat.factorial_mul_descFactorial (by omega : h ≤ 2*h)
      rw [← ht]
      exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

def steps (M : ℕ) := 2*(4*M^2)

theorem taylor_bound (hx : 0 ≤ x) (hb : x ≤ (M:ℝ)) (hm : 1 ≤ M) :
    |Real.exp x - taylor x (steps M)| ≤ 1/8 := by
  let h := 4*M^2
  have hh : 2 ≤ h := by unfold h; nlinarith
  have h₁ : 2*M ≤ (2*h).succ := by unfold h; nlinarith
  have h₂ : x / ((2*h).succ:ℝ) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (2:ℝ)*M ≤ (2*h).succ by exact_mod_cast h₁]
  apply (tail hx h₂).trans
  have h₃ : (M:ℝ)^(2*h) * 16 ≤ (2*h).factorial := by
    have h₄ : M^(2*h) * 16 ≤ (2*h).factorial := by
      apply le_trans _ (factorial_lower h)
      have he : h^h = 4^h * (M^2)^h := mul_pow 4 (M^2) h
      rw [he, pow_mul,mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 4) hh)
    exact_mod_cast h₄
  have h₅ := pow_le_pow_left₀ hx hb (2*h)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

def coefficient (c S n j : ℕ) := n.factorial/j.factorial * S^(n-j) * c^j

def series (c S n : ℕ) := ∑ j ∈ range n, C (coefficient c S n j) * X^j

def denominator (S n : ℕ) := n.factorial*S^n

theorem degree_series : (series c S n).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le ..).trans ((natDegree_X_pow j).le.trans (mem_range.mp hj).le)

theorem bound_series (hc : 1 ≤ c) (hs : 1 ≤ S) :
    (series c S n).eval 1 ≤ n * denominator S n * c^n := by
  rw [series, eval_finsetSum, mul_assoc]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow,mul_one]
  apply le_trans (sum_le_sum (g:=fun _ => denominator S n * c^n) ?_)
  · simp
  intro j hj
  unfold coefficient denominator
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.div_le_self ..)
    (Nat.pow_le_pow_right hs (Nat.sub_le ..))) (Nat.pow_le_pow_right hc (mem_range.mp hj).le)

lemma term_eq {j : ℕ} (hj : j ≤ n) (hs : 0 < S) :
    (coefficient c S n j : ℝ) * (a:ℝ)^j / denominator S n =
      ((c:ℝ)*a/S)^j / j.factorial := by
  have h₁ : ((n.factorial/j.factorial:ℕ):ℝ) * j.factorial = n.factorial := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj)
  have h₂ : (S:ℝ)^(n-j) * S^j = (S:ℝ)^n := by rw [← pow_add,Nat.sub_add_cancel hj]
  rw [coefficient,denominator,div_pow,mul_pow]
  push_cast
  field_simp
  linear_combination (c:ℝ)^j * (a:ℝ)^j * (S:ℝ)^(n-j) * S^j * h₁ +
    (c:ℝ)^j * (a:ℝ)^j * n.factorial * h₂

theorem eval_series (a c n : ℕ) (hs : 0 < S) :
    ↑((series c S n).eval a) / denominator S n = taylor ((c:ℝ)*a/S) n := by
  rw [series, eval_finsetSum,taylor]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  push_cast
  rw [sum_div]
  exact sum_congr rfl fun _ hj => term_eq (mem_range.mp hj).le hs

theorem round_approx {r d F : ℕ} (hd : 0 < d) (h : |(F:ℝ) - (r:ℝ)/d| ≤ 1/4) :
    (2*r+d)/(2*d) = F := by
  have h₀ : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨ha,hb⟩ := abs_le.mp h
  have h₁ := mul_le_mul_of_nonneg_right ha h₀.le
  have h₂ := mul_le_mul_of_nonneg_right hb h₀.le
  rw [sub_mul,div_mul_cancel₀ _ h₀.ne'] at h₁ h₂
  apply Nat.div_eq_of_lt_le
  · exact_mod_cast (show (F:ℝ)*(2*d) ≤ 2*r+d by linarith)
  · exact_mod_cast (show 2*(r:ℝ)+d < (F+1:ℝ)*(2*d) by linarith)

lemma exp_error {F : ℕ} (hf : 0 < F) (hl : x ≤ Real.log F)
    (hu : F*(Real.log F - x) ≤ 1/8) : |(F:ℝ) - Real.exp x| ≤ 1/8 := by
  have hp : (0:ℝ) < F := by exact_mod_cast hf
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_log hp] at he
  rw [abs_of_nonneg (by linarith : 0 ≤ (F:ℝ) - Real.exp x)]
  have h := Real.one_sub_le_exp_neg (Real.log F - x)
  rw [neg_sub, Real.exp_sub,Real.exp_log hp,le_div_iff₀ hp] at h
  linarith

theorem exact_product {F : ℕ} (hf : 0 < F) (hm : 1 ≤ M) (hs : 0 < S)
    (hl : (c:ℝ)*a/S ≤ Real.log F) (hb : Real.log F ≤ M)
    (hu : F*(Real.log F - c*a/S) ≤ 1/8) :
    let n := steps M
    let d := denominator S n
    (2 * (series c S n).eval a + d)/(2*d) = F := by
  let n := steps M
  let d := denominator S n
  have hd : 0 < d := by unfold d denominator; positivity
  apply round_approx hd
  rw [eval_series _ _ _ hs]
  have hh := taylor_bound (by positivity) (hl.trans hb) hm
  linarith [abs_sub_le (F:ℝ) (Real.exp (c*a/S)) (taylor (c*a/S) n),
    exp_error hf hl hu]

end ShortGCD.Packed
