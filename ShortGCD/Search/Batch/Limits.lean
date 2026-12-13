module

public import ShortGCD.Search.Batch.Finite

@[expose] public section

/-! # Both randomized minimax constants
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Batch

open Query Function

open Filter Topology

variable {h n w : ℕ} {a y p : ℝ}

/-- Quantitative control relative to the full count of terms, using
only the elementary growth bounds on successive levels. -/
lemma finiteError_mul (h : ℕ) :
    finiteError h * (h+2) ≤ 204*(7+Nat.log 2 (h+2))*W (h+2) := by
  have hn := W_succ (h+1)
  have hc := Nat.div_mul_le_self (level (h+2)).card (h+2)
  have hd := Nat.mul_le_mul_left (100*(7+Nat.log 2 (h+2))) (prev (h+1))
  unfold finiteError
  nlinarith only [hd,hc,hn,Nat.zero_le (W (h+1)),Nat.zero_le (W (h+2)),
    Nat.zero_le (Nat.log 2 (h+2)*W (h+2))]

def error (n : ℕ) : ℝ := 204*(7+Real.logb 2 n)/n

lemma error_zero : Tendsto error atTop (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℕ => (7:ℝ)/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun x : ℕ => Real.logb 2 x / x) atTop (𝓝 0) :=
    Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  unfold error
  simpa [← add_div,mul_div_assoc] using (h₁.add h₂).const_mul (204:ℝ)

lemma Window.control (hy : Window h a y) (ha : 0 ≤ a) (ha' : a ≤ 2) (he : n = h+2) :
    a-error n ≤ y/W n ∧ y/W n ≤ a+error n := by
  have hn : 0 < n := by omega
  have hw := hn.trans_le (h_le_W n)
  have hv : 0 < (W n : ℝ) := by positivity
  have l : (Nat.log 2 n:ℝ) ≤ Real.logb 2 n := by
    have h₂ : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
    have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h₂
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at he
    exact he
  have hm : (W n:ℝ) = (W (h+1):ℝ) + (level (h+2)).card := by
    rw [he]
    exact_mod_cast W_succ (h+1)
  have hp : (n:ℝ)*W (h+1) ≤ 2*(W n:ℝ) := by
    rw [he]
    exact_mod_cast prev (h+1)
  have hx : (finiteError h:ℝ)*n ≤ 204*(7+(Nat.log 2 n:ℝ))*W n := by
    rw [he]
    exact_mod_cast finiteError_mul h
  have hh := mul_le_mul_of_nonneg_right l hv.le
  have hz := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n)) hv.le
  have he' := mul_le_mul_of_nonneg_left hp ha
  have hu := mul_le_mul_of_nonneg_right ha' hv.le
  have hb := mul_nonneg (mul_nonneg ha (Nat.cast_nonneg (α:=ℝ) (W (h+1))))
    (Nat.cast_nonneg (α:=ℝ) n)
  have h₁ := mul_le_mul_of_nonneg_right hy.1 (Nat.cast_nonneg (α:=ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_right hy.2 (Nat.cast_nonneg (α:=ℝ) n)
  rw [← show (W n:ℝ) - W (h+1) = (level (h+2)).card by linarith only [hm]] at h₁ h₂
  unfold error
  constructor <;> field_simp <;> linarith only [h₁,h₂,hx,hh,hz,he',hu,hb,hv]

lemma limit_of_window (f : ℕ → ℝ) (ha : 0 ≤ a) (ha' : a ≤ 2)
    (hf : ∀ h : ℕ, 0 < h → Window h a (f (h+2))) :
    Tendsto (fun n : ℕ => f n / W n) atTop (𝓝 a) := by
  have he : ∀ᶠ n in atTop,
      a-error n ≤ f n / W n ∧ f n / W n ≤ a+error n := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    rw [add_comm 2 m] at hn ⊢
    exact (hf m (by omega)).control ha ha' rfl
  have hl : Tendsto (fun n => a-error n) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).sub error_zero
  have hu : Tendsto (fun n => a+error n) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).add error_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

/-- The expected-cost constant is half the hard-budget constant.
The same assertion includes comparisons and zero tests alone. -/
theorem randomized (hw : w ≤ 1) (hp : 0 < p) (hp' : p ≤ 1) :
    Tendsto (fun n : ℕ => average w n p / W n) atTop (𝓝 (p*(w+1:ℝ)/2)) ∧
    Tendsto (fun n : ℕ => (strict w n p:ℝ) / W n) atTop (𝓝 (p*(w+1:ℝ))) := by
  have hl : 0 ≤ p*(w+1:ℝ) := by positivity
  have hr : p*(w+1:ℝ) ≤ 2 := by
    have : (w:ℝ) ≤ 1 := by exact_mod_cast hw
    exact (mul_le_of_le_one_left (by positivity) hp').trans (by linarith)
  constructor
  · have he := limit_of_window (fun n => 2*average w n p) hl hr
      (fun _ hh => (finite_bounds hw hh hp hp').1)
    have eq (n : ℕ) : 2*average w n p / W n / 2 = average w n p / W n := by ring
    simpa only [eq] using he.div_const 2
  exact limit_of_window (fun n => (strict w n p:ℝ)) hl hr
    (fun _ hh => (finite_bounds hw hh hp hp').2)

end Batch

end ShortGCD.Search
