module

public import ShortGCD.Search.Graphs
public import ShortGCD.Search.Programs

@[expose] public section

/-! # Sharp asymptotic cost of finding a generation of size at most h

The minimax cost with the zero test alone is asymptotic to twice
the exact comparison cost. All internal calls, table allocations
and tests are free here. The number of remainders counts.
-/

namespace ShortGCD.Search

variable {h n : ℕ}

/-- A bound on the number of rounds of merge sort for the early terms. -/
def rounds (h : ℕ) := 2+(h+2)*(6+Nat.log 2 (h+2))

lemma enough (h : ℕ) : (terms h).card ≤ 2^rounds h := by
  let n := h+2
  have hn : 0 < n := Nat.succ_pos _
  have he : 18*n ≤ 2^(6+Nat.log 2 n) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ] at this
    rw [pow_add]
    omega
  have hb : W h ≤ 2*(18*n)^n := by
    rw [mul_pow]
    exact (W_upper h).trans (Nat.mul_le_mul_left _ ((level_rate h).trans
      (Nat.mul_le_mul_left _ (Nat.factorial_le_pow _))))
  have hp : 0 < (18*n)^n := by positivity
  rw [terms_card,rounds,pow_add]
  calc
    W h + 2 ≤ 2^2 * (18*n)^n := by omega
    _ ≤ 2^2 * (2^(6+Nat.log 2 n))^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)
    _ = _ := by rw [← pow_mul,Nat.mul_comm (6+Nat.log 2 n)]

lemma prev (h : ℕ) : (h+1)*W h ≤ 2*W (h+1) := by
  rw [W_succ]
  have := earlier h
  omega

lemma overhead (hh : 0 < h) :
    budget h (rounds h) ≤ 2*W (h+2) + 30*(7+Nat.log 2 (h+2))*W (h+1) := by
  let A := 7+Nat.log 2 (h+2)
  have hw := h_le_W h
  have hv := h_le_W (h+1)
  have hh' : (terms h).card ≤ 3*W h := by rw [terms_card]; omega
  have hp : (h+2)*W h ≤ 4*W (h+1) := by
    have he := Nat.mul_le_mul_right (W h) (show h+2 ≤ 2*(h+1) by omega)
    have := prev h
    nlinarith
  have hr : rounds h ≤ (h+2)*A := by
    unfold rounds A
    nlinarith
  have ht : 2*rounds h*(terms h).card ≤ 24*A*W (h+1) := by
    calc
      _ ≤ 2*((h+2)*A)*(3*W h) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hh'
      _ = 6*A*((h+2)*W h) := by ring
      _ ≤ 6*A*(4*W (h+1)) := Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  have ha : W (h+1) ≤ A*W (h+1) :=
    Nat.le_mul_of_pos_left _ (by unfold A; omega)
  unfold budget
  change _ ≤ 2*W (h+2)+30*A*W (h+1)
  nlinarith

lemma two_sided (hh : 0 < h) :
    2*W (h+2) ≤ optimum (h+2) + W (h+1) ∧
    optimum (h+2) ≤ 2*W (h+2) + 30*(7+Nat.log 2 (h+2))*W (h+1) := by
  obtain ⟨hl,hu⟩ := sandwich (enough h)
  refine ⟨?_,hu.trans (overhead hh)⟩
  have : W (h+2) = W (h+1) + (level (h+2)).card := W_succ _
  omega

theorem error (hn : 3 ≤ n) :
    2*W n*n ≤ optimum n*n + 60*(7+Nat.log 2 n)*W n ∧
    optimum n*n ≤ 2*W n*n + 60*(7+Nat.log 2 n)*W n := by
  obtain ⟨h,rfl⟩ : ∃ h, n = h+2 := ⟨n-2,by omega⟩
  obtain ⟨hl,hu⟩ := two_sided (show 0 < h by omega)
  have he : (h+2)*W (h+1) ≤ 2*W (h+2) := prev (h+1)
  let A := 7+Nat.log 2 (h+2)
  have ha : W (h+2) ≤ A*W (h+2) :=
    Nat.le_mul_of_pos_left _ (by unfold A; omega)
  constructor
  · have ht := Nat.mul_le_mul_right (h+2) hl
    change _ ≤ _ + 60*A*W (h+2)
    nlinarith
  calc
    _ ≤ (2*W (h+2) + 30*A*W (h+1))*(h+2) := Nat.mul_le_mul_right _ hu
    _ = 2*W (h+2)*(h+2) + 30*A*((h+2)*W (h+1)) := by ring
    _ ≤ 2*W (h+2)*(h+2) + 30*A*(2*W (h+2)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _
    _ = 2*W (h+2)*(h+2) + 60*A*W (h+2) := by ring

open Filter Topology

private noncomputable def slack (n : ℕ) : ℝ := 60*((7:ℝ)+Real.logb 2 n)/n

private lemma tends : Tendsto slack atTop (𝓝 0) := by
  have h₁ : Tendsto (fun x : ℕ => (7:ℝ)/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun x : ℕ => Real.logb 2 x / x) atTop (𝓝 0) :=
    Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  unfold slack
  simpa [← add_div,mul_div_assoc] using (h₁.add h₂).const_mul (60:ℝ)

private lemma close (hn : 3 ≤ n) :
    2-slack n ≤ optimum n / (W n:ℝ) ∧ optimum n / (W n:ℝ) ≤ 2+slack n := by
  have hn' : 0 < n := by omega
  have ha : 0 < W n := hn'.trans_le (h_le_W n)
  have hp : 0 < (W n:ℝ) := by positivity
  have hl : (Nat.log 2 n:ℝ) ≤ Real.logb 2 (n:ℝ) := by
    have hh : (2:ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn'.ne'
    have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hh
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at he
    exact he
  obtain ⟨h₁,h₂⟩ := error hn
  have h₃ : 2*(W n:ℝ)*n ≤ (optimum n:ℝ)*n + 60*(7+(Nat.log 2 n:ℝ))*W n := by
    exact_mod_cast h₁
  have h₄ : (optimum n:ℝ)*n ≤ 2*(W n:ℝ)*n + 60*(7+(Nat.log 2 n:ℝ))*W n := by
    exact_mod_cast h₂
  have ht := mul_le_mul_of_nonneg_right hl hp.le
  unfold slack
  constructor <;> field_simp <;> linarith

/-- **Asymptotic minimax theorem.** The optimum ranges over all
finite deterministic recursive algorithms in the remainder and
zero-test vocabulary. The denominator is the exact optimum with
free comparisons on the promised domain. -/
theorem ratio :
    Tendsto (fun h : ℕ => optimum h / (W h : ℝ)) atTop (𝓝 2) := by
  have hl : Tendsto (fun n => 2-slack n) atTop (𝓝 2) :=
    by simpa using (tendsto_const_nhds (x := (2:ℝ))).sub tends
  have hu : Tendsto (fun n => 2+slack n) atTop (𝓝 2) :=
    by simpa using (tendsto_const_nhds (x := (2:ℝ))).add tends
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_ge_atTop 3] with n hn using (close hn).1
  · filter_upwards [eventually_ge_atTop 3] with n hn using (close hn).2

end ShortGCD.Search
