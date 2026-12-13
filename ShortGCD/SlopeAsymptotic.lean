module

public import ShortGCD.SlopeGrid

@[expose] public section

/-! # Almost-all lower bound on each grid

The exponential rate of the relative-slope envelope gives the coefficient
5 / log₂(5/2). For every smaller coefficient there is a stretched exponential
saving in log a, even counting noncoprime inputs.
-/

namespace ShortGCD.Slope
open Filter Real Finset
noncomputable section

lemma rate_log : log rate = log (5/2) / 5 := by
  have h := congrArg Real.log rate_fifth
  rw [Real.log_pow] at h
  norm_num at h
  linarith

lemma log_rate_pos : 0 < log rate := Real.log_pos (by linarith [rate_lower])

/-- A single size inequality suffices, including for small first inputs where
the estimate follows just by counting all numerators. -/
theorem card_of_budget {A : ℝ} (a k : ℕ) (ha : 0 < a)
    (hs : A * (672 * rate^(k+4)) ≤ log a) :
    exp A * (((grid a).filter fun b => G a b ≤ k).card:ℝ) ≤
      (Nat.log 2 a + (1:ℝ)) * (50+4*(factor k:ℝ)) * a := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  by_cases hA : 2 ≤ A
  · let K := ceiling A k 2
    have hl : A ≤ K := ceiling_lower (by linarith) _ _
    have hK : 8*K ≤ log a := by
      apply le_trans _ hs
      unfold K
      linarith [ceiling_upper (by linarith : 0 ≤ A) k]
    apply card_short (Z := 2*exp K*exp K) a k ha hA le_rfl le_rfl
    calc exp A*(2*exp K*exp K)^2 ≤ exp A*(exp 2*exp K*exp K)^2 := by
           have h : 2 ≤ exp 2 := big_exp le_rfl
           gcongr
         _ = exp (A+2*(2+K+K)) := by
           rw [← exp_add, ← exp_add, sq, ← exp_add, ← exp_add, two_mul]
         _ ≤ exp (log a) := exp_le_exp.mpr (by linarith)
         _ = _ := exp_log ha'
  · have he : exp A ≤ 50 := by
      apply le_trans (exp_le_exp.mpr
        (show A ≤ (4:ℕ)*log 2 by norm_num; linarith [Real.log_two_gt_d9]))
      rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
      norm_num
    have hu : exp A ≤ (Nat.log 2 a + (1:ℝ)) * (50+4*(factor k:ℝ)) := by
      apply he.trans
      apply le_trans _ (le_mul_of_one_le_left (by positivity) (by simp))
      simp
    have hc : ((grid a).filter fun b => G a b ≤ k).card ≤ a := by
      apply (card_filter_le _ _).trans
      simp [grid]
    exact mul_le_mul hu (Nat.cast_le.mpr hc) (by positivity) (by positivity)

/-- At fixed cost k the saving in the exponent is an absolute constant
times rate⁻ᵏ. The bound holds simultaneously for all a and k. -/
theorem card_power (a k : ℕ) (ha : 0 < a) :
    (((grid a).filter fun b => G a b ≤ k).card:ℝ) ≤
      (Nat.log 2 a + (1:ℝ)) * (50+4*(factor k:ℝ)) *
        (a:ℝ)^(1 - 1/(672*rate^(k+4)) : ℝ) := by
  let L := 672*rate^(k+4)
  have hL : 0 < L := by unfold L; have := rate_one; positivity
  have h := card_of_budget (A := log a / L) a k ha (div_mul_cancel₀ _ hL.ne').le
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  apply le_of_mul_le_mul_left _ (exp_pos (log a / L))
  refine h.trans_eq ?_
  rw [mul_left_comm (exp _), Real.rpow_def_of_pos ha', ← exp_add]
  congr 1
  rw [show log a / L + log a * (1 - 1 / (672*rate^(k+4))) = log a by unfold L; ring,
    exp_log ha']

/-- An explicit bound for the number of candidate histories at one scale. -/
lemma factor_bound (k : ℕ) : 50 + 4*(factor k:ℝ) ≤ exp (60*((k:ℝ)+3)^2) := by
  let x := (k:ℝ)+3
  have hx : 3 ≤ x := by unfold x; simp
  have hb : (branching k:ℝ) ≤ exp (6+2*x) := by
    have he : (branching k:ℝ) ≤ 6 * x^2 := by
      unfold branching x
      push_cast
      nlinarith
    rw [exp_add, two_mul, exp_add]
    have hu : x ≤ exp x := by linarith [add_one_le_exp x]
    apply he.trans
    rw [sq]
    have h6 : 6 ≤ exp 6 := by linarith [add_one_le_exp 6]
    have := show 0 ≤ x by linarith
    gcongr
  have hf : (factor k:ℝ) ≤ exp (((k:ℝ)+1)*(6+2*x)+x) := by
    rw [exp_add,add_mul,one_mul,exp_add,exp_nat_mul]
    unfold factor
    push_cast
    rw [pow_succ]
    have hh : (k:ℝ)+3 ≤ exp x := by change x ≤ _; linarith [add_one_le_exp x]
    gcongr
  let y := ((k:ℝ)+1)*(6+2*x)+x
  have hy : 1 ≤ exp y := one_le_exp_iff.mpr (by unfold y x; positivity)
  have he : 50+4*(factor k:ℝ) ≤ 54 * exp y := by change (factor k:ℝ) ≤ exp y at hf; linarith
  apply he.trans
  calc 54 * exp y ≤ exp 54 * exp y := by gcongr; linarith [add_one_le_exp 54]
       _ = exp (54+y) := (exp_add _ _).symm
       _ ≤ _ := exp_le_exp.mpr (by unfold y x; nlinarith)

lemma scales_bound {a : ℕ} (ha : 1 ≤ (a:ℝ)) {x : ℝ} (hx : 1 ≤ x) (he : log a = exp x) :
    (Nat.log 2 a : ℝ) + 1 ≤ exp (4*x) := by
  have hu : (Nat.log 2 a : ℝ) ≤ logb 2 a := by
    have hf := Nat.floor_le (show 0 ≤ logb 2 (a:ℝ) from Real.logb_nonneg (by norm_num) ha)
    have hh := Real.natFloor_logb_natCast 2 a
    norm_num at hh
    rwa [hh] at hf
  rw [Real.logb, he, le_div_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < log 2)] at hu
  have ht : (Nat.log 2 a:ℝ) ≤ 2*exp x := by nlinarith [Real.log_two_gt_d9]
  rw [show 4*x = x+3*x by ring, exp_add]
  nlinarith [add_one_le_exp (3*x),add_one_le_exp x]

lemma eventually_poly_exp {d : ℝ} (hd : 0 < d) (C : ℝ) (i : ℕ) :
    ∀ᶠ x : ℝ in atTop, C*x^i ≤ exp (d*x) := by
  have h := (Real.tendsto_exp_div_pow_atTop i).comp
    (tendsto_id.const_mul_atTop hd)
  filter_upwards [h.eventually (eventually_ge_atTop (C/d^i)), eventually_gt_atTop (0:ℝ)]
    with x he hx
  change C / d^i ≤ exp (d*x) / (d*x)^i at he
  rw [le_div_iff₀ (by positivity : 0 < (d*x)^i), mul_pow, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity)] at he
  exact he

/-- The available size suffices once the logarithmic budget and the
exceptional-set exponent have sum strictly less than one. -/
lemma eventually_size {c η : ℝ} (hη : 0 < η) (hs : η + c * log rate < 1) :
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, (k:ℝ) ≤ c*x →
      2 * exp (η*x) * (672 * rate^(k+4)) ≤ exp x ∧
        4*x+60*((k:ℝ)+3)^2 ≤ exp (η*x) := by
  let d := 1-(η+c*log rate)
  have hd : 0 < d := by unfold d; linarith
  have hp : 0 < rate := by linarith [rate_one]
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_poly_exp hd (1344*rate^4) 0,
    eventually_poly_exp hη (4+60*(c+3)^2) 2] with x hx h1 h2
  intro k hk
  constructor
  · have hh : rate^k ≤ exp ((c*x)*log rate) := by
      conv_lhs => rw [← exp_log hp, ← exp_nat_mul]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk log_rate_pos.le)
    rw [pow_zero,mul_one] at h1
    calc 2 * exp (η*x) * (672 * rate^(k+4)) =
            1344 * rate^4 * (exp (η*x) * rate^k) := by rw [pow_add]; ring
         _ ≤ exp (d*x) * (exp (η*x) * exp ((c*x)*log rate)) := by gcongr
         _ = exp x := by rw [← exp_add, ← exp_add]; congr 1; unfold d; ring
  · have hle : (k:ℝ)+3 ≤ (c+3)*x := by linarith
    nlinarith [pow_le_pow_left₀ (by positivity) hle 2]

/-- A quantitative estimate with arbitrary slack between the two exponents. -/
theorem eventually_card_nat {c η : ℝ} (hη : 0 < η)
    (hs : η + c * log rate < 1) :
    ∀ᶠ a : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ c*log (log a) →
      (((grid a).filter fun b => G a b ≤ k).card : ℝ) ≤
        a * exp (-((log a)^η)) := by
  have hh := tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hh.eventually (eventually_size hη hs), hh.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with a he hx ha
  intro k hk
  let x := log (log a)
  let A := 2 * exp (η*x)
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hp := log_pos ha'
  obtain ⟨hsiz,hf⟩ := he k hk
  have hb := card_of_budget (A := A) a k (by omega) (hsiz.trans_eq (exp_log hp))
  have hsc := scales_bound ha'.le (show 1 ≤ x from hx) (exp_log hp).symm
  have ht : (Nat.log 2 a + (1:ℝ)) * (50 + 4*(factor k:ℝ)) ≤ exp (exp (η*x)) := by
    apply (mul_le_mul hsc (factor_bound k) (by positivity) (exp_pos _).le).trans
    rw [← exp_add]
    exact exp_le_exp.mpr hf
  apply le_of_mul_le_mul_left _ (exp_pos A)
  apply hb.trans
  apply (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg a)).trans_eq
  have hr : (log a)^η = exp (η*x) := by rw [mul_comm, Real.exp_mul]; simp [x,exp_log hp]
  rw [hr, mul_left_comm (exp A), ← exp_add, show A + -exp (η*x) = exp (η*x) by unfold A; ring,
    mul_comm]

def coefficient : ℝ := 5 / logb 2 (5/2)

lemma coefficient_eq : coefficient = log 2 / log rate := by
  rw [coefficient, Real.logb, rate_log, div_div_eq_mul_div]
  ring

lemma coefficient_pos : 0 < coefficient := by
  rw [coefficient_eq]
  exact div_pos (by linarith [log_two_gt_d9]) log_rate_pos

/-- For any smaller leading coefficient, the proportion of exceptions on
every grid tends to zero with a stretched exponential bound in ln a. -/
theorem eventually_card_short {ε : ℝ} (hε : 0 < ε) (he : ε < coefficient) :
    ∀ᶠ a : ℕ in atTop,
      (((grid a).filter fun b => (G a b : ℝ) ≤
        (coefficient-ε)*logb 2 (logb 2 a)).card : ℝ) ≤
      a * exp (-((log a)^(ε/(2*coefficient)))) := by
  let c := (coefficient - 3*ε/4)/log 2
  let η := ε/(2*coefficient)
  have h2 : 0 < log 2 := by linarith [log_two_gt_d9]
  have hc : 0 < c := div_pos (by linarith) h2
  have hη : 0 < η := div_pos hε (by linarith [coefficient_pos])
  have hrel : c*log rate = (coefficient-3*ε/4)/coefficient := by
    unfold c
    rw [coefficient_eq, div_div_eq_mul_div]
    ring
  have hs : η + c*log rate < 1 := by
    rw [hrel]
    unfold η
    have hco := coefficient_pos
    field_simp
    linarith
  have hl := tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlim := hl.const_mul_atTop (show 0 < ε/4 by linarith)
  filter_upwards [eventually_card_nat hη hs, eventually_gt_atTop 1,
    hl.eventually (eventually_ge_atTop 0),
    hlim.eventually (eventually_ge_atTop (-(coefficient-ε)*log (log 2)))] with a h ha hx hu
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hlog := log_pos ha'
  have hupper : (coefficient-ε)*logb 2 (logb 2 a) ≤ c*log (log a) := by
    change -(coefficient-ε)*log (log 2) ≤ ε/4*log (log a) at hu
    unfold c
    rw [Real.logb, Real.logb, Real.log_div hlog.ne' h2.ne', ← mul_div_assoc, div_mul_eq_mul_div]
    apply (div_le_div_iff_of_pos_right h2).mpr
    linarith
  have hle := Nat.floor_le (mul_nonneg hc.le (show 0 ≤ log (log a) from hx))
  apply le_trans _ (h _ hle)
  apply Nat.cast_le.mpr
  exact card_le_card (fun _ hb => mem_filter.mpr ⟨(mem_filter.mp hb).1,
    Nat.le_floor ((mem_filter.mp hb).2.trans hupper)⟩)

end
end ShortGCD.Slope
