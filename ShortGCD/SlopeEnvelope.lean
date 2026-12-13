module

public import Mathlib

@[expose] public section

/-! # Growth of the peak relative slope with one-call lookahead

The coordinates p, l and u are upper bounds on three natural logarithms.
They describe the peak relative slope, the reciprocal minimum and the
reciprocal minimum including all positive outputs one call away.
-/

namespace ShortGCD.Slope

noncomputable def rate : ℝ := (5/2 : ℝ) ^ (1/5 : ℝ)

lemma rate_fifth : rate ^ 5 = 5/2 := by
  unfold rate
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num

lemma rate_lower : 7/6 ≤ rate := by
  have h : (7/6 : ℝ)^5 ≤ rate^5 := by rw [rate_fifth]; norm_num
  exact le_of_not_gt fun hh => h.not_gt (pow_lt_pow_left₀ hh (by unfold rate; positivity) (by decide))

lemma rate_one : 1 ≤ rate := by linarith [rate_lower]

lemma rate_spec (r : ℕ) : 1 + (r:ℝ)/2 ≤ rate^(r+2) := by
  by_cases h : r ≤ 3
  · have hh : (1 + (r:ℝ)/2)^5 ≤ (rate^(r+2))^5 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, rate_fifth]
      interval_cases r <;> norm_num
    exact le_of_not_gt fun hn => hh.not_gt (pow_lt_pow_left₀ hn
      (pow_nonneg (by linarith [rate_one]) _) (by decide))
  · induction r, show 4 ≤ r by omega using Nat.le_induction with
    | base =>
      have hh : (1 + ((4:ℕ):ℝ)/2)^5 ≤ (rate^(4+2))^5 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, rate_fifth]
        norm_num
      exact le_of_not_gt fun hn => hh.not_gt (pow_lt_pow_left₀ hn
        (pow_nonneg (by linarith [rate_one]) _) (by decide))
    | succ r hr ih =>
      have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
      rw [show r.succ + 2 = r+2+1 by omega, pow_succ, Nat.cast_succ]
      have hp := mul_le_mul (ih (by omega)) rate_lower (by norm_num)
        (pow_nonneg (by linarith [rate_one]) _)
      linarith

/-- The subtraction leaves enough room for additive errors at every step
without introducing a polynomial factor in the number of steps. -/
noncomputable def ceiling (A : ℝ) (n r : ℕ) : ℝ :=
  (84 * rate^n - 72) * A * rate^(r+2)

lemma coeff_lower (n : ℕ) : 12 ≤ 84 * rate^n - 72 := by
  linarith [one_le_pow₀ rate_one (n := n)]

lemma ceiling_lower {A : ℝ} (hA : 0 ≤ A) (n r : ℕ) : A ≤ ceiling A n r := by
  unfold ceiling
  apply le_trans (le_mul_of_one_le_left hA (show 1 ≤ 84 * rate^n - 72 by linarith [coeff_lower n]))
  exact le_mul_of_one_le_right (mul_nonneg (by linarith [coeff_lower n]) hA)
    (one_le_pow₀ rate_one)

lemma ceiling_upper {A : ℝ} (hA : 0 ≤ A) (k : ℕ) :
    ceiling A k 2 ≤ 84 * A * rate^(k+4) := by
  unfold ceiling
  rw [pow_add rate k 4]
  have h := mul_nonneg hA (pow_nonneg (zero_le_one.trans rate_one) 4)
  norm_num
  nlinarith

/-- Two families of linear inequalities replace the matrix product. -/
structure Envelope (A : ℝ) (n : ℕ) (p l u : ℝ) : Prop where
  nonneg : 0 ≤ l
  prior : l ≤ u
  next : u ≤ p/2+4*A
  now : ∀ r : ℕ, p + r*l ≤ ceiling A n r
  later : ∀ r : ℕ, p + r*u ≤ ceiling A n (r+1)

lemma ceiling_mono {A : ℝ} (hA : 0 ≤ A) {n m r s : ℕ} (hn : n ≤ m) (hr : r ≤ s) :
    ceiling A n r ≤ ceiling A m s := by
  unfold ceiling
  have := rate_one
  have hc : 0 ≤ 84 * rate^m - 72 := by linarith [coeff_lower m]
  gcongr

lemma room {A : ℝ} (hA : 0 ≤ A) (n r : ℕ) :
    ceiling A n (r+1) + (6+6*r)*A ≤ ceiling A (n+1) r := by
  have h : 6+6*(r:ℝ) ≤ (72*rate-72)*rate^(r+2) := by
    have h1 : 12 ≤ 72*rate-72 := by linarith [rate_lower]
    nlinarith [mul_le_mul h1 (rate_spec r) (by positivity) (by linarith)]
  unfold ceiling
  rw [show r+1+2 = r+2+1 by omega, pow_succ rate (r+2), pow_succ rate n]
  nlinarith [mul_le_mul_of_nonneg_right h hA]

lemma initial {A : ℝ} (hA : 0 ≤ A) : Envelope A 0 A A (4*A) := by
  have aux (r : ℕ) : A + r*(4*A) ≤ ceiling A 0 r := by
    simp only [ceiling, pow_zero]
    nlinarith [mul_le_mul_of_nonneg_right (rate_spec r) hA]
  exact ⟨hA, by linarith, by linarith, fun r => by nlinarith [aux r],
    fun r => (aux r).trans (ceiling_mono hA le_rfl (by omega))⟩

variable {A p l u : ℝ} {n : ℕ}

lemma Envelope.fast (e : Envelope A n p l u) (hA : 0 ≤ A) :
    Envelope A (n+1) (p+l+4*A) (l+A) (u+2*A) := by
  refine ⟨by linarith [e.nonneg], by linarith [e.prior],
    by linarith [e.next, e.nonneg], fun r => ?_, fun r => ?_⟩
  · have h := e.now (r+1)
    push_cast at h
    nlinarith [room hA n r]
  · have h := e.later (r+1)
    push_cast at h
    have hr := room hA n (r+1)
    push_cast at hr
    nlinarith [e.prior]

lemma Envelope.slow (e : Envelope A n p l u) (hA : 0 ≤ A) :
    Envelope A (n+1) (p+4*A) u (p/2+5*A) := by
  refine ⟨e.nonneg.trans e.prior, by linarith [e.next], by linarith,
    fun r => ?_, fun r => ?_⟩
  · nlinarith [e.later r, room hA n r]
  · have hp : p ≤ ceiling A n 0 := by simpa using e.now 0
    have hc := hA.trans (ceiling_lower hA n 0)
    have h : p * (1+r/2) ≤ ceiling A n (r+1+1) := by
      have he := mul_le_mul hp (rate_spec r) (by positivity) hc
      convert he using 1
      simp only [ceiling]
      rw [mul_assoc _ (rate^_) (rate^_), ← pow_add, show 0+2+(r+2) = r+1+1+2 by omega]
    have hr := room hA n (r+1)
    push_cast at hr
    nlinarith [mul_le_mul_of_nonneg_right (rate_spec r) hA]

end ShortGCD.Slope
