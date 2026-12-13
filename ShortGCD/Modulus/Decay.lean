module

public import Mathlib

@[expose] public section

/-! # Two errors in the six-move grid bound

Use the cut-off ⌈p^r⌉. Writing u = √(log p), the continuous error
has exponent at most (c log 35 − r/(2c)) u up to a polynomial in u.
With O(p^θ) targets, the discrete error relative to p has exponent
at most (r + θ − 1) u² + O(u log u).
-/

open Filter Real

namespace ShortGCD.Modulus.Decay

/-- Every fixed quadratic in u is eventually smaller than exp(t u). -/
lemma quadratic {A t : ℝ} (hA : 0 < A) (ht : 0 < t) :
    ∀ᶠ u : ℝ in atTop, A * u ^ 2 ≤ exp (t * u) := by
  have hlim : Tendsto (fun u : ℝ => log A / u + 2 * (log u / u)) atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := log A)).div_atTop tendsto_id).add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 2)
  filter_upwards [hlim.eventually (gt_mem_nhds ht), eventually_gt_atTop 0] with u hu hu0
  rw [← Real.log_le_iff_le_exp (by positivity), log_mul hA.ne' (by positivity), log_pow]
  rw [← mul_div_assoc, ← add_div] at hu
  simpa using ((div_lt_iff₀ hu0).1 hu).le

/-- Quantify the saving in the continuous part of the estimate. -/
lemma continuous {c d r : ℝ} (hc : 0 < c) (hd : 0 < d) (hr : 2 * c * (c * log 35 + d) < r) :
    ∀ᶠ u : ℝ in atTop, ∀ k X : ℕ, 1 ≤ k → (k : ℝ) ≤ c * u → 2 ≤ X →
      r * u ^ 2 ≤ log X →
      (k : ℝ) * sqrt 2 * (35 : ℝ) ^ k * (X : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) ≤
        exp (-d * u) := by
  have hlog : 0 < log 35 := log_pos (by norm_num)
  have hr0 : 0 < r := lt_trans (by positivity) hr
  let s := r / (2 * c) - (c * log 35 + d)
  have hs : 0 < s := sub_pos.2 ((lt_div_iff₀ (by positivity)).2 (by linarith))
  filter_upwards [quadratic (A := c * sqrt 2) (by positivity) hs, eventually_ge_atTop 1]
    with u hq hu k X hk hku hX hx
  have hu0 : 0 < u := by linarith
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlo : r / (2 * c) * u ≤ log X / (2 * (k : ℝ)) := by
    calc r / (2 * c) * u
        = r * u ^ 2 / (2 * (c * u)) := by field_simp
      _ ≤ log X / (2 * (k : ℝ)) := by gcongr
  have hfac : (k : ℝ) * sqrt 2 ≤ exp (s * u) := by
    refine le_trans ?_ hq
    have : (k : ℝ) ≤ c * u ^ 2 := hku.trans (mul_le_mul_of_nonneg_left (by nlinarith) hc.le)
    rw [mul_right_comm c]
    gcongr
  calc (k : ℝ) * sqrt 2 * (35 : ℝ) ^ k * (X : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))
      ≤ exp (s * u) * (35 : ℝ) ^ k * (X : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) := by gcongr
    _ ≤ exp (-d * u) := by
        rw [rpow_def_of_pos hX0, ← rpow_natCast 35 k, rpow_def_of_pos (by norm_num : (0 : ℝ) < 35),
          ← exp_add, ← exp_add, exp_le_exp]
        have hl := mul_le_mul_of_nonneg_right hku hlog.le
        unfold s
        rw [show log X * (-(1 : ℝ) / (2 * (k : ℝ))) = -(log X / (2 * (k : ℝ))) by ring]
        linarith

/-- All the cost-dependent factors of the discrete bound fit in
exp(t u k), for arbitrarily small fixed t > 0. -/
lemma overhead {C t : ℝ} (hC : 1 ≤ C) (ht : 0 < t) :
    ∀ᶠ u : ℝ in atTop, ∀ k X : ℕ, 1 ≤ k → 2 ≤ X → log X ≤ u ^ 2 →
      (2 * C) * (k : ℝ) ^ 2 * (3 : ℝ) ^ k * (exp 1 * (1 + log X / k)) ^ k ≤
        exp (t * u * k) := by
  have hc : 0 < C := by linarith
  filter_upwards [quadratic (A := 48 * C * exp 1) (by positivity) ht, eventually_ge_atTop 1]
    with u hq hu k X hk hX hx
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hl : 0 ≤ log X := log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hlog : log X / k ≤ u ^ 2 := (div_le_self hl hk1).trans hx
  have haux : (k : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := by
    have h : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    calc (k : ℝ) ^ 2
        ≤ ((2 : ℝ) ^ k) ^ 2 := by gcongr
      _ = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hc' : 2 * C ≤ (2 * C) ^ k := le_self_pow₀ (by linarith) (by omega)
  have hm : 2 * C * 4 * 3 * (exp 1 * (1 + log X / k)) ≤ exp (t * u) := by
    refine le_trans ?_ hq
    rw [show 2 * C * 4 * 3 * (exp 1 * (1 + log X / k)) =
      24 * C * exp 1 * (1 + log X / k) by ring,
      show 48 * C * exp 1 * u ^ 2 = 24 * C * exp 1 * (2 * u ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  rw [mul_comm (t * u), exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hm k)
  rw [mul_pow (2 * C * 4 * 3), mul_pow (2 * C * 4), mul_pow (2 * C)]
  gcongr

/-- The discrete error has a negative quadratic exponent, hence it is
also smaller than p exp(−d u) for every fixed d. -/
lemma discrete {c C d r θ : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hr : r + θ < 1) :
    ∀ᶠ u : ℝ in atTop, ∀ p M : ℝ, ∀ k X : ℕ, 0 < p → u ^ 2 = log p →
      1 ≤ k → (k : ℝ) ≤ c * u → 2 ≤ X → log X ≤ u ^ 2 →
      (X : ℝ) ≤ 2 * p ^ r → 0 ≤ M → M ≤ C * p ^ θ →
      M * (k : ℝ) ^ 2 * (3 : ℝ) ^ k * X * (exp 1 * (1 + log X / k)) ^ k ≤
        p * exp (-d * u) := by
  let σ := (1 - (r + θ)) / 2
  have hs : 0 < σ := by dsimp [σ]; linarith
  let t := σ / c
  have ht : 0 < t := div_pos hs hc
  filter_upwards [overhead hC ht, eventually_ge_atTop (d / σ), eventually_gt_atTop 0]
    with u hov hu hu0 p M k X hp heq hk hku hX hx hX' hm hm'
  have hlog : 0 ≤ log X := log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hC0 : 0 < C := by linarith
  have hφ : t * u * (k : ℝ) ≤ σ * u ^ 2 := by
    calc t * u * (k : ℝ)
        ≤ t * u * (c * u) := by gcongr
      _ = σ * u ^ 2 := by dsimp [t]; field_simp
  have hσ : d * u ≤ σ * u ^ 2 := by
    have hd := (div_le_iff₀ hs).1 hu
    nlinarith [mul_le_mul_of_nonneg_right hd hu0.le]
  let b := (exp 1 * (1 + log X / k)) ^ k
  have hb : 0 ≤ b := by unfold b; positivity
  calc M * (k : ℝ) ^ 2 * (3 : ℝ) ^ k * X * b
      ≤ (C * p ^ θ) * (k : ℝ) ^ 2 * (3 : ℝ) ^ k * (2 * p ^ r) * b := by gcongr
    _ = p ^ r * p ^ θ * ((2 * C) * (k : ℝ) ^ 2 * (3 : ℝ) ^ k * b) := by ring
    _ ≤ p ^ r * p ^ θ * exp (t * u * k) :=
        mul_le_mul_of_nonneg_left (hov k X hk hX hx) (by positivity)
    _ ≤ p * exp (-d * u) := by
        rw [rpow_def_of_pos hp, rpow_def_of_pos hp, ← exp_add, ← exp_add,
          ← exp_log hp, log_exp, ← exp_add, exp_le_exp, ← heq]
        have hmain : u ^ 2 * r + u ^ 2 * θ + 2 * σ * u ^ 2 = u ^ 2 := by unfold σ; ring
        linarith

lemma sqrt_log_top : Tendsto (fun p : ℕ => sqrt (log p)) atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Optimize the cut-off strictly inside the interval allowed by both
terms. This also permits target sets of polynomial size. -/
theorem errors {c C d θ : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hd : 0 < d)
    (hθ : 0 ≤ θ) (hgap : 2 * c * (c * log 35 + d) + θ < 1) :
    ∀ᶠ p : ℕ in atTop,
      let u := sqrt (log p)
      let k := ⌊c * u⌋₊
      1 ≤ k ∧ ∃ X : ℕ, 2 ≤ X ∧ ∀ M : ℝ, 0 ≤ M → M ≤ C * (p : ℝ) ^ θ →
        (p : ℝ) * ((k : ℝ) * sqrt 2 * (35 : ℝ) ^ k * (X : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) +
          M * (k : ℝ) ^ 2 * (3 : ℝ) ^ k * X * (exp 1 * (1 + log X / k)) ^ k ≤
        2 * p * exp (-d * u) := by
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_sub_iff_add_lt.2 hgap)
  have hlog : 0 < log 35 := log_pos (by norm_num)
  have hr0 : 0 < r := lt_trans (by positivity) hr
  have hr1 : r ≤ 1 := by linarith
  have hlim : Tendsto (fun p : ℕ => (p : ℝ) ^ r) atTop atTop :=
    (tendsto_rpow_atTop hr0).comp tendsto_natCast_atTop_atTop
  filter_upwards [sqrt_log_top.eventually (continuous hc hd hr),
      sqrt_log_top.eventually (discrete hc hC (d := d) (lt_sub_iff_add_lt.1 hr')),
      (sqrt_log_top.const_mul_atTop hc).eventually_ge_atTop 1,
      hlim.eventually_ge_atTop 2, eventually_ge_atTop 1]
    with p hcont hdisc hcu hpow hp
  let u := sqrt (log p)
  let k := ⌊c * u⌋₊
  let X := ⌈(p : ℝ) ^ r⌉₊
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have heq : u ^ 2 = log p := sq_sqrt (log_nonneg hp1)
  have hu0 : 0 ≤ u := sqrt_nonneg _
  have hk : 1 ≤ k := (Nat.one_le_floor_iff _).2 hcu
  have hu : (k : ℝ) ≤ c * u := Nat.floor_le (by positivity)
  have hXlo : (p : ℝ) ^ r ≤ X := Nat.le_ceil _
  have hX : 2 ≤ X := by exact_mod_cast hpow.trans hXlo
  have hXhi : (X : ℝ) ≤ 2 * (p : ℝ) ^ r := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (p : ℝ) ^ r)
    change (X : ℝ) < _ at h
    change (2 : ℝ) ≤ (p : ℝ) ^ r at hpow
    linarith
  have hXp : X ≤ p := Nat.ceil_le.2 ((rpow_le_rpow_of_exponent_le hp1 hr1).trans_eq (rpow_one _))
  have hlo : r * u ^ 2 ≤ log X := by
    rw [heq, ← log_rpow hp0]
    exact log_le_log (by positivity) hXlo
  have hhi : log X ≤ u ^ 2 := by
    rw [heq]
    exact log_le_log (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast hXp)
  refine ⟨hk, X, hX, fun M hm hm' => ?_⟩
  have hreal := mul_le_mul_of_nonneg_left (hcont k X hk hu hX hlo) hp0.le
  have hint := hdisc p M k X hp0 heq hk hu hX hhi hXhi hm hm'
  exact (add_le_add hreal hint).trans_eq (by ring)

end ShortGCD.Modulus.Decay
