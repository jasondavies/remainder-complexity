module

public import ShortGCD.TwoSlots.Grid
public import ShortGCD.Modulus.Decay
public import ShortGCD.Modulus.Sieve

@[expose] public section

/-! # The square-root lower bound with two slots and free reloads

For each sufficiently large first input, even allowing the best schedule
on every pair, only a vanishing fraction of second inputs have short computations.
The exceptional count is negligible also compared with Euler's totient.
-/

namespace ShortGCD.TwoSlots

open Finset

open Real Filter
open scoped Classical

noncomputable section

variable {a k : ℕ} {c d r u : ℝ}

lemma paid (ha : 0 < (a:ℝ)) (hu : 0 ≤ u) (he : u^2 = log a) (hr : 0 < r)
    (hg : c*r < 1) (hk : (k:ℝ) ≤ c*u) (hb : (c*log 3+r)/(1-c*r) ≤ u) :
    (3*exp (r*u))^k ≤ (a:ℝ)/exp (r*u) := by
  have hl : 0 < log 3 := log_pos (by norm_num)
  have hp : 0 ≤ log 3 + r*u := by positivity
  have hq := (div_le_iff₀ (sub_pos.mpr hg)).mp hb
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,
    log_mul (by norm_num) (by positivity), log_div ha.ne' (by positivity),log_exp,← he]
  linarith only [mul_le_mul_of_nonneg_right hk hp, mul_le_mul_of_nonneg_right hq hu]

lemma saving (ha : 0 < (a:ℝ)) (hk : (k:ℝ) ≤ c*u) (er : r = 2*(c*log 49+d)) :
    2*49^k*√((a:ℝ)/exp (r*u))*√(a:ℝ) ≤ 2*a*exp (-d*u) := by
  have hlog : 0 < log 49 := log_pos (by norm_num)
  have hb : 49^k / exp (r*u/2) ≤ exp (-d*u) := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_pow,log_exp,log_exp,er]
    linarith only [mul_le_mul_of_nonneg_right hk hlog.le]
  have hex : √(exp (r*u)) = exp (r*u/2) := by
    rw [show exp (r*u) = exp (r*u/2)^2 by
      rw [sq,← exp_add]; congr 1; ring,Real.sqrt_sq (exp_pos _).le]
  rw [Real.sqrt_div ha.le, hex]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2*a))
  rw [show 2*(49:ℝ)^k*(√(a:ℝ)/exp (r*u/2))*√(a:ℝ) =
      2*(√(a:ℝ))^2*(49^k/exp (r*u/2)) by ring, Real.sq_sqrt ha.le]

lemma reduced_error (ha : 0 < (a:ℝ)) (hu : 0 ≤ u) (he : u^2 = log a) (hb : 2*r+d ≤ u) :
    exp (r*u)^2 ≤ (a:ℝ)*exp (-d*u) := by
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow,
    log_mul ha.ne' (by positivity),log_exp,log_exp,← he]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hb hu]

def budget (a : ℕ) (c : ℝ) := ⌊c*√(log a)⌋₊

def cutoff (a : ℕ) (c d : ℝ) := (a:ℝ)/exp (2*(c*log 49+d)*√(log a))

/-- Both small positive values and the gcd. The same absolute errors
also apply on restriction to any subset of the grid. -/
theorem decay (hc : 0 < c) (hd : 0 < d) (hg : 2*c*(c*log 49+d) < 1) :
    ∀ᶠ a : ℕ in atTop, ∀ k ≤ budget a c,
      (#(hits a k (cutoff a c d)):ℝ) ≤ 2*a*exp (-d*√(log a)) ∧
      (#(solves a k):ℝ) ≤ 3*a*exp (-d*√(log a)) := by
  let r := 2*(c*log 49+d)
  have hl : 0 < log 49 := log_pos (by norm_num)
  have hr : 0 < r := by unfold r; positivity
  have hcr : c*r < 1 := by unfold r; linarith
  filter_upwards [eventually_ge_atTop 1,
    Modulus.Decay.sqrt_log_top.eventually_ge_atTop ((c*log 3+r)/(1-c*r)),
    Modulus.Decay.sqrt_log_top.eventually_ge_atTop (2*r+d)] with a ha h₁ h₂ k hk
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : 0 < (a:ℝ) := by linarith
  let u := √(log a)
  let B := exp (r*u)
  let R := (a:ℝ)/B
  have hu : 0 ≤ u := sqrt_nonneg _
  have he : u^2 = log a := sq_sqrt (log_nonneg ha')
  have hk' : (k:ℝ) ≤ c*u :=
    (Nat.cast_le.2 hk).trans (Nat.floor_le (by positivity : 0 ≤ c*u))
  have hB : 1 ≤ B := one_le_exp_iff.mpr (by positivity)
  have hB0 : 0 < B := exp_pos _
  have hR : 0 < R := div_pos ha0 hB0
  have hsmall : R ≤ a := div_le_self ha0.le hB
  have hbig : (a:ℝ) ≤ B*R := (mul_div_cancel₀ _ hB0.ne').symm.le
  have hp : (3*B)^k ≤ R := paid ha0 hu he hr hcr hk' h₁
  have hs : 2*49^k*√R*√(a:ℝ) ≤ 2*a*exp (-d*u) := saving ha0 hk' rfl
  refine ⟨(small_bound hR hbig hB hsmall hp).trans hs,
    (grid_bound hR hbig hB hsmall hp).trans ?_⟩
  have hm : B^2 ≤ a*exp (-d*u) := reduced_error ha0 hu he h₂
  change _ ≤ 3*a*exp (-d*u)
  linarith

lemma totient_lower (ha : 0 < a) :
    (a:ℝ)/(log a / log 2 + 1) ≤ a.totient := by
  have he : (a.totient:ℝ) = a * Modulus.Sieve.density a.primeFactors := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors a)
    simpa [Modulus.Sieve.density,one_div] using h
  rw [he,div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Modulus.Sieve.primes_le_log ha) 1)).trans
    (Modulus.Sieve.density_ge fun _ hp => Nat.prime_of_mem_primeFactors hp)

lemma slack (hc : 0 < c) (hc' : c < 1 / √(2*log 49)) :
    ∃ d : ℝ, 0 < d ∧ 2*c*(c*log 49+d) < 1 := by
  have hl : 0 < log 49 := log_pos (by norm_num)
  have hs := (lt_div_iff₀ (by positivity)).mp hc'
  have hs' := pow_lt_pow_left₀ hs (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,sq_sqrt (by positivity)] at hs'
  have ht : 0 < 1/(2*c)-c*log 49 := by
    rw [sub_pos,lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨d,hd,hd'⟩ := exists_between ht
  exact ⟨d,hd,by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp (by linarith)⟩

lemma negligible (hd : 0 < d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, 3*a*exp (-d*√(log a)) < ε*a.totient := by
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  let C := 4*(1/log 2+1)/ε
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [eventually_gt_atTop 0, Modulus.Decay.sqrt_log_top.eventually_ge_atTop 1,
    Modulus.Decay.sqrt_log_top.eventually (Modulus.Decay.quadratic hC hd)] with a ha hu hq
  let u := √(log a)
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a from ha)
  have hu' : u^2 = log a := sq_sqrt (log_nonneg ha1)
  have hx : 3 * (log a/log 2 + 1) < ε * exp (d*u) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hq he.le)
    change 3 * (log a/log 2 + 1) < ε*(C*u^2)
    rw [← mul_assoc, show ε*C = 4*(1/log 2+1) by unfold C; field_simp,← hu',
      div_eq_mul_one_div]
    change 1 ≤ u at hu
    nlinarith [show 0 < 1/log 2 by positivity]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (totient_lower ha) he.le)
  have hp : 0 < log a/log 2 + 1 := by
    have := log_nonneg ha1
    positivity
  rw [neg_mul,exp_neg,← div_eq_mul_inv,← mul_div_assoc,div_lt_div_iff₀ (by positivity) hp]
  change 3*a*(log a/log 2+1) < ε*a*exp (d*u)
  linarith only [mul_lt_mul_of_pos_left hx ha']

theorem relative (hc : 0 < c) (hc' : c < 1 / √(2*log 49)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, (#(solves a (budget a c)):ℝ) < ε*a.totient := by
  obtain ⟨d,hd,hg⟩ := slack hc hc'
  filter_upwards [decay hc hd hg,negligible hd he] with a ha he'
  exact (ha _ le_rfl).2.trans_lt he'

theorem hard (hc : 0 < c) (hc' : c < 1 / √(2*log 49)) :
    ∀ᶠ a : ℕ in atTop, ∃ b, 1 ≤ b ∧ b < a ∧ a.Coprime b ∧
      ∀ allow, ¬ Hierarchy.Can a b 2 (budget a c) allow := by
  filter_upwards [relative hc hc' (by norm_num : (0:ℝ) < 1),eventually_gt_atTop 1] with a he ha
  rw [one_mul, Nat.totient_eq_card_coprime,Nat.cast_lt] at he
  obtain ⟨b,hb,hb'⟩ := exists_mem_notMem_of_card_lt_card he
  obtain ⟨hba,hcop⟩ := mem_filter.mp hb
  have hpos : 0 < b := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.coprime_zero_right] at hcop
    omega
  have hb'' := mem_range.mp hba
  have hn : ¬Hierarchy.Can a b 2 (budget a c) true := fun h =>
    hb' (mem_filter.mpr ⟨mem_Ico.mpr ⟨hpos,hb''⟩,h⟩)
  refine ⟨b,hpos,hb'',hcop,fun allow h => ?_⟩
  cases allow with
  | false => exact hn (h.expand le_rfl le_rfl)
  | true => exact hn h

end
end ShortGCD.TwoSlots
