module

public import ShortGCD.Modulus.Grid
public import ShortGCD.Modulus.Decay
public import ShortGCD.Modulus.Divisors

@[expose] public section

/-! # Six moves on every sufficiently large grid

The target sets can depend on the denominator. In particular they can
contain all proper divisors, so the result covers the actual gcd on
arbitrary inputs. A target hit is allowed at any defined primitive call.
-/

open Finset Filter Real
open scoped Classical
open ShortGCD.Modulus.Transfer ShortGCD.Modulus.Capacity ShortGCD.Modulus.Grid

namespace ShortGCD.Modulus

noncomputable def budget (c : ℝ) (p : ℕ) := ⌊c * sqrt (log p)⌋₊

noncomputable def points (p : ℕ) :=
  (Finset.Ioo 1 p).filter (fun (b : ℕ) => (b : ℝ) / p ∈ Jstar)

noncomputable def hits (p k : ℕ) (T : Finset ℕ) :=
  (Finset.Ioo 1 p).filter (fun (b : ℕ) => (b : ℝ) / p ∈ Jstar ∧
    ∃ w : Word, 1 ≤ wordCost w ∧ wordCost w ≤ k ∧ producesIn T (schemeOfWord w) p b)

/-- Count the starting inputs as available for free. Otherwise producing
the gcd at any call in the expansion of a word is sufficient. -/
def Wins (p b k : ℕ) : Prop :=
  Nat.gcd p b = p ∨ Nat.gcd p b = b ∨
    ∃ w : Word, 1 ≤ wordCost w ∧ wordCost w ≤ k ∧ producesIn {Nat.gcd p b} (schemeOfWord w) p b

noncomputable def solved (p k : ℕ) := (points p).filter (fun b => Wins p b k)

variable {c d θ C : ℝ} {p b k : ℕ}

/-- The target set can be chosen separately on each grid. -/
theorem target_bound (hc : 0 < c) (hC : 1 ≤ C) (hd : 0 < d)
    (hθ : 0 ≤ θ) (hgap : 2 * c * (c * log 35 + d) + θ < 1) :
    ∀ᶠ p : ℕ in atTop, 1 ≤ budget c p ∧
      ∀ T : Finset ℕ, (∀ t ∈ T, 0 < t ∧ t < p) →
        (2 + T.card : ℝ) ≤ C * (p : ℝ) ^ θ →
        ((hits p (budget c p) T).card : ℝ) ≤ 2 * p * exp (-d * sqrt (log p)) := by
  filter_upwards [Decay.errors hc hC hd hθ hgap, eventually_gt_atTop 0] with p h hp
  obtain ⟨hk, X, hX, herr⟩ := h
  refine ⟨hk, fun T hT hM => ?_⟩
  exact le_trans (sixMove_finite_bound hp hT hk hX) (herr _ (by positivity) hM)

/-- All proper divisors simultaneously, on all sufficiently large grids. -/
theorem divisor_bound (hc : 0 < c) (hd : 0 < d)
    (hgap : 2 * c * (c * log 35 + d) < 1) :
    ∀ᶠ p : ℕ in atTop, 1 ≤ budget c p ∧
      ((hits p (budget c p) p.properDivisors).card : ℝ) ≤ 2 * p * exp (-d * sqrt (log p)) := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_between (sub_pos.2 hgap)
  obtain ⟨D, hD, hb⟩ := subpower_divisors hθ
  have h := target_bound hc (C := 2 + D) (by linarith) hd hθ.le (by linarith)
  filter_upwards [h, eventually_gt_atTop 0] with p hp hpos
  refine ⟨hp.1, hp.2 _ (fun _ ht => ⟨Nat.pos_of_mem_properDivisors ht, (Nat.mem_properDivisors.1 ht).2⟩) ?_⟩
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ θ := one_le_rpow (by exact_mod_cast hpos) hθ.le
  have hs : (p.properDivisors.card : ℝ) ≤ p.divisors.card :=
    by exact_mod_cast Finset.card_le_card (Nat.properDivisors_subset_divisors (n := p))
  linarith [hb p hpos]

lemma no_free_answer (hb : b ∈ points p) : Nat.gcd p b ≠ p ∧ Nat.gcd p b ≠ b := by
  obtain ⟨hi, hj⟩ := mem_filter.1 hb
  obtain ⟨hb1, hbp⟩ := mem_Ioo.1 hi
  have hb0 : 0 < b := by omega
  refine ⟨ne_of_lt ((Nat.gcd_le_right _ hb0).trans_lt hbp), fun he => ?_⟩
  have hdiv : b ∣ p := by rw [← he]; exact Nat.gcd_dvd_left _ _
  obtain ⟨q, hq⟩ := hdiv
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (by intro h; simp [h] at hq; omega)
  have heq : (b : ℝ) / p = 1 / (q : ℝ) := by
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb0
    rw [hq, Nat.cast_mul]; field_simp
  have hdist := dist_Jstar_inv_nat hj hq1
  rw [heq, sub_self, abs_zero] at hdist
  norm_num at hdist

lemma solved_subset (p k : ℕ) : solved p k ⊆ hits p k p.properDivisors := by
  intro b hb
  obtain ⟨hb, hw⟩ := mem_filter.1 hb
  obtain ⟨hne, hne'⟩ := no_free_answer hb
  obtain ⟨hi, hj⟩ := mem_filter.1 hb
  obtain ⟨hb1, hbp⟩ := mem_Ioo.1 hi
  obtain ⟨w, hw1, hwk, r, regs, qs, hr, ht⟩ := (hw.resolve_left hne).resolve_left hne'
  refine mem_filter.2 ⟨hi, hj, w, hw1, hwk, r, regs, qs, hr, ?_⟩
  rw [mem_singleton.1 ht]
  exact Nat.mem_properDivisors.2 ⟨Nat.gcd_dvd_left _ _, (Nat.gcd_le_right _ (by omega : 0 < b)).trans_lt hbp⟩

theorem gcd_bound (hc : 0 < c) (hd : 0 < d) (hgap : 2 * c * (c * log 35 + d) < 1) :
    ∀ᶠ p : ℕ in atTop,
      ((solved p (budget c p)).card : ℝ) ≤ 2 * p * exp (-d * sqrt (log p)) := by
  filter_upwards [divisor_bound hc hd hgap] with p h
  exact le_trans (Nat.cast_le.2 (Finset.card_le_card (solved_subset _ _))) h.2

lemma exists_exponent (hc : 0 < c) (hc' : c < 1 / sqrt (2 * log 35)) :
    ∃ d : ℝ, 0 < d ∧ 2 * c * (c * log 35 + d) < 1 := by
  have hlog : 0 < log 35 := log_pos (by norm_num)
  have h1 : c * sqrt (2 * log 35) < 1 := (lt_div_iff₀ (by positivity)).1 hc'
  have h2 : (c * sqrt (2 * log 35)) ^ 2 < 1 ^ 2 :=
    pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  rw [mul_pow, sq_sqrt (by positivity)] at h2
  have hpos : 0 < 1 / (2 * c) - c * log 35 := by
    rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith
  obtain ⟨d, hd, hd'⟩ := exists_between hpos
  exact ⟨d, hd, by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).1 (by linarith)⟩

lemma eventually_small (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, 2 * exp (-d * sqrt (log p)) < ε := by
  have hlim := tendsto_exp_neg_atTop_nhds_zero.comp (Decay.sqrt_log_top.const_mul_atTop hd)
  have hlim' : Tendsto (fun p : ℕ => 2 * exp (-d * sqrt (log p))) atTop (nhds 0) := by
    simpa [Function.comp_def, neg_mul] using hlim.const_mul 2
  exact hlim'.eventually (gt_mem_nhds hε)

/-- On each sufficiently large grid, even the proportion hitting
any proper divisor at a defined call tends to zero. -/
theorem almost_all (hc : 0 < c) (hc' : c < 1 / sqrt (2 * log 35)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, 1 ≤ budget c p ∧
      (p : ℝ) / 5 ≤ (points p).card ∧
      ((hits p (budget c p) p.properDivisors).card : ℝ) < ε * (points p).card := by
  obtain ⟨d, hd, hg⟩ := exists_exponent hc hc'
  filter_upwards [divisor_bound hc hd hg, eventually_small hd (div_pos hε (by norm_num : (0 : ℝ) < 5)),
    eventually_ge_atTop 100] with p hb he hp
  have hJ : (p : ℝ) / 5 ≤ (points p).card := card_Jstar_points_ge hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  refine ⟨hb.1, hJ, hb.2.trans_lt ?_⟩
  linarith [mul_lt_mul_of_pos_left he hp0, mul_le_mul_of_nonneg_left hJ hε.le]

end ShortGCD.Modulus
