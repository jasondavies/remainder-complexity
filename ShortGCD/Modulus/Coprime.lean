module

public import ShortGCD.Modulus.Density
public import ShortGCD.Modulus.Sieve

@[expose] public section

/-! # The six-move lower bound conditioned on coprimality

On every large grid there are enough coprime points in a fixed subinterval
to make the absolute error bound negligible even among those points.
-/

open Finset Filter Real
open scoped Classical
open ShortGCD.Modulus.Transfer ShortGCD.Modulus.Capacity ShortGCD.Modulus.Grid

namespace ShortGCD.Modulus

noncomputable def units (p : ℕ) :=
  (points p).filter (fun b => p.Coprime b)

variable {c d : ℝ}

lemma units_ge (p : ℕ) (hp : 10 ≤ p) :
    (p / 10 : ℝ) / (log p / log 2 + 1) - p.divisors.card ≤ (units p).card := by
  have hp10 : (10 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  let x : ℝ := 3 * p / 5
  let y : ℝ := 7 * p / 10
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : x ≤ y := by dsimp [x, y]; linarith
  have hs : Sieve.sift p.primeFactors x y ⊆ units p := by
    intro b hb
    obtain ⟨⟨hxb, hby⟩, hcop⟩ := (Sieve.coprime (by omega : 0 < p) hx (hx.trans hy)).1 hb
    dsimp [x, y] at hxb hby
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_Ioo.2 ⟨?_, ?_⟩, Or.inr ⟨?_, ?_⟩⟩, hcop⟩
    · exact_mod_cast (by linarith : (1 : ℝ) < b)
    · exact_mod_cast (by linarith : (b : ℝ) < p)
    · rw [le_div_iff₀ hp0]; linarith
    · rw [div_le_iff₀ hp0]; linarith
  have hlo := Sieve.lower (by omega : 0 < p) hx hy
  rw [show y - x = (p / 10 : ℝ) by dsimp [x, y]; ring] at hlo
  exact hlo.trans (Nat.cast_le.2 (card_le_card hs))

/-- Every positive exponential rate in √(log p) is enough for the
passage from an absolute bound to a relative bound. -/
lemma many_units (hd : 0 < d) :
    ∀ᶠ p : ℕ in atTop, (p : ℝ) * exp (-d * sqrt (log p)) ≤ (units p).card := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hq := Decay.quadratic (A := 20 * (1 / log 2 + 1)) (by positivity) hd
  obtain ⟨D, hD, hb⟩ := subpower_divisors (by norm_num : (0 : ℝ) < 1 / 2)
  have hD0 : 0 < D := by linarith
  filter_upwards [Decay.sqrt_log_top.eventually hq, Decay.sqrt_log_top.eventually_ge_atTop 1,
      Decay.sqrt_log_top.eventually_ge_atTop (4 * d),
      (Decay.sqrt_log_top.const_mul_atTop hd).eventually_ge_atTop (log D),
      eventually_ge_atTop 10] with p hquad hu1 hu4 hlog hp
  let u := sqrt (log p)
  have hp10 : (10 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hlp : 0 ≤ log p := log_nonneg (by linarith)
  have hu : u ^ 2 = log p := sq_sqrt hlp
  have hdiv : (p.divisors.card : ℝ) ≤ p * exp (-d * u) := by
    refine (hb p (by omega)).trans ?_
    have hD' : D ≤ exp (d * u) := (log_le_iff_le_exp hD0).1 hlog
    refine (mul_le_mul_of_nonneg_right hD' (by positivity : 0 ≤ (p : ℝ) ^ (1 / 2 : ℝ))).trans ?_
    rw [rpow_def_of_pos hp0, ← exp_add, ← exp_log hp0, log_exp, ← exp_add, exp_le_exp, ← hu]
    change 4 * d ≤ u at hu4
    nlinarith [mul_le_mul_of_nonneg_right hu4 (show 0 ≤ u from sqrt_nonneg _)]
  have hmain : 2 * ((p : ℝ) * exp (-d * u)) ≤ (p / 10 : ℝ) / (log p / log 2 + 1) := by
    have hx : 20 * (log p / log 2 + 1) ≤ exp (d * u) := by
      refine le_trans ?_ hquad
      change 20 * (log p / log 2 + 1) ≤ 20 * (1 / log 2 + 1) * u ^ 2
      change 1 ≤ u at hu1
      rw [← hu, div_eq_mul_one_div (u ^ 2)]
      nlinarith
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hx hp0.le]
  exact le_trans (by linarith) (units_ge p hp)

/-- The numerator on the left counts all hits, even on noncoprime
inputs. The comparison on the right uses only the coprime points. -/
theorem relative_to_units (hc : 0 < c) (hc' : c < 1 / sqrt (2 * log 35))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop,
      ((hits p (budget c p) p.properDivisors).card : ℝ) < ε * (units p).card := by
  obtain ⟨d, hd, hgap⟩ := exists_exponent hc hc'
  have hd' := half_pos hd
  filter_upwards [divisor_bound hc hd hgap, many_units hd', eventually_small hd' hε,
    eventually_gt_atTop 0] with p h huv hsmall hp
  let u := sqrt (log p)
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  refine lt_of_le_of_lt h.2 ?_
  calc 2 * p * exp (-d * u)
      = (2 * exp (-(d / 2) * u)) * (p * exp (-(d / 2) * u)) := by
        rw [mul_mul_mul_comm, ← exp_add]
        congr 2; ring
    _ < ε * (p * exp (-(d / 2) * u)) := mul_lt_mul_of_pos_right hsmall (by positivity)
    _ ≤ ε * (units p).card := mul_le_mul_of_nonneg_left huv hε.le

/-- For every sufficiently large denominator, including composite ones,
some coprime input defeats all words in the budget. -/
theorem hard_coprime (hc : 0 < c) (hc' : c < 1 / sqrt (2 * log 35)) :
    ∀ᶠ p : ℕ in atTop, ∃ b : ℕ, 1 < b ∧ b < p ∧ Nat.Coprime p b ∧ (b : ℝ) / p ∈ Jstar ∧
      ¬ Wins p b (budget c p) ∧
      ∀ w : Word, 1 ≤ wordCost w → wordCost w ≤ budget c p →
        ¬ producesIn p.properDivisors (schemeOfWord w) p b := by
  filter_upwards [relative_to_units hc hc' (ε := 1) (by norm_num)] with p h
  rw [one_mul] at h
  have hlt : (hits p (budget c p) p.properDivisors).card < (units p).card := by exact_mod_cast h
  obtain ⟨b, hb, hne⟩ := Finset.not_subset.1 (mt card_le_card (not_le.2 hlt))
  obtain ⟨hbp, hcop⟩ := mem_filter.1 hb
  obtain ⟨hi, hj⟩ := mem_filter.1 hbp
  obtain ⟨hb1, hblt⟩ := mem_Ioo.1 hi
  refine ⟨b, hb1, hblt, hcop, hj, fun hw => ?_, fun w hw1 hwk hhit => ?_⟩
  · exact hne (solved_subset _ _ (mem_filter.2 ⟨hbp, hw⟩))
  · exact hne (mem_filter.2 ⟨hi, hj, w, hw1, hwk, hhit⟩)

end ShortGCD.Modulus
