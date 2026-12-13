module

public import Mathlib

@[expose] public section

/-! # An elementary subpower bound for the number of divisors

The bound is uniform in the integer, including prime powers.
-/

open Finset Filter

namespace ShortGCD.Modulus

/-- Absorb the polynomial loss at a single small prime. -/
lemma bound_exponents {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ e : ℕ, (e : ℝ) + 1 ≤ C * ((2 : ℝ) ^ δ) ^ e := by
  have hb : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have hl := tendsto_pow_const_div_const_pow_of_one_lt 1 hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨N + 2, by linarith [Nat.cast_nonneg (α := ℝ) N], fun e => ?_⟩
  have ha := one_le_pow₀ hb.le (n := e)
  by_cases he : N ≤ e
  · have hu := hN e he
    simp only [pow_one, div_lt_one (by positivity : 0 < ((2 : ℝ) ^ δ) ^ e)] at hu
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · have hlt : (e : ℝ) < N := by exact_mod_cast lt_of_not_ge he
    nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- The usual divisor estimate, with no asymptotic constant left implicit in the quantifiers. -/
theorem subpower_divisors {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ D * (n : ℝ) ^ δ := by
  obtain ⟨C, hC, he⟩ := bound_exponents hδ
  have ht : Tendsto (fun p : ℕ => (p : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨B, hB⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop 2))
  refine ⟨C ^ B, one_le_pow₀ hC, fun n hn => ?_⟩
  let e := n.factorization
  let cost (p : ℕ) := if p < B then C else 1
  have hcost : ∏ p ∈ n.primeFactors, cost p ≤ C ^ B := by
    dsimp only [cost]
    rw [← prod_filter (fun p => p < B) (fun _ => C), prod_const]
    apply pow_le_pow_right₀ hC
    exact (card_le_card (show n.primeFactors.filter (· < B) ⊆ range B from
      fun _ h => mem_range.2 (mem_filter.1 h).2)).trans (card_range B).le
  have hl : ∀ p ∈ n.primeFactors,
      (e p : ℝ) + 1 ≤ cost p * ((p : ℝ) ^ e p) ^ δ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (e p : ℝ), Real.rpow_mul_natCast (by positivity)]
    by_cases h : p < B
    · simp only [cost, h, ↓reduceIte]
      exact (he _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hδ.le) _) (by linarith))
    · simp only [cost, h, ↓reduceIte, one_mul]
      have h2 : (e p : ℝ) + 1 ≤ 2 ^ (e p) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := e p))
      exact h2.trans (pow_le_pow_left₀ (by norm_num) (hB p (le_of_not_gt h)) _)
  have hprod : ∏ p ∈ n.primeFactors, (p : ℝ) ^ e p = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  calc ∏ p ∈ n.primeFactors, ((e p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors, (cost p * ((p : ℝ) ^ e p) ^ δ) := by
        gcongr with p hp
        exact hl p hp
    _ ≤ C ^ B * (n : ℝ) ^ δ := by
        rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (fun _ _ => by positivity), hprod]
        exact mul_le_mul_of_nonneg_right hcost (by positivity)

end ShortGCD.Modulus
