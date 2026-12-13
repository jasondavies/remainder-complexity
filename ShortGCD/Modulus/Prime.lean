module

public import ShortGCD.Modulus.Coprime

@[expose] public section

/-! # Prime grids

On a prime grid the proper divisors are exactly the singleton {1}.
These versions state the finite and asymptotic results for unit hits.
-/

open Finset Filter Real
open scoped Classical
open ShortGCD.Modulus.Transfer ShortGCD.Modulus.Capacity ShortGCD.Modulus.Grid

namespace ShortGCD.Modulus.Prime

/-- Unit target on a prime grid. -/
theorem sixMove_fixed_cost_prime_bound {p j X : ℕ} (hp : Nat.Prime p) (hj : 1 ≤ j) (hX : 1 ≤ X) :
    (((Finset.Ioo 1 p).filter (fun (b : ℕ) =>
        ((b : ℝ) / p) ∈ Jstar ∧ ∃ w ∈ wordsOfCost j, producesOne (schemeOfWord w) p b)).card : ℝ)
      ≤ (p : ℝ) * ((35 : ℝ) ^ j * Real.sqrt (2 * (X : ℝ) ^ (-(1 : ℝ) / (j : ℝ))))
        + 3 * (j : ℝ) * (3 : ℝ) ^ j * ((smallTuples j X).card : ℝ) := by
  simpa [producesOne, show (2 : ℝ) + 1 = 3 by norm_num] using! sixMove_fixed_cost_bound hp.pos (T := {1}) (by simp [hp.one_lt]) hj hX

/-- Unit target on a prime grid. -/
theorem sixMove_finite_prime_bound {p k X : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) (hX : 2 ≤ X) :
    (((Finset.Ioo 1 p).filter (fun (b : ℕ) =>
        ((b : ℝ) / p) ∈ Jstar ∧
        ∃ w : Word, 1 ≤ wordCost w ∧ wordCost w ≤ k ∧ producesOne (schemeOfWord w) p b)).card : ℝ)
      ≤ (p : ℝ) * ((k : ℝ) * Real.sqrt 2 * (35 : ℝ) ^ k * (X : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))))
        + 3 * (k : ℝ) ^ 2 * (3 : ℝ) ^ k * (X : ℝ) * (Real.exp 1 * (1 + Real.log X / k)) ^ k := by
  simpa [producesOne, show (2 : ℝ) + 1 = 3 by norm_num] using! sixMove_finite_bound hp.pos (T := {1}) (by simp [hp.one_lt]) hk hX


lemma proper_eq_one {p : ℕ} (hp : Nat.Prime p) : p.properDivisors = {1} :=
  Nat.properDivisors_eq_singleton_one_iff_prime.2 hp

/-- Among the numerators in the indicated intervals, a vanishing proportion
can reach one, even allowing a different word for each input. -/
theorem sixMove_unconditional_sqrt_log_lower_bound
    {c ε : ℝ} (hc0 : 0 < c) (hc_ub : c < 1 / sqrt (2 * log 35)) (hε : 0 < ε) :
    ∃ P0 : ℕ, ∀ p : ℕ, Nat.Prime p → P0 ≤ p →
      let k := budget c p
      1 ≤ k ∧ (p : ℝ) / 5 ≤ (points p).card ∧
      ((hits p k {1}).card : ℝ) < ε * (points p).card := by
  obtain ⟨P, hP⟩ := eventually_atTop.1 (almost_all hc0 hc_ub hε)
  refine ⟨P, fun p hp h => ?_⟩
  rw [← proper_eq_one hp]
  exact hP p h

theorem sixMove_unconditional_hard_pairs_exist
    {c : ℝ} (hc0 : 0 < c) (hc_ub : c < 1 / sqrt (2 * log 35)) :
    ∃ P0 : ℕ, ∀ p : ℕ, Nat.Prime p → P0 ≤ p →
      ∃ b : ℕ, 1 < b ∧ b < p ∧ Nat.Coprime p b ∧ (b : ℝ) / p ∈ Jstar ∧
        ∀ w : Word, 1 ≤ wordCost w → wordCost w ≤ budget c p →
          ¬ producesOne (schemeOfWord w) p b := by
  obtain ⟨P, hP⟩ := eventually_atTop.1 (hard_coprime hc0 hc_ub)
  refine ⟨P, fun p hp h => ?_⟩
  obtain ⟨b, hb, hlt, hc, hj, _, hno⟩ := hP p h
  rw [proper_eq_one hp] at hno
  exact ⟨b, hb, hlt, hc, hj, hno⟩

end ShortGCD.Modulus.Prime
