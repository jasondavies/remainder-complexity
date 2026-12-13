module

public import ShortGCD.Acceleration.Main
public import ShortGCD.NoCopies

@[expose] public section

/-! # Logarithmic speedup with no copies or initialised scratch space
-/

noncomputable section

namespace ShortGCD.Acceleration

open Register Deterministic GreedyProbe
open scoped Classical

/-- One extra instruction still gives the uniform rate even for
zero inputs. This estimate applies after adding a specialized search. -/
theorem extra_instruction {k : ℕ} {P : Program k} (he : Efficient P) (hr : Rate P) :
    (∃ B : ℕ, 0 < B ∧ ∀ a b u : ℕ, min a b ≤ u * Nat.gcd a b →
      bitLength (bitLength u) * (time P a b+1) ≤ B * bitLength u) ∧
    (∀ r : ℝ, 0 < r → ∃ A : ℕ, ∀ a b : ℕ, A ≤ a → 0 < b →
      ((time P a b+1 : ℕ) : ℝ) < r * Real.logb 2 a) := by
  have htime (a b : ℕ) : 1 ≤ time P a b := by
    have ht := (he.total a b).standard
    by_contra! h
    rw [show time P a b = 0 by omega] at ht
    exact ht
  constructor
  · obtain ⟨B,hB,h⟩ := hr.integer
    obtain ⟨K,hK⟩ := he.linear
    have hm : 0 < max B K := lt_of_lt_of_le hB (le_max_left _ _)
    refine ⟨2*max B K,by positivity,?_⟩
    intro a b u hu
    have h₁ : time P a b+1 ≤ 2*time P a b := by have := htime a b; omega
    apply (Nat.mul_le_mul_left _ h₁).trans
    rw [Nat.mul_left_comm,Nat.mul_assoc 2]
    apply Nat.mul_le_mul_left
    rcases (min a b).eq_zero_or_pos with hz|hp
    · have hs : time P a b ≤ K := by simpa [Deterministic.length,hz] using hK a b
      have hl : Primitive.bits (Primitive.bits u) ≤ Primitive.bits u :=
        Nat.log_lt_self _ (bitLength_pos u).ne'
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (hs.trans (le_max_right _ _)) hl
    · obtain ⟨ha,hb⟩ := lt_min_iff.mp hp
      exact (h a b u ha hb (Nat.div_le_of_le_mul (hu.trans_eq (Nat.mul_comm _ _)))).trans
        (Nat.mul_le_mul_right _ (le_max_left _ _))
  · intro r hr
    obtain ⟨A,hA⟩ := Filter.eventually_atTop.mp (he.uniform (half_pos hr))
    refine ⟨A,?_⟩
    intro a b ha hb
    have hp : (1:ℝ) ≤ time P a b := by exact_mod_cast htime a b
    push_cast
    linarith [hA a ha b hb]

/-- The three-instruction model of `ShortGCD.Primitive` suffices.
The simulated halt costs at most one extra instruction in total. -/
theorem primitive_counterexample : Primitive.FastGCD := by
  obtain ⟨k,hk,P,hd,he,hr⟩ := program
  obtain ⟨m,Q,hQ⟩ := NoCopies.compile hk P hd
  exact ⟨k,hk,m,Q,fun a b => time P a b+1,
    fun a b scratch => hQ a b scratch _ _ (he.total a b).standard,extra_instruction he hr⟩

end ShortGCD.Acceleration
