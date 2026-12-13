module

public import Mathlib

@[expose] public section

/-! # Evaluation of a polynomial in one remainder

For a large base D, the modulus D - x identifies D with x and the
nonnegative value at x fits strictly below the modulus. The operation
count is independent of the degree.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset Polynomial

variable {x y b s D : ℕ} {f : ℕ[X]}

/-- Bound the degree and the sum of the coefficients. -/
structure Small (f : ℕ[X]) (s b : ℕ) : Prop where
  degree : f.natDegree ≤ s
  mass : f.eval 1 ≤ 2^b

lemma Small.bound (h : Small f s b) {t : ℕ} (hx : x ≤ 2^t) :
    f.eval x ≤ 2^(b+t*s) := by
  rw [pow_add, pow_mul]
  apply le_trans _ (Nat.mul_le_mul_right ((2^t)^s) h.mass)
  rw [eval_eq_sum_range, eval_eq_sum_range 1, sum_mul]
  apply sum_le_sum
  intro i hi
  rw [one_pow,mul_one]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left hx _).trans
    (Nat.pow_le_pow_right (by positivity) ((Nat.le_of_lt_succ (mem_range.mp hi)).trans h.degree))

theorem eval_rem (h : f.eval x + x < D) : f.eval D % (D-x) = f.eval x := by
  have hmod := Nat.modEq_sub (by omega : x ≤ D)
  have he : f.eval D ≡ f.eval x [MOD D-x] := by
    rw [eval_eq_sum_range, eval_eq_sum_range x]
    exact Nat.ModEq.sum fun i _ => (hmod.pow i).mul_left _
  exact Eq.trans he (Nat.mod_eq_of_lt (by omega : f.eval x < D-x))

def radix (s b : ℕ) := 2^(b*(s+1)+2)

theorem Small.radix_gt (h : Small f s b) (hx : x ≤ 2^b) :
    f.eval x + x < radix s b := by
  have h₁ := h.bound hx
  have h₂ := hx.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right b (b*s)))
  unfold radix
  rw [show b*(s+1) = b+b*s by ring, pow_add _ _ 2]
  have : 0 < (2:ℕ)^(b+b*s) := by positivity
  omega

theorem Small.decode (h : Small f s b) (hx : x ≤ 2^b) :
    f.eval (radix s b) % (radix s b - x) = f.eval x :=
  eval_rem (h.radix_gt hx)

theorem Small.constants (h : Small f s b) :
    radix s b ≤ 2^((b+2)*(s+1)^2) ∧
    f.eval (radix s b) ≤ 2^((b+2)*(s+1)^2) := by
  constructor
  · apply Nat.pow_le_pow_right (by decide : 0 < 2)
    nlinarith [Nat.zero_le (b*s*s)]
  · apply (h.bound (show radix s b ≤ 2^(b*(s+1)+2) from le_rfl)).trans
    apply Nat.pow_le_pow_right (by decide)
    nlinarith

end ShortGCD.Packed
