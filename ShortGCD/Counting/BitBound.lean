module

public import ShortGCD.Counting.Counts
public import ShortGCD.Deterministic.IteratedLog

@[expose] public section

/-! # Power-of-two versions of the joint count

For transparent constants we use the coarser bound O((k+1) log n) on
the logarithmic overhead. The optimized estimate is `rankin`.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

open Deterministic

variable {k n Y : ℕ}

lemma flags_bound (k : ℕ) : flags k ≤ 2 ^ (9*(k+1)) := by
  have h : k+2 ≤ 2 ^ (k+1) := Nat.lt_two_pow_self
  unfold flags
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))))
  rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, ← pow_succ',
    ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma limit_eq (k Y : ℕ) : limit k Y = 2 ^ (1+3*k) * Y := by
  rw [limit, pow_add, pow_mul]
  rfl

private lemma log_bound (hk : k ≤ 2*n) (hY : 0 < Y) (hy : Y ≤ 2^(2*n)) :
    Real.log (limit k Y) ≤ 8 * (n : ℝ) + 2 := by
  have he : limit k Y ≤ 2^(8*n+2) := by
    rw [limit_eq]
    apply le_trans (Nat.mul_le_mul_left _ hy)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < limit k Y := by unfold limit; positivity
  have hr : (limit k Y : ℝ) ≤ 2 ^ (8*n+2) := by exact_mod_cast he
  apply le_trans (Real.log_le_log (by exact_mod_cast hp) hr)
  rw [Real.log_pow]
  have ht := Real.log_two_lt_d9
  push_cast
  nlinarith [show 0 ≤ (n:ℝ) by positivity]

private lemma tail_bound (hn : 0 < n) (hk : k ≤ 2*n) (hY : 0 < Y) (hy : Y ≤ 2^(2*n)) :
    Real.exp 1 * (1 + Real.log (limit k Y) / slots k) ≤ (2 : ℝ)^(7*bitLength n) := by
  have hp : 1 ≤ limit k Y := Nat.succ_le_iff.2 (by unfold limit; positivity)
  have hl : 0 ≤ Real.log (limit k Y) := Real.log_nonneg (by exact_mod_cast hp)
  have hm : 1 ≤ (slots k : ℝ) := by exact_mod_cast (show 1 ≤ slots k by unfold slots; omega)
  have hd := (div_le_self hl hm).trans (log_bound hk hY hy)
  have he : 33*n ≤ 2^(7*bitLength n) := by
    have hw : n < 2^bitLength n := Nat.lt_pow_succ_log_self (by decide) _
    apply le_trans (Nat.mul_le_mul (by decide : 33 ≤ 2^6) hw.le)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := bitLength_pos n; omega)
  apply le_trans _ (show 33*(n:ℝ) ≤ 2^(7*bitLength n) by exact_mod_cast he)
  apply le_trans (mul_le_mul Real.exp_one_lt_three.le (add_le_add_right hd 1)
    (by positivity) (by norm_num))
  linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]

theorem count_bits (hn : 0 < n) (hk : k ≤ 2*n) (hY : 0 < Y) (hy : Y ≤ 2^(2*n)) :
    count k Y ≤ Y * 2^(40*(k+1)*bitLength n) := by
  have h : count k Y ≤ flags k * (limit k Y * (2^(7*bitLength n))^slots k) := by
    have hp : 1 ≤ limit k Y := Nat.succ_le_iff.2 (by unfold limit; positivity)
    have hl : 0 ≤ Real.log (limit k Y) := Real.log_nonneg (by exact_mod_cast hp)
    have hr := tail_bound hn hk hY hy
    have h := (rankin k hY).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity))
      (by positivity))
    exact_mod_cast h
  apply h.trans
  apply (Nat.mul_le_mul_right _ (flags_bound k)).trans
  rw [limit_eq, ← pow_mul, slots_eq, show ∀ p q a r : ℕ, p * (q * a * r) = a * (p * q * r)
    from fun _ _ _ _ => by ring, ← pow_add, ← pow_add]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [bitLength_pos n]

private lemma adj_bound {Z t : ℕ} (he : Z ≤ t) (hp : 1 ≤ t) : (Z.sqrt + 1)^2 ≤ 4*t := by
  nlinarith [(Nat.sqrt_le Z).trans he, Nat.le_mul_self Z.sqrt]

/-- An elementary power-of-two estimate for one graph. -/
theorem Graph.joint_bits (g : Graph k) (hn : 0 < n) (hk : k ≤ 2*n) (hY : 0 < Y)
    (hy : Y ≤ 2^(2*n)) {G : Finset Point} (hG : ∀ x ∈ G, Box (2^n) x) :
    (g.cheap G Y).card ^ 2 ≤ 2^(2*n) * Y * 2^(50*(k+1)*bitLength n) := by
  have he := adj_bound (count_bits hn hk hY hy) (Nat.succ_le_iff.2 (by positivity))
  apply (Nat.pow_le_pow_left (g.joint_box hG Y) 2).trans
  rw [mul_pow, mul_pow]
  apply (Nat.mul_le_mul_left _ he).trans
  calc
    _ = 2^(2*n) * Y * (900 * 2^(40*(k+1)*bitLength n)) := by
      rw [mul_comm 2 n, pow_mul]
      ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply (Nat.mul_le_mul_right _ (by decide : 900 ≤ 2^10)).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith [bitLength_pos n])

end ShortGCD.Counting
