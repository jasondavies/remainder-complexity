module

public import Mathlib

@[expose] public section

/-! # A polynomial detecting divisibility at prime power precision

Replace minus one modulo p^e by p^e - 1 throughout. The resulting
polynomial has natural coefficients. Its nonnegative evaluation is
designed to be used with a single final reduction.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset Polynomial

variable {x p e T n m a b : ℕ}

def flip (n : ℕ) (f : ℕ[X]) := 1 + C (n-1) * f

def test (p e : ℕ) :=
  flip (p^e) ((flip (p^e) ((flip (p^e) (X^(p-1)))^e))^e)

@[simp] lemma eval_flip (n x : ℕ) (f : ℕ[X]) :
    eval x (flip n f) = 1 + (n-1) * f.eval x := by simp [flip]

lemma flip_zero (h : a ≡ 0 [MOD m]) : 1 + (n-1)*a ≡ 1 [MOD m] := by
  simpa using (Nat.ModEq.refl 1).add (h.mul_left (n-1))

lemma flip_one (h : a ≡ 1 [MOD m]) (hn : 0 < n) (hd : m ∣ n) :
    1 + (n-1)*a ≡ 0 [MOD m] := by
  have he := (Nat.ModEq.refl 1).add (h.mul_left (n-1))
  rw [mul_one,add_comm 1 (n-1), Nat.sub_add_cancel hn] at he
  exact he.trans hd.modEq_zero_nat

lemma lift_zero (h : a ≡ 0 [MOD p]) (e : ℕ) :
    a^e ≡ 0 [MOD p^e] :=
  (pow_dvd_pow_of_dvd (Nat.modEq_zero_iff_dvd.mp h) e).modEq_zero_nat

theorem eval_test (hp : p.Prime) (he : 0 < e) (x : ℕ) :
    (test p e).eval x ≡ (if p ∣ x then 1 else 0) [MOD p^e] := by
  simp only [test, eval_flip, eval_pow, eval_X]
  have hd : p ∣ p^e := dvd_pow_self _ he.ne'
  have hn := pow_pos hp.pos e
  split_ifs with hx
  · have h₁ : x^(p-1) ≡ 0 [MOD p] :=
      (hx.trans (dvd_pow_self _ (by have := hp.two_le; omega : p-1 ≠ 0))).modEq_zero_nat
    have h₂ := (flip_zero (n:=p^e) h₁).pow e
    rw [one_pow] at h₂
    exact flip_zero (lift_zero (flip_one h₂ hn hd) e)
  · have h₁ := Nat.ModEq.pow_card_sub_one_eq_one hp (hp.coprime_iff_not_dvd.mpr hx).symm
    have h₂ := (flip_zero (n:=p^e) (lift_zero (flip_one h₁ hn hd) e)).pow e
    rw [one_pow] at h₂
    exact flip_one h₂ hn (dvd_refl _)

lemma degree_flip (n : ℕ) (f : ℕ[X]) : (flip n f).natDegree ≤ f.natDegree := by
  apply natDegree_add_le_of_degree_le
  · simp
  · exact natDegree_C_mul_le ..

theorem degree_test (p e : ℕ) : (test p e).natDegree ≤ e*(e*p) := by
  refine (degree_flip ..).trans (natDegree_pow_le.trans (Nat.mul_le_mul_left _
    ((degree_flip ..).trans (natDegree_pow_le.trans (Nat.mul_le_mul_left _
      ((degree_flip ..).trans ?_))))))
  rw [natDegree_X_pow]
  omega

lemma bound_flip {f : ℕ[X]} (hn : 0 < n) (hb : 0 < b)
    (ha : f.eval 1 ≤ b) : (flip n f).eval 1 ≤ n*b := by
  rw [eval_flip]
  have he := Nat.mul_le_mul_left (n-1) ha
  have hs : (n-1)*b + b = n*b := by rw [← Nat.succ_mul, show (n-1).succ = n by omega]
  omega

theorem bound_test (hp : 0 < p) (e : ℕ) :
    (test p e).eval 1 ≤ p^(e+(e+e*e)*e) := by
  rw [pow_add,pow_mul p (e+e*e),pow_add p e,pow_mul p e]
  apply bound_flip (by positivity) (by positivity)
  rw [eval_pow]
  apply Nat.pow_le_pow_left
  apply bound_flip (by positivity) (by positivity)
  rw [eval_pow]
  exact Nat.pow_le_pow_left (by simp [Nat.add_sub_of_le (pow_pos hp e)]) _

/-- One term of the polynomial with an arbitrary integer weight w. -/
def weighted (T e p w : ℕ) := C ((T/p)^e * w) * test p e

theorem weighted_mod (hp : p.Prime) (he : 0 < e) (hd : p ∣ T) (x w : ℕ) :
    (weighted T e p w).eval x ≡
      (if p ∣ x then (T/p)^e * w else 0) [MOD T^e] := by
  have hh := ((eval_test hp he x).mul_left w).mul_left' ((T/p)^e)
  rw [← mul_pow,Nat.div_mul_cancel hd,← mul_assoc] at hh
  rw [weighted,eval_mul,eval_C]
  split_ifs with hv <;> simpa [hv] using hh

end ShortGCD.Packed
