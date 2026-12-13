module

public import Mathlib

@[expose] public section

/-! # Consecutive Lucas numbers with a single repeated quotient

U c n is the Lucas sequence of the first kind with parameters c
and -1. For c = 1 these are the Fibonacci numbers. The input
can be scaled by any common factor. Neither c nor the indices
are given to the program.
-/

namespace ShortGCD.Lucas

variable {c g i j k m n r s t x y z : ℕ}

def U (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => c * U c (n+1) + U c n

@[simp] theorem zero (c : ℕ) : U c 0 = 0 := by rw [U]
@[simp] theorem one (c : ℕ) : U c 1 = 1 := by rw [U]
theorem step (c n : ℕ) : U c (n+2) = c * U c (n+1) + U c n := by rw [U]
@[simp] theorem two (c : ℕ) : U c 2 = c := by simp [step]

theorem fibonacci (n : ℕ) : U 1 n = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp
  | more n ih ih' => simp [step,Nat.fib_add_two,ih,ih',Nat.add_comm]

lemma sum_le (hc : 0 < c) (n : ℕ) : U c (n+1) + U c n ≤ U c (n+2) := by
  rw [step]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hc) _

lemma mono (hc : 0 < c) : Monotone (U c) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero => simp
  | succ i => exact (Nat.le_add_right ..).trans (sum_le hc i)

lemma pos (hc : 0 < c) (hn : 0 < n) : 0 < U c n :=
  lt_of_lt_of_le (by rw [one]; decide : 0 < U c 1) (mono hc hn)

lemma lt_next (hc : 0 < c) (hn : 2 ≤ n) : U c n < U c (n+1) := by
  obtain _|n := n
  · omega
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (pos hc (show 0 < n by omega))) (sum_le hc n)

lemma strict (hc : 0 < c) (hn : 3 ≤ n) (hi : i < n) : U c i < U c n := by
  obtain _|n := n
  · omega
  exact (mono hc (show i ≤ n by omega)).trans_lt (lt_next hc (by omega : 2 ≤ n))

lemma twice (hc : 0 < c) (hn : 2 ≤ n) : 2*U c n < U c (n+2) := by
  rw [two_mul]
  exact lt_of_lt_of_le (Nat.add_lt_add_right (lt_next hc hn) _) (sum_le hc _)

theorem mod_step (hc : 0 < c) (hn : 2 ≤ n) :
    U c (n+2) % U c (n+1) = U c n := by
  rw [step, Nat.mul_comm c,Nat.mul_add_mod,Nat.mod_eq_of_lt (lt_next hc hn)]

lemma mod_first (c : ℕ) : U c 3 % U c 2 = 1 % U c 2 := by
  rw [step c 1,Nat.mul_comm c,Nat.mul_add_mod,one]

theorem gcd (c n : ℕ) : Nat.gcd (U c (n+1)) (U c n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step, Nat.gcd_comm,Nat.gcd_rec,Nat.mul_comm c,Nat.mul_add_mod,← Nat.gcd_rec]
    exact ih

lemma growth (hc : 0 < c) (n : ℕ) : (c+1)^n ≤ U c (2*n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega,step,pow_succ',add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih.trans (mono hc (by omega)))) ih

lemma growth_at (hc : 0 < c) (hn : 0 < n) : (c+1)^((n-1)/2) ≤ U c n :=
  (growth hc _).trans (mono hc (by omega))

end ShortGCD.Lucas
