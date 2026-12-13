module

public import ShortGCD.Residues.Spectrum
public import ShortGCD.Lucas.Optimal

@[expose] public section

/-! # Exact intrinsic cost on all scaled Fibonacci pairs -/

namespace ShortGCD.Lucas
open Nat (fib)
open TotalGuess (divisions)

variable {n g : ℕ}

/-- With just zero tests we can either run Euclid in `n-2` calls
or spend two extra calls verifying a shortest generation. -/
theorem fibonacci_certificate (hg : 0 < g) (hn : 3 ≤ n) (d : ℕ) :
    Book.callsGcd (g*fib n) (g*fib (n-1)) ≤ d ↔
      n ≤ d+2 ∨ 2 ≤ d ∧ n ≤ (2^(d-1)+2)/3+2 := by
  have hp : 0 < n := by omega
  have hb := Nat.mul_pos hg (Nat.fib_pos.mpr (show 0 < n-1 by omega))
  have ha : g*fib (n-1) < g*fib n := by
    rw [← fibonacci,← fibonacci]
    exact Nat.mul_lt_mul_of_pos_left (strict (by decide : 0 < 1) hn (by omega)) hg
  have he : divisions (g*fib n) (g*fib (n-1)) = n-2 := by
    simpa [Nat.sub_add_cancel (show 1 ≤ n by omega),Nat.sub_sub] using
      ThreeRegisters.fib_length (show 2 ≤ n-1 by omega) hg
  rw [Book.callsGcd_exact ha hb,he]
  by_cases hd : 2 ≤ d
  · have h := (fibonacci_exact hg hp (d-2)).1
    rw [show d-2+1 = d-1 by omega] at h
    omega
  · omega

/-- On the noncoprime multiples even one-tests cannot lower the
intrinsic cost of gcd or coprimeness. -/
theorem fibonacci_multiple (hg : 1 < g) (hn : 3 ≤ n) (d : ℕ) :
    (Book.callsRemGcd (g*fib n) (g*fib (n-1)) ≤ d ↔
      n ≤ d+2 ∨ 2 ≤ d ∧ n ≤ (2^(d-1)+2)/3+2) ∧
    (Book.callsCoprimeness (g*fib n) (g*fib (n-1)) ≤ d ↔
      n ≤ d+2 ∨ 2 ≤ d ∧ n ≤ (2^(d-1)+2)/3+2) := by
  have hc : ¬Nat.Coprime (g*fib n) (g*fib (n-1)) := by
    rw [Nat.coprime_iff_gcd_eq_one,← fibonacci,← fibonacci,common 1 g (by omega)]
    exact hg.ne'
  rw [Book.callsCoprimeness_eq_callsRemGcd,and_self,Book.callsRemGcd_eq,
    callsRemGcd_eq_callsGcd hc,← Book.callsGcd_eq]
  exact fibonacci_certificate (by omega) hn d

end ShortGCD.Lucas
