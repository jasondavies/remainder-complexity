module

public import ShortGCD.ThreeRegisters
public import ShortGCD.Lucas.Products

@[expose] public section

/-! # Four calls versus an arbitrary prescribed Euclidean length

An explicit first quotient makes the four-call construction work
on a Fibonacci tail, at every length at least four and every gcd.
The two-register lower bound is linear in the bit length here.
-/

namespace ShortGCD.ThreeRegisters

open Register TotalGuess
open Nat (fib)
variable {n a b r g : ℕ}

def lead (n : ℕ) := if Even n then fib (n-1) else fib (n-2)
def first (n : ℕ) := lead n * fib (n+1) + fib n

lemma inverse (hn : 4 ≤ n) :
    lead n * fib (n+1) = fib n * (if Even n then fib n else fib (n-1)) + 1 := by
  have hc := Lucas.cassini 1 (show 0 < n by omega)
  simp only [Lucas.fibonacci,pow_succ] at hc
  unfold lead
  split
  next he =>
    rw [he.neg_one_pow] at hc
    exact_mod_cast (show (fib (n-1):ℤ)*fib (n+1) = (fib n:ℤ)*fib n+1 by linarith)
  next he =>
    rw [(Nat.not_even_iff_odd.mp he).neg_one_pow] at hc
    have h₁ : (fib (n+1):ℤ) = (fib (n-1):ℤ)+fib n := by
      exact_mod_cast (by simpa [Nat.sub_add_cancel (show 1 ≤ n by omega),
        show n-1+2 = n+1 by omega] using Nat.fib_add_two (n:=n-1) :
          fib (n+1) = fib (n-1)+fib n)
    have h₂ : (fib (n-2):ℤ) = fib n - (fib (n-1):ℤ) := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast (by simpa [Nat.sub_add_cancel (show 2 ≤ n by omega),
        show n-2+1 = n-1 by omega] using (Nat.fib_add_two (n:=n-2)).symm :
          fib (n-2)+fib (n-1) = fib n)
    exact_mod_cast (show (fib (n-2):ℤ)*fib (n+1) = (fib n:ℤ)*fib (n-1)+1 by
      rw [h₂]
      linear_combination hc + (fib n:ℤ)*h₁)

lemma fib_length (hn : 2 ≤ n) (hg : 0 < g) :
    divisions (g*fib (n+1)) (g*fib n) = n-1 := by
  induction n,hn using Nat.le_induction with
  | base =>
    have he : fib 3 = 2 := by decide
    rw [he,Nat.fib_two,mul_one,divisions_step _ hg.ne',Nat.mul_mod_right,divisions_zero]
  | succ n hn ih =>
    have hs := Lucas.mod_step (by decide : 0 < 1) hn
    simp only [Lucas.fibonacci] at hs
    rw [divisions_step _ (Nat.mul_pos hg (Nat.fib_pos.mpr (Nat.succ_pos _))).ne',
      Nat.mul_mod_mul_left,show n+1+1 = n+2 by omega,hs,ih]
    omega

lemma example_pattern (hn : 4 ≤ n) (hg : 0 < g) :
    GapExample.Pattern (g*first n) (g*fib (n+1)) (g*fib n) := by
  have hf := Nat.fib_lt_fib_succ (show 2 ≤ n by omega)
  have hu : 1 < fib (n-1) :=
    (Nat.fib_lt_fib (by decide : 2 ≤ 2)).mpr (show 2 < n-1 by omega)
  have hv := Nat.fib_lt_fib_succ (show 2 ≤ n-1 by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at hv
  have hr : first n % fib (n+1) = fib n := by
    rw [first,mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hf]
  have hs : first n % fib n = 1 := by
    rw [first,Nat.add_mod_right,inverse hn,Nat.mul_add_mod,Nat.mod_eq_of_lt (hu.trans hv)]
  have ht := Lucas.mod_step (by decide : 0 < 1) (show 2 ≤ n-1 by omega)
  simp only [Lucas.fibonacci,show n-1+2 = n+1 by omega,
    Nat.sub_add_cancel (show 1 ≤ n by omega)] at ht
  have he : Nat.gcd (g*first n) (g*fib (n+1)) = g := by
    rw [Nat.gcd_mul_left,Nat.gcd_comm,Nat.gcd_rec,hr,
      (Nat.fib_coprime_fib_succ n).gcd_eq_one,mul_one]
  have hp : 0 < lead n := by unfold lead; split <;> exact Nat.fib_pos.mpr (by omega)
  have ha : fib (n+1) < first n :=
    (Nat.le_mul_of_pos_left _ hp).trans_lt (Nat.lt_add_of_pos_right (by omega : 0 < fib n))
  constructor <;> try simp only [he,Nat.mul_mod_mul_left,hr,hs,ht,mul_one]
  · exact hg
  · simpa using Nat.mul_lt_mul_of_pos_left (hu.trans hv) hg
  · exact Nat.mul_lt_mul_of_pos_left hf hg
  · exact Nat.mul_lt_mul_of_pos_left ha hg
  · simpa using Nat.mul_lt_mul_of_pos_left hu hg

lemma first_size (hn : 4 ≤ n) : first n < 2^(2*n) := by
  have h : fib (n-1) < fib n := by
    simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using
      Nat.fib_lt_fib_succ (show 2 ≤ n-1 by omega)
  have hv : lead n < fib n := by
    unfold lead
    split
    · exact h
    apply lt_of_le_of_lt _ h
    simpa only [show n-2+1 = n-1 by omega] using Nat.fib_le_fib_succ (n:=n-2)
  have hf := Nat.fib_lt_fib_succ (show 2 ≤ n by omega)
  have he (k : ℕ) : fib (k+1) ≤ 2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.fib_add_two,pow_succ,mul_two]
      exact Nat.add_le_add (Nat.fib_le_fib_succ.trans ih) ih
  rw [two_mul,pow_add]
  calc
    first n < lead n*fib (n+1)+fib (n+1) := Nat.add_lt_add_left hf _
    _ = (lead n+1)*fib (n+1) := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul (hv.trans_le (hf.le.trans (he n))) (he n)

/-- Every length n ≥ 4, every positive scale g. The larger number
after division by the gcd has at most 2n bits. -/
theorem examples (hn : 4 ≤ n) (hg : 0 < g) :
    let a := g*first n
    let b := g*fib (n+1)
    a < g*2^(2*n) ∧ Nat.gcd a b = g ∧ divisions a b = n ∧
      Gain a b (g*fib n) := by
  have h := gain (example_pattern hn hg)
  refine ⟨Nat.mul_lt_mul_of_pos_left (first_size hn) hg,?_,?_,h⟩
  · rw [h.2.2.1,Nat.gcd_mul_left,Nat.gcd_comm (fib (n+1)),
      (Nat.fib_coprime_fib_succ n).gcd_eq_one,mul_one]
  rw [h.2.2.2.1,fib_length (by omega) hg]
  omega

end ShortGCD.ThreeRegisters
