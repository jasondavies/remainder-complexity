module

public import ShortGCD.Parallel.Threshold

@[expose] public section

/-! # Choosing a prime grid for every sufficiently large input length
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

variable {N n m k P : ℕ}

set_option exponentiation.threshold 8192 in
theorem precision_scale (hn : (n+3)^8192 ≤ N) (hk : k = Nat.log 2 N / 512) :
    8 ≤ k ∧ 2*capacity n ≤ 2^k := by
  have hu : (n+3)^16 < 2^(k+1) := by
    apply lt_of_not_ge
    intro h
    have h₁ : 2^((k+1)*512) ≤ (n+3)^(16*512) :=
      (pow_mul ..).trans_le ((Nat.pow_le_pow_left h 512).trans_eq (pow_mul ..).symm)
    have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : Nat.log 2 N + 1 ≤ (k+1)*512)
    exact (h₂.trans_le h₃).not_ge (h₁.trans hn)
  have h₁ := (Nat.pow_le_pow_left (show 2 ≤ n+3 by omega) 16).trans_lt hu
  have h₂ : 16 < k+1 := lt_of_not_ge fun he =>
    h₁.not_ge (Nat.pow_le_pow_right (by decide) he)
  have h₃ : 256*(n+3)^2 ≤ (n+3)^16 := by
    calc
      _ ≤ (n+3)^8*(n+3)^2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ n+3 by omega) 8)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
  rw [pow_succ 2 k] at hu
  unfold capacity
  omega

theorem grid_exists (hn : (n+3)^8192 ≤ N) :
    ∃ P s, 1024 ≤ P ∧ Even P ∧ Grid P n s ∧ P^256 ≤ N ∧ N ≤ 2^(P^4) := by
  let k := Nat.log 2 N / 512
  let P := 2^(2*k)
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hk : k = Nat.log 2 N / 512 := rfl
  obtain ⟨hk',hcap⟩ := precision_scale hn hk
  obtain ⟨s,hpr,_,hsize,hbig⟩ := prime_family hk' (show P = _ from rfl)
  have hp : 1024 ≤ P := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ 2*k)
  have h₀ : P = 2^k*2^k := by unfold P; rw [two_mul,pow_add]
  have h₁ := sixteen hk'
  have h₂ : capacity n ≤ #s := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 32*k)
    apply le_trans _ hbig
    rw [h₀, show 32*k*capacity n = 16*k*(2*capacity n) by ring]
    exact Nat.mul_le_mul h₁ hcap
  refine ⟨P,s,hp,?_,⟨⟨hsize,fun p h => (hpr _ h).1,fun p h => (hpr _ h).2.2.2⟩,
    h₂,fun p h => le_trans (by omega : capacity n ≤ 2^k) (hpr p h).2.2.1⟩,?_,?_⟩
  · exact Even.pow_of_ne_zero (by decide) (by omega : 2*k ≠ 0)
  · unfold P
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      2*k*256 ≤ Nat.log 2 N)).trans (Nat.pow_log_le_self _ hN.ne')
  · have h₃ : 256 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk'
    have h₄ : 16*k*256 ≤ P := (Nat.mul_le_mul h₁ h₃).trans_eq h₀.symm
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
      (Nat.pow_le_pow_right (by decide) ((show Nat.log 2 N+1 ≤ P by omega).trans
        (Nat.le_self_pow (by decide) _)))
