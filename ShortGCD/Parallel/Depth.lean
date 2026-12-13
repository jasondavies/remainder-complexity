module

public import ShortGCD.Parallel.Scale
public import ShortGCD.Parallel.Transfer
public import ShortGCD.Deterministic.IteratedLog

@[expose] public section

/-! # A depth consequence of a matching remainder lower bound
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

/-- Every width-n approximation circuit gives a bound at every sufficiently
large input length. The cost of the five input layers is included. -/
theorem threshold_transfer : ∃ C : ℕ, 0 < C ∧
    ∀ {N n m : ℕ} (A : Threshold n m), (n+3)^8192 ≤ N → 2*m ≤ n → A.correct →
      (sizeCost (2^N)+2)*m ≤ C*N*(A.levels.length+6) := by
  obtain ⟨C,hC,ht⟩ := transfer
  refine ⟨C,hC,?_⟩
  intro N n m A hn hm ha
  obtain ⟨P,s,hp,he,g,hlo,hhi⟩ := grid_exists hn
  obtain ⟨D,hd,hs⟩ := g.compile hm A ha
  have hw := g.small.trans_le (g.size_le.trans g.size)
  have h := ht hp he g.toPool hlo hhi (by omega) hs
  rwa [hd,show 5+A.levels.length+1 = A.levels.length+6 by omega] at h

open Deterministic

variable {m n a b k L N : ℕ}

/-- The scale of the packed-divisors upper bound, expressed without real rounding. -/
def Matching (L N : ℕ) :=
  N*bitLength (bitLength N) ≤ L*(sizeCost (2^N)+2)*bitLength N^2

def Hard (C a m : ℕ) :=
  ∀ {n : ℕ} (A : Threshold n m), n+3 ≤ m^a → 2*m ≤ n → A.correct →
    m*bitLength (bitLength m) ≤ C*A.levels.length*bitLength m^2

theorem positive_depth (A : Threshold n m) (h : A.correct) : 0 < A.levels.length := by
  have hp := (h 0 (by positivity)).pos
  by_contra! he
  have hl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero he)
  simp [Threshold.state,hl,operate,binary,value,digit] at hp

theorem length_bounds (hm : m ≤ N) (hn : N ≤ m^b) (h₀ : 0 < m) (hb : 0 < b) :
    bitLength (bitLength m) ≤ bitLength (bitLength N) ∧ bitLength N ≤ bitLength m*b := by
  constructor
  · exact Nat.succ_le_succ (Nat.log_mono_right (Nat.succ_le_succ (Nat.log_mono_right hm)))
  have he : m^b < (2^bitLength m)^b :=
    Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) m) hb.ne'
  rw [←pow_mul] at he
  exact Nat.log_lt_of_lt_pow (h₀.trans_le hm).ne' (hn.trans_lt he)

set_option exponentiation.threshold 8192 in
/-- A finite version of the implication, for every precision in a polynomial window. -/
theorem depth_transfer : ∃ C : ℕ, 0 < C ∧ ∀ {L a b m N : ℕ},
    Matching L N → m ≤ N → m^(a*8192) ≤ N → N ≤ m^b →
    0 < m → 0 < b → Hard (7*L*C*b^2) a m := by
  obtain ⟨C,hC,ht⟩ := threshold_transfer
  refine ⟨C,hC,?_⟩
  intro L a b m N hl hmn hlow hhigh hm hb n A hn hw ha
  have hN : (n+3)^8192 ≤ N :=
    (Nat.pow_le_pow_left hn _).trans ((pow_mul ..).symm.trans_le hlow)
  have h := ht A hN hw ha
  have hp := positive_depth A ha
  obtain ⟨h₁,h₂⟩ := length_bounds hmn hhigh hm hb
  apply Nat.le_of_mul_le_mul_left _ (hm.trans_le hmn)
  calc
    _ = N*bitLength (bitLength m)*m := by ring
    _ ≤ N*bitLength (bitLength N)*m := by gcongr
    _ ≤ L*(sizeCost (2^N)+2)*bitLength N^2*m := Nat.mul_le_mul_right _ hl
    _ = L*((sizeCost (2^N)+2)*m)*bitLength N^2 := by ring
    _ ≤ L*(C*N*(7*A.levels.length))*(bitLength m*b)^2 := by
      have he := h.trans (Nat.mul_le_mul_left _ (by omega : A.levels.length+6 ≤ 7*A.levels.length))
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ he) (Nat.pow_le_pow_left h₂ _)
    _ = _ := by ring

/-- Find a dyadic precision comparable to the required root of N. -/
theorem dyadic_window (hb : 0 < b) (hN : 2^((k+1)*b) ≤ N) :
    ∃ m ≥ k+1, m^b ≤ N ∧ N ≤ m^(2*b) := by
  let j := Nat.log 2 N / b
  have hj : k+1 ≤ j :=
    (Nat.le_div_iff_mul_le hb).mpr (Nat.le_log_of_pow_le (by decide) hN)
  have hlow : j*b ≤ Nat.log 2 N := Nat.div_mul_le_self ..
  have hhigh : Nat.log 2 N < (j+1)*b := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ hb
  have h₂ := Nat.mul_le_mul_right b (show j+1 ≤ j*2 by omega)
  rw [mul_assoc j] at h₂
  refine ⟨2^j,hj.trans Nat.lt_two_pow_self.le,?_,?_⟩
  · rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) hlow).trans
      (Nat.pow_log_le_self _ (by have := lt_of_lt_of_le (by positivity) hN; omega))
  · rw [←pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).trans_le
      (Nat.pow_le_pow_right (by decide) (hhigh.trans_le h₂)) |>.le

theorem often (hL : 0 < L) (h : ∀ K, ∃ N ≥ K, Matching L N) (a : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ k, ∃ m ≥ k, Hard C a m := by
  obtain ⟨C,hC,hh⟩ := depth_transfer
  let b := a*8192+1
  have hb : 0 < b := Nat.succ_pos _
  refine ⟨7*L*C*(2*b)^2,by positivity,?_⟩
  intro k
  obtain ⟨N,hN,hl⟩ := h (2^((k+1)*b))
  obtain ⟨m,hm,hu,hv⟩ := dyadic_window hb hN
  have hm' : 0 < m := by omega
  exact ⟨m,by omega,hh hl ((Nat.le_self_pow hb.ne' _).trans hu)
    ((Nat.pow_le_pow_right hm' (Nat.le_succ _)).trans hu) hv hm' (by positivity)⟩

theorem eventual (hL : 0 < L) (h : ∃ K, ∀ N ≥ K, Matching L N) (a : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∃ k, ∀ m ≥ k, Hard C a m := by
  obtain ⟨C,hC,hh⟩ := depth_transfer
  obtain ⟨K,hK⟩ := h
  let b := a*8192+1
  have hb : 0 < b := Nat.succ_pos _
  refine ⟨7*L*C*b^2,by positivity,K+1,?_⟩
  intro m hm n A
  have hm' : 0 < m := by omega
  have hu := Nat.le_self_pow hb.ne' m
  exact hh (hK _ ((show K ≤ m by omega).trans hu)) hu
    (Nat.pow_le_pow_right hm' (Nat.le_succ _)) le_rfl hm' hb A

end ShortGCD.Parallel
