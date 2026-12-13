module

public import ShortGCD.Packed.Rate

@[expose] public section

/-! # Choosing a single squarefree modulus and a round budget from the bit length
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

open Deterministic

variable {n k P : ℕ}

/-- All data required by the parallel algorithm. -/
structure Setting (n : ℕ) where
  primes : Finset ℕ
  T : ℕ
  d : ℕ
  D : ℕ
  H : ℕ
  factors : Pool (2*n) primes
  product : T = modulus primes
  cost : 0 < D ∧ D ≤ 2*n
  gain : 0 < d ∧ d ≤ n
  tail : 2*T ≤ 2^H
  dense : T ≤ D*#(goodResidues T (2^d))
  short : T ≤ 2^n

def Setting.rounds (p : Setting n) := n/p.d + 1 + p.H

theorem Setting.pos (p : Setting n) : 0 < p.T := p.product.symm ▸ p.factors.pos

theorem small (hn : 0 < n) :
    ∃ p : Setting n, p.d = 1 ∧ p.D = 2 ∧ p.H = 2 ∧ p.T = 2 := by
  refine ⟨⟨{2},2,1,2,2,⟨?_,?_,?_⟩,?_,⟨by decide,by omega⟩,⟨by decide,hn⟩,
    by decide,?_,(Nat.pow_le_pow_right (by decide) hn : 2^1 ≤ 2^n)⟩,rfl,rfl,rfl,rfl⟩
  · rw [card_singleton]; omega
  · simp [Nat.prime_two]
  · simpa using (show 2 ≤ 2*n by omega)
  · simp [modulus]
  · have h : 0 ∈ goodResidues 2 (2^1) := by simp [goodResidues]
    have hh := card_pos.mpr ⟨0,h⟩
    omega

lemma large (hn : 0 < n) (hk : 8 ≤ k) (he : k = Nat.log 2 n/8)
    (hp : P = 2^(2*k)) :
    ∃ p : Setting n, p.d = speed k ∧ p.D = P^4 ∧ p.H = P^2+1 ∧
      (p.rounds+1)*p.d ≤ 6*n := by
  have h₁ : P^4 ≤ n := by
    rw [hp,←pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      2*k*4 ≤ Nat.log 2 n)).trans (Nat.pow_log_le_self _ hn.ne')
  have h₀ : 0 < P := hp ▸ by positivity
  have h₂ : P ≤ n := le_trans (b:=P^4)
    (by simpa using Nat.pow_le_pow_right h₀ (show 1 ≤ 4 by decide)) h₁
  have hh : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  let j := Nat.log 2 k+1
  let r := k/j
  obtain ⟨s,h,hs,hs',hm⟩ := prime_family hk hp
  have hu : Pool P s := ⟨hs',fun p h₀ => (h p h₀).1,fun p h₀ => (h p h₀).2.2.2⟩
  have hr : r ≤ k := Nat.div_le_self ..
  have hj : k ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have hd := dense_residues h (by omega) (by omega : 2*r ≤ #s)
    hm (density_cost (show 2 ≤ j by unfold j; omega) hj (show r = k/j from rfl) hk hp)
  rw [← pow_mul] at hd
  have hl := (speed_le k).trans_eq hp.symm
  have hk' : 0 < speed k := lt_of_lt_of_le (by omega : 0 < k) (speed_ge (by omega))
  have ht : 2*modulus s ≤ 2^(P^2+1) := by
    rw [pow_succ,mul_comm 2]
    exact Nat.mul_le_mul_right _ hu.bound
  have hp' : Pool (2*n) s := by
    refine ⟨by omega,hu.prime,fun a ha => (hu.top a ha).trans (by omega)⟩
  have hb : modulus s ≤ 2^n := hu.bound.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.pow_le_pow_right h₀ (by decide : 2 ≤ 4)).trans h₁))
  let p : Setting n := ⟨s,modulus s,speed k,P^4,P^2+1,hp',rfl,⟨by positivity,by omega⟩,
    ⟨hk',hl.trans h₂⟩,ht,hd,hb⟩
  refine ⟨p,rfl,rfl,rfl,?_⟩
  change (n/speed k + 1 + (P^2+1) + 1)*speed k ≤ 6*n
  have h₃ : P^2*speed k ≤ n := by
    refine (Nat.mul_le_mul_left (P^2) hl).trans ?_
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right h₀ (by decide : 3 ≤ 4)).trans h₁
  linarith [Nat.div_mul_le_self n (speed k)]

def Fast (p : Setting n) := (p.rounds+1)*bitLength n^2 ≤ 20480*n*bitLength (bitLength n)

theorem configure (hn : 0 < n) : ∃ p : Setting n, Fast p := by
  let k := Nat.log 2 n/8
  rcases le_or_gt 8 k with hk|hk
  · obtain ⟨p,hp,_,_,ht⟩ := large hn hk rfl rfl
    have hb : bitLength n ≤ 16*k := by unfold k at hk; unfold bitLength k; omega
    have hl : bitLength k ≤ bitLength (bitLength n) :=
      Nat.succ_le_succ (Nat.log_mono_right (by unfold bitLength k; omega))
    have h₁ : bitLength n^2 ≤ 16^2*(2*p.d*bitLength (bitLength n)) := by
      apply (Nat.pow_le_pow_left hb 2).trans
      rw [mul_pow,hp]
      exact Nat.mul_le_mul_left _ ((square_speed (by omega)).trans (Nat.mul_le_mul_left _ hl))
    refine ⟨p,?_⟩
    unfold Fast
    calc
      _ ≤ (p.rounds+1)*(16^2*(2*p.d*bitLength (bitLength n))) :=
        Nat.mul_le_mul_left _ h₁
      _ = 512*((p.rounds+1)*p.d)*bitLength (bitLength n) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨p,hd,_,ht,_⟩ := small hn
  refine ⟨p,?_⟩
  have hb : bitLength n ≤ 64 := by unfold k at hk; unfold bitLength; omega
  have hr : p.rounds+1 ≤ 5*n := by rw [Setting.rounds,hd,ht,Nat.div_one]; omega
  unfold Fast
  calc
    _ ≤ (5*n)*64^2 := Nat.mul_le_mul hr (Nat.pow_le_pow_left hb _)
    _ = 20480*n := by ring
    _ ≤ _ := Nat.le_mul_of_pos_right _ (bitLength_pos _)

end ShortGCD.Bezout
