module

public import ShortGCD.Packed.Density
public import ShortGCD.Packed.Multiplier

@[expose] public section

/-! # Choosing the primes by Chebyshev's elementary estimate -/

noncomputable section

namespace ShortGCD.Packed

open Finset

variable {k P n r j : ℕ}

lemma sixteen (hk : 8 ≤ k) : 16*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

lemma prime_lower (hk : 8 ≤ k) (hp : P = 2^(2*k)) :
    P ≤ 4*k * #(Nat.primesLE P) := by
  have hk' := sixteen hk
  have h₁ : 4*k+2 ≤ P := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 2*k)
    omega
  have h₂ : Real.log (P:ℝ) = 2*k*Real.log 2 := by
    rw [hp, Nat.cast_pow,Real.log_pow]; push_cast; ring
  have h₃ : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have h₄ : Real.log ((P:ℝ)+1) ≤ 2*k*Real.log 2 + Real.log 2 := by
    rw [← h₂, ← Real.log_mul (by exact_mod_cast (show P ≠ 0 by omega)) (by norm_num)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (show P+1 ≤ P*2 by omega))
  have hl := (div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < P by omega)))).mp
    (Chebyshev.pi_ge P)
  rw [h₂] at hl
  have hg : (4:ℝ)*k+2 ≤ P := by exact_mod_cast h₁
  rw [Nat.primesLE_card_eq_primeCounting]
  suffices ho : (P:ℝ) ≤ 4*k*P.primeCounting by exact_mod_cast ho
  apply le_of_mul_le_mul_right _ h₃
  linarith [mul_le_mul_of_nonneg_right hg h₃.le]

theorem prime_family (hk : 8 ≤ k) (hp : P = 2^(2*k)) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 2*#s ≤ p ∧ 2^k ≤ p ∧ p ≤ P) ∧
      2*k ≤ #s ∧ #s ≤ P ∧ P ≤ 32*k*#s := by
  have hl := prime_lower hk hp
  have hk' := sixteen hk
  let n := P/(16*k)
  have hk₀ : 0 < 16*k := by omega
  have hn : 2^k ≤ n := by
    apply (Nat.le_div_iff_mul_le hk₀).mpr
    rw [hp,pow_mul']
    exact (Nat.mul_le_mul_left _ hk').trans_eq (by ring)
  have hn' : 16*k*n ≤ P := Nat.mul_div_le ..
  have hn'' : 4*n ≤ #(Nat.primesLE P) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4*k)
    linarith
  have hs : n ≤ #((Nat.primesLE P) \ range (2*n)) := by
    have h := le_card_sdiff (range (2*n)) (Nat.primesLE P)
    rw [card_range] at h
    omega
  obtain ⟨s,hs',he⟩ := exists_subset_card_eq hs
  rw [← he] at hn
  refine ⟨s,?_,by omega, ?_,?_⟩
  · intro p hh
    obtain ⟨ha,hb⟩ := mem_sdiff.mp (hs' hh)
    rw [mem_range] at hb
    exact ⟨Nat.prime_of_mem_primesLE ha,by omega,by omega,Nat.le_of_mem_primesLE ha⟩
  · rw [he]
    exact Nat.div_le_self ..
  · rw [he]
    have h₀ : 0 < n := by omega
    have hi : P < 16*k*(n+1) := Nat.lt_mul_div_succ _ hk₀
    nlinarith

lemma density_cost (hj : 2 ≤ j) (hk : k ≤ 2^j) (hr : r = k/j) (hk' : 8 ≤ k)
    (hp : P = 2^(2*k)) : 2 * (2*(32*k)*r)^r ≤ P^4 := by
  have h₀ : r ≤ k := hr ▸ Nat.div_le_self ..
  have h₁ : 2*(32*k)*r ≤ 2^(6+j+j) := by
    rw [pow_add, pow_add]
    norm_num
    exact (show 2*(32*k)*r = 64*k*r by ring).le.trans (by gcongr; omega)
  calc
    _ ≤ 2*(2^(6+j+j))^r := by gcongr
    _ = 2^(1+(6+j+j)*r) := by rw [pow_add 2 1,pow_one,pow_mul 2 (6+j+j)]
    _ ≤ _ := by
      rw [hp,←pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have he : j*r ≤ k := hr ▸ Nat.mul_div_le ..
      nlinarith

/-- Assumptions needed by the arithmetic circuit, independent of the
sampling argument. -/
structure Pool (P : ℕ) (s : Finset ℕ) : Prop where
  size : #s ≤ P
  prime : ∀ p ∈ s, Nat.Prime p
  top : ∀ p ∈ s, p ≤ P

variable {s l : Finset ℕ}

theorem Pool.pos (h : Pool P s) : 0 < modulus s := modulus_pos h.prime

theorem Pool.bound (h : Pool P s) : modulus s ≤ 2^(P^2) := by
  apply le_trans (modulus_bounds (s:=s) (A:=0) fun p hp => ⟨Nat.zero_le _,h.top p hp⟩).2
  rw [sq,pow_mul]
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
    (Nat.pow_le_pow_right (by positivity) h.size)

theorem ready_list (hk : 8 ≤ k) (hp : P = 2^(2*k))
    (hj : 2 ≤ j) (hj' : k ≤ 2^j) (hr : r = k/j) :
    ∃ s l : Finset ℕ, Pool P s ∧
      GoodList (modulus s) (P^4) (P^4) (goodResidues (modulus s) (2^(k*r))) l := by
  obtain ⟨s,h,hs,hs',hm⟩ := prime_family hk hp
  have h₀ : Pool P s := ⟨hs',fun p h₀ => (h p h₀).1,fun p h₀ => (h p h₀).2.2.2⟩
  have hr' : r ≤ k := hr ▸ Nat.div_le_self ..
  have hd := dense_residues h (by omega) (by omega : 2*r ≤ #s)
    hm (density_cost hj hj' hr hk hp)
  rw [← pow_mul] at hd
  obtain ⟨l,hl⟩ := multiplier_list h₀.pos (filter_subset _ _) hd (P^4)
  exact ⟨s,l,h₀,hl⟩

end ShortGCD.Packed
