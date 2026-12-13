module

public import ShortGCD.Packed.Progress

@[expose] public section

/-! # Reusing the prefix up to the recursive threshold -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

namespace Prefix

open GreedyProbe Acceleration.Packet

variable {ℓ k P n m r C N t d a b : ℕ} {S : Finset ℝ} {e : ℕ → ℕ}

theorem reduce (D : FromPacket ℓ C) (h : Range k P n) (s : Segment e N)
    (hc : (e 0).Coprime (e 1)) (he : e 0 ≤ 2^(n/64)*e N)
    (hl : prefixLength (size ℓ) (speed k) ≤ N)
    (hs : ∀ j ≤ N, (e j:ℝ) ∈ S) (hm : (m:ℝ) ∈ S)
    (hp : 0 < m) (hm' : m ≤ 2^r) (hr : r ≤ n) :
    ∃ z t : ℕ, 0 < z ∧ z ≤ 2^(n/4) ∧ t*speed k ≤ stepFactor ℓ C*r ∧ Route S t {(z:ℝ)} := by
  induction r using Nat.strong_induction_on generalizing S m with
  | h r ih =>
    rcases le_or_gt m (2^(n/4)) with hsmall|hlarge
    · exact ⟨m,0,hp,hsmall,by simp,Route.drop (singleton_subset_iff.mpr hm)⟩
    obtain ⟨z,t,d,hz,hd,h₁,h₂,h₃⟩ := progress D h s hc he hl hs hm
      (hm'.trans (Nat.pow_le_pow_right (by decide) hr)) hlarge
    have hd' : d ≤ r :=
      Deterministic.Initialization.le_exponent
        ((Nat.le_mul_of_pos_right _ hz).trans (h₁.trans hm'))
    have h₄ : z ≤ 2^(r-d) := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^d)
      rw [←pow_add,Nat.add_sub_of_le hd']
      exact h₁.trans hm'
    obtain ⟨v,u,hv,hv',h₅,h₆⟩ := ih (r-d) (by omega)
      (fun j hj => mem_union_right {(z:ℝ)} (hs j hj))
      (mem_union_left _ (mem_singleton_self _)) hz h₄ (by omega)
    refine ⟨v,t+u,hv,hv',?_,h₃.retain_all.trans h₆⟩
    rw [add_mul]
    exact (Nat.add_le_add h₂ h₅).trans_eq (by rw [←mul_add,Nat.add_sub_of_le hd'])

theorem long_branch (D : FromPacket ℓ C) (h : Range k P n)
    (hab : b < a) (ha : a ≤ 2^n) (hc : a.Coprime b)
    (hl : prefixLength (size ℓ) (speed k) ≤ N)
    (hv : ∀ i ≤ N, 2^(n-n/64) < remainder a b i)
    (hd : Derives {a,b} N (euclidStore a b N)) :
    G a b*speed k ≤ (N+2)*speed k + stepFactor ℓ C*n+2*(sizeCost (2^(n/4))*speed k) := by
  have s : Segment (remainder a b) N :=
    segment_of_input hab (fun i hi => Nat.zero_lt_of_lt (hv (i+1) hi))
  have he : a ≤ 2^(n/64)*remainder a b N := by
    refine ha.trans ?_
    calc
      _ = 2^(n/64)*2^(n-n/64) := by rw [←pow_add,Nat.add_sub_of_le (Nat.div_le_self ..)]
      _ ≤ _ := Nat.mul_le_mul_left _ (hv N le_rfl).le
  have hs (i : ℕ) (hi : i ≤ N) : (remainder a b i:ℝ) ∈ up (euclidStore a b N) :=
    up_mem (mem_euclidStore (by omega))
  obtain ⟨z,t,hz,hz',ht,hr⟩ := reduce D h s hc he hl hs (up_mem (hd.subset
    (mem_insert_self ..))) (Nat.zero_lt_of_lt hab) ha le_rfl
  obtain ⟨j,V,hj,hstep,hm⟩ := hr.generate
  have hfinish := hd.trans hstep
  have h₁ := finish_from_modulus
    (hfinish.subset (mem_insert_self ..))
    (hfinish.subset (mem_insert_of_mem (mem_singleton_self _))) hm hz hz'
    (sizeCost_bound _)
  rw [hc.gcd_eq_one,Nat.gcd_one_right,←hc.gcd_eq_one] at h₁
  have hh := Nat.mul_le_mul_right (speed k) (G_le (hfinish.then_generate h₁))
  apply hh.trans
  have hi := (Nat.mul_le_mul_right _ hj).trans ht
  simp only [add_mul]
  omega

end Prefix

end ShortGCD.Packed
