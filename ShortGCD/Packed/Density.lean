module

public import Mathlib

@[expose] public section

/-! # Many residues have a large gcd with a product of primes

For every choice of r of the primes we count just the residues for
which these are exactly the common primes. The remaining totient loses
at most a factor two.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset

variable {s u : Finset ℕ} {m n r P A D : ℕ}

/-- Product of a finite set of natural numbers. -/
def modulus (s : Finset ℕ) := ∏ p ∈ s, p

theorem modulus_pos (h : ∀ p ∈ s, p.Prime) : 0 < modulus s :=
  prod_pos fun p hp => (h p hp).pos

theorem modulus_bounds (h : ∀ p ∈ s, A ≤ p ∧ p ≤ P) :
    A^#s ≤ modulus s ∧ modulus s ≤ P^#s := by
  constructor
  · simpa [modulus] using prod_le_prod (s:=s) (f:=fun _ => A) (g:=id)
      fun p hp => (h p hp).1
  · simpa [modulus] using prod_le_prod (s:=s) (f:=id) (g:=fun _ => P)
      fun p hp => (h p hp).2

theorem totient_loss (h : ∀ p ∈ s, p.Prime ∧ m ≤ p) :
    m * modulus s ≤ m * (modulus s).totient + #s * modulus s := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p s hp ih =>
    obtain ⟨hp',hm⟩ := h p (mem_insert_self ..)
    have hi := ih (fun q hq => h q (mem_insert_of_mem hq))
    have hφ := Nat.totient_super_multiplicative p (modulus s)
    rw [Nat.totient_prime hp'] at hφ
    have he : p * (modulus s).totient ≤ (p*modulus s).totient + (modulus s).totient := by
      simpa [Nat.sub_add_cancel hp'.pos,add_mul] using
        (show (p-1+1)*(modulus s).totient ≤ _ by rw [add_mul,one_mul]; gcongr)
    rw [show modulus (insert p s) = p * modulus s by simp [modulus,hp],card_insert_of_notMem hp]
    linarith [Nat.mul_le_mul_left p hi, Nat.mul_le_mul_left m he,
      Nat.mul_le_mul hm (Nat.totient_le (modulus s))]

theorem totient_half (hn : 0 < n) (hs : #s ≤ n)
    (h : ∀ p ∈ s, p.Prime ∧ 2*n ≤ p) :
    modulus s ≤ 2 * (modulus s).totient := by
  apply Nat.le_of_mul_le_mul_left _ hn
  linarith [totient_loss h, Nat.mul_le_mul_right (modulus s) hs]

def goodResidues (T G : ℕ) := (range T).filter fun i => G ≤ T.gcd i

private theorem subset_hit (h : ∀ p ∈ s, p.Prime ∧ 2*#s ≤ p ∧ A ≤ p ∧ p ≤ P)
    (hn : 0 < #s) (hu : u ∈ s.powersetCard r) :
    modulus s ≤ 2*P^r * #{i ∈ range (modulus s) | (modulus s).gcd i = modulus u} := by
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hu
  have hm : modulus s = modulus (s \ u) * modulus u := (prod_sdiff hs).symm
  have hp := modulus_pos (s:=u) fun p hp => (h p (hs hp)).1
  have hb := (modulus_bounds (s:=u) fun p hp => (h p (hs hp)).2.2).2
  have hc := totient_half (s:=s \ u) hn (card_le_card sdiff_subset)
    fun p hp => ⟨(h p (mem_sdiff.mp hp).1).1,(h p (mem_sdiff.mp hp).1).2.1⟩
  rw [he] at hb
  have hd : modulus u ∣ modulus s := hm.symm ▸ dvd_mul_left _ _
  rw [← Nat.totient_div_of_dvd hd,hm,Nat.mul_div_cancel _ hp]
  exact (Nat.mul_le_mul hc hb).trans_eq (by ring)

theorem good_card (h : ∀ p ∈ s, p.Prime ∧ 2*#s ≤ p ∧ A ≤ p ∧ p ≤ P) (hn : 0 < #s) (r : ℕ) :
    (#s).choose r * modulus s ≤ 2*P^r * #(goodResidues (modulus s) (A^r)) := by
  let f := fun u : Finset ℕ => (range (modulus s)).filter fun i => (modulus s).gcd i = modulus u
  have hs : (s.powersetCard r).biUnion f ⊆ goodResidues (modulus s) (A^r) := by
    intro i hi
    obtain ⟨u,hu,hi⟩ := mem_biUnion.mp hi
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hu
    obtain ⟨hl,hg⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hl,?_⟩
    rw [hg,←he]
    exact (modulus_bounds (s:=u) fun p hp => (h p (hs hp)).2.2).1
  have hdisj : (↑(s.powersetCard r) : Set (Finset ℕ)).PairwiseDisjoint f := by
    intro u hu v hv hne
    apply disjoint_left.mpr
    intro i hi hi'
    have he : modulus u = modulus v := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hi').2
    have h₁ : (modulus u).primeFactors = u :=
      Nat.primeFactors_prod fun p hp => (h p ((mem_powersetCard.mp hu).1 hp)).1
    have h₂ : (modulus v).primeFactors = v :=
      Nat.primeFactors_prod fun p hp => (h p ((mem_powersetCard.mp hv).1 hp)).1
    exact hne (h₁.symm.trans ((congrArg Nat.primeFactors he).trans h₂))
  apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card hs))
  rw [card_biUnion hdisj,mul_sum,←card_powersetCard]
  simpa using sum_le_sum (s:=s.powersetCard r) (f:=fun _ => modulus s)
    (g:=fun u => 2*P^r * #(f u)) (fun u hu => subset_hit h hn hu)

/-- The estimate used below allows the prime range to lose a
logarithmic factor at its lower end. -/
theorem dense_residues (h : ∀ p ∈ s, p.Prime ∧ 2*#s ≤ p ∧ A ≤ p ∧ p ≤ P)
    (hn : 0 < #s) (hr : 2*r ≤ #s) (hm : P ≤ m*#s) (hd : 2*(2*m*r)^r ≤ D) :
    modulus s ≤ D * #(goodResidues (modulus s) (A^r)) := by
  have h₁ : 2*P^r ≤ D * (#s).choose r := by
    calc
      _ ≤ 2*(2*m*(#s+1-r))^r := by
        have hh : #s ≤ 2*(#s+1-r) := by omega
        have ha : P ≤ 2*m*(#s+1-r) := by linarith [Nat.mul_le_mul_left m hh]
        gcongr
      _ = 2*(2*m)^r*(#s+1-r)^r := by rw [mul_pow,mul_assoc]
      _ ≤ 2*(2*m)^r * (r.factorial * (#s).choose r) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)
      _ ≤ 2*(2*m)^r * (r^r * (#s).choose r) := by gcongr; exact Nat.factorial_le_pow _
      _ = 2*(2*m*r)^r * (#s).choose r := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ hd
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (by omega : r ≤ #s))
  exact ((good_card h hn r).trans (Nat.mul_le_mul_right _ h₁)).trans_eq (by ring)

end ShortGCD.Packed
