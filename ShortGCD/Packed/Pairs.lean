module

public import Mathlib

@[expose] public section

/-! # A positive density of ordered coprime pairs with two exact bit lengths -/

noncomputable section

namespace ShortGCD.Packed

open Finset

namespace Graph

variable {X d n : ℕ} {p : ℕ × ℕ}

private lemma telescope (X d : ℕ) (hd : 0 < d) :
    (X/(d+1))^2 + X^2/(d+1) ≤ X^2/d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d+1 by omega)
  have h₁ : (X/(d+1))^2*(d+1)^2 ≤ X^2 := by
    rw [←mul_pow]; exact Nat.pow_le_pow_left (Nat.div_mul_le_self ..) _
  have h₂ := Nat.div_mul_le_self (X^2) (d+1)
  have h₃ := Nat.mul_le_mul_right d h₂
  nlinarith [show 0 ≤ (X/(d+1))^2*(d+1) by positivity]

private lemma tail_bound (X n : ℕ) :
    ∑ i ∈ range n, (X/(i+3))^2 + X^2/(n+2) ≤ X^2/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc]
    exact (Nat.add_le_add_left (telescope X (n+2) (by omega)) _).trans ih

private def square (X : ℕ) := Icc 1 X ×ˢ Icc 1 X

private lemma square_card (X : ℕ) : #(square X) = X^2 := by
  simp [square,Nat.card_Icc,sq]

private def multiples (X d : ℕ) :=
  (square (X/d)).image fun p => (d*p.1,d*p.2)

private def bad (X : ℕ) :=
  multiples X 2 ∪ (range X).biUnion fun i => multiples X (i+3)

private lemma bad_card (X : ℕ) : 4 * #(bad X) ≤ 3*X^2 := by
  have h (d : ℕ) : #(multiples X d) ≤ (X/d)^2 :=
    card_image_le.trans_eq (square_card _)
  have hu : #(bad X) ≤ (X/2)^2 + ∑ i ∈ range X, (X/(i+3))^2 :=
    (card_union_le ..).trans (Nat.add_le_add (h 2) (card_biUnion_le.trans
      (sum_le_sum fun i _ => h (i+3))))
  have h₂ : 4*(X/2)^2 ≤ X^2 := by
    rw [mul_comm,show 4 = 2^2 by rfl,←mul_pow]
    exact Nat.pow_le_pow_left (Nat.div_mul_le_self ..) _
  have ht := tail_bound X X
  have := Nat.zero_le (X^2/(X+2))
  omega

private lemma good (hp : p ∈ square X) (hb : p ∉ bad X) : p.1.Coprime p.2 := by
  by_contra hc
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  rw [mem_Icc] at hx hy
  let d := p.1.gcd p.2
  have h : 2 ≤ d := by
    have hh : 0 < d := Nat.gcd_pos_of_pos_left p.2 hx.1
    change d ≠ 1 at hc
    omega
  have hl : d ≤ X := (Nat.gcd_le_left _ hx.1).trans hx.2
  have hm : p ∈ multiples X d := by
    have hx' : 1 ≤ p.1/d := Nat.div_pos (Nat.gcd_le_left _ hx.1) (by omega)
    have hy' : 1 ≤ p.2/d := Nat.div_pos (Nat.gcd_le_right _ hy.1) (by omega)
    exact mem_image.mpr ⟨(p.1/d,p.2/d),mem_product.mpr
      ⟨mem_Icc.mpr ⟨hx',Nat.div_le_div_right hx.2⟩,mem_Icc.mpr ⟨hy',Nat.div_le_div_right hy.2⟩⟩,
      Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..))
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..))⟩
  apply hb
  rcases h.eq_or_lt with he|he
  · exact mem_union_left _ (he.symm ▸ hm)
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨d-3,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel (by omega)]; exact hm⟩)

/-- Shift by a multiple of the sum, then keep the sum as a difference. -/
private def promote (M : ℕ) (p : ℕ × ℕ) :=
  let d := p.1+p.2
  let b := p.2 + d*(M/d+1)
  (d+b,b)

private lemma promote_inj (M : ℕ) : Function.Injective (promote M) := by
  rintro ⟨x,y⟩ ⟨s,t⟩ h
  simp only [promote,Prod.mk.injEq] at h
  have hd : x+y = s+t := by omega
  rw [hd] at h
  congr 1 <;> omega

def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (2^n)) ×ˢ range (2^n)).filter fun p =>
    2^(n-1) ≤ p.2 ∧ p.2 < p.1 ∧ p.1.Coprime p.2

lemma mem_pairs : p ∈ pairs n ↔
    2^(n-1) ≤ p.2 ∧ p.2 < p.1 ∧ p.1 < 2^n ∧ p.1.Coprime p.2 := by
  simp only [pairs,mem_filter,mem_product,mem_range]
  constructor
  · rintro ⟨⟨h,_⟩,h',h'',hc⟩; exact ⟨h',h'',h,hc⟩
  rintro ⟨h',h'',h,hc⟩; exact ⟨⟨h,h''.trans h⟩,h',h'',hc⟩

private lemma promote_ok (h₁ : 2^(n-1) = 8*X) (h₂ : 2^n = 16*X)
    (hp : p ∈ square X \ bad X) : promote (8*X) p ∈ pairs n := by
  obtain ⟨hs,hb⟩ := mem_sdiff.mp hp
  have hc := good hs hb
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  rw [mem_Icc] at hx hy
  let d := p.1+p.2
  have hd : 0 < d := by unfold d; omega
  have hu := Nat.lt_mul_div_succ (8*X) hd
  have hl : d*(8*X/d+1) ≤ 8*X+d := by
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  rw [mem_pairs,h₁,h₂]
  dsimp only [promote]
  refine ⟨?_,?_,?_,?_⟩
  · exact hu.le.trans (Nat.le_add_left ..)
  · exact Nat.lt_add_of_pos_left hd
  · unfold d at hl; omega
  · rw [Nat.coprime_add_self_left,Nat.coprime_add_mul_left_right,Nat.coprime_add_self_left]
    exact hc

theorem pairs_many (hn : 4 ≤ n) : 2^(2*n) ≤ 1024 * #(pairs n) := by
  let X := 2^(n-4)
  have h₁ : 2^(n-1) = 8*X := by
    change _ = 2^3*2^(n-4)
    rw [←pow_add,show 3+(n-4) = n-1 by omega]
  have h₂ : 2^n = 16*X := by
    change _ = 2^4*2^(n-4)
    rw [←pow_add,show 4+(n-4) = n by omega]
  have hsub : (square X \ bad X).image (promote (8*X)) ⊆ pairs n := by
    exact image_subset_iff.mpr fun p hp => promote_ok h₁ h₂ hp
  have hp := card_le_card hsub
  rw [card_image_of_injective _ (promote_inj _)] at hp
  have hl := (le_card_sdiff (bad X) (square X)).trans hp
  rw [square_card] at hl
  have := bad_card X
  rw [mul_comm 2 n,pow_mul,h₂,mul_pow]
  omega

end Graph

end ShortGCD.Packed
