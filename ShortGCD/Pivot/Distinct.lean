module

public import ShortGCD.Pivot.Mass

@[expose] public section

/-! # Counting products of distinct prime factors
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

variable {P S T : Finset ℕ} {p a : ℕ} {γ : ℝ}

lemma down_prod (P : Finset ℕ) (s : ℝ) :
    (∏ p ∈ P, down s p) = down s (Packed.modulus P) := by
  induction P using Finset.induction_on with
  | empty => simp [Packed.modulus,down]
  | @insert p P hp ih =>
    rw [prod_insert hp,ih,show Packed.modulus (insert p P) = p*Packed.modulus P from
      prod_insert hp,down_mul]

theorem finite_product (hp : ∀ p ∈ P, Nat.Prime p) (hg : 0 < γ) (hg' : γ ≤ 1) :
    ∏ p ∈ P, (1+down (1+γ) p) ≤ 4/γ := by
  let U := P.powerset.image Packed.modulus
  have hm (S : Finset ℕ) (hs : S ∈ P.powerset) : (Packed.modulus S).primeFactors = S :=
    Nat.primeFactors_prod fun p hx => hp p (mem_powerset.mp hs hx)
  have hi : Set.InjOn Packed.modulus P.powerset := fun S hs T ht he =>
    (hm S hs).symm.trans ((congrArg Nat.primeFactors he).trans (hm T ht))
  have h : ∀ i ∈ U, 0 < i := by
    intro i h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    exact Packed.modulus_pos fun p hx => hp p (mem_powerset.mp hs hx)
  have hb := weight_sum hg hg' U h
  unfold U at hb
  rw [sum_image hi] at hb
  simpa only [prod_one_add,down_prod] using hb

lemma log_lower {u : ℝ} (h : 0 ≤ u) (h' : u ≤ 1) : u ≤ 2 * log (1+u) := by
  have he := log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 1+u))
  rw [log_inv] at he
  have hl : u ≤ 2 * (1 - (1+u)⁻¹) := by
    rw [← one_div]
    field_simp
    nlinarith
  linarith

theorem prime_sum (hp : ∀ p ∈ P, Nat.Prime p) (hg : 0 < γ) (hg' : γ ≤ 1) :
    ∑ p ∈ P, down (1+γ) p ≤ 2 * log (4/γ) := by
  have ha (p) : 0 < 1+down (1+γ) p := by have := down_nn (1+γ) p; positivity
  have h := log_le_log (prod_pos fun p _ => ha p) (finite_product hp hg hg')
  rw [log_prod (fun p _ => (ha p).ne')] at h
  refine (le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)))
  rw [mul_sum]
  apply sum_le_sum
  intro p h₁
  apply log_lower (down_nn ..)
  simpa only [down,Nat.cast_one,one_rpow] using
    down_anti (by positivity : 0 ≤ 1+γ) (by decide : 0 < 1) (hp _ h₁).pos

theorem factors_card {J A : ℕ} (ha : 0 < A) (hA : A ≤ 2^J) : #A.primeFactors ≤ J := by
  have hl : 2^#A.primeFactors ≤ A := by
    apply le_trans _ (Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd A))
    simpa using prod_le_prod (s:=A.primeFactors) (f:=fun _ => 2) (g:=fun i => i)
      fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hl.trans hA)

end ShortGCD.Pivot
