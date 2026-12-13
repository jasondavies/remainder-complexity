module

public import ShortGCD.Pivot.Shears

@[expose] public section

/-! # A small change of denominator avoids the prime pool
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

open Packed

variable {P : Finset ℕ} {x y p i j : ℕ}

lemma avoids (hy : 1 < y) (hc : x.Coprime y)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ 2*#P ≤ p) (hl : 2 ≤ #P) :
    ∃ i ∈ Icc 1 (#P+1), (shear x y i).Coprime (modulus P) := by
  let U := Icc 1 (#P+1)
  have ht : ∃ i ∈ U, ∀ p ∈ P, ¬p ∣ shear x y i := by
    by_contra! hn
    choose! f hf hm using hn
    have hi : Set.InjOn f U := by
      intro i hi j hj he
      obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
      obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
      have hd : f i ∣ shear x y j := by rw [he]; exact hm j hj
      have hb := (hp _ (hf i hi)).2
      have ha := (shear_bounds hy hc hi₁).2.2.of_dvd_left (hm i hi)
      have hg : shear x y i ≡ shear x y j [MOD f i] :=
        (Nat.dvd_iff_mod_eq_zero.mp (hm i hi)).trans (Nat.dvd_iff_mod_eq_zero.mp hd).symm
      exact (Nat.ModEq.cancel_right_of_coprime ha (Nat.ModEq.add_left_cancel' (x%y) hg)).eq_of_lt_of_lt
        (by omega) (by omega)
    have := card_le_card_of_injOn f hf hi
    rw [show #U = #P+1 by simp [U]] at this
    omega
  obtain ⟨i,hi,h⟩ := ht
  refine ⟨i,hi,?_⟩
  have hpr : ∀ p ∈ P, Nat.Prime p := fun p h => (hp p h).1
  apply Nat.coprime_of_dvd'
  intro p h₀ h₁ h₂
  have hm := Nat.mem_primeFactors.mpr ⟨h₀,h₂,(Packed.modulus_pos hpr).ne'⟩
  rw [show (modulus P).primeFactors = P from Nat.primeFactors_prod hpr] at hm
  exact False.elim (h p hm h₁)

end ShortGCD.Pivot
