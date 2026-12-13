module

public import ShortGCD.Packed.Trim
public import ShortGCD.FiniteBound

@[expose] public section

/-! # Recovering a natural-number derivation from a real path -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {S T : Finset ℝ} {U : Finset ℕ} {n a b z : ℕ}

def up (U : Finset ℕ) := U.image (Nat.cast : ℕ → ℝ)

theorem up_mem (h : a ∈ U) : (a:ℝ) ∈ up U := mem_image_of_mem _ h

theorem Route.transfer (h : Route S n T) (hu : S ⊆ up U) :
    ∃ k V, k ≤ n ∧ Derives U k V ∧ T ⊆ up V := by
  obtain ⟨w,h⟩ := h
  induction h generalizing U with
  | drop hs => exact ⟨0,U,le_rfl,.refl _,hs.trans hu⟩
  | @rem S x y r _ hx hy q he hn hl =>
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (hu hx)
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (hu hy)
    have hz := casts_rem he hn hl
    have hp : 0 < b := by exact_mod_cast (hn.trans_lt hl)
    refine ⟨1,_,le_rfl,.step (.refl _) ha hb hp,?_⟩
    rw [up,image_insert,hz]
    exact insert_subset (mem_insert_self ..) (hu.trans (subset_insert ..))
  | trans _ _ ih ik =>
    obtain ⟨j,V,hj,hd,hv⟩ := ih hu
    obtain ⟨k,W,hk,he,hw⟩ := ik hv
    exact ⟨j+k,_,Nat.add_le_add hj hk,hd.trans he,hw⟩
  | cost _ hl ih =>
    obtain ⟨j,V,hj,hd,hv⟩ := ih hu
    exact ⟨j,_,hj.trans hl,hd,hv⟩

theorem Route.generate (h : Route (up U) n {(z:ℝ)}) : Generates U n z := by
  obtain ⟨k,V,hk,hd,hs⟩ := h.transfer (Subset.refl _)
  obtain ⟨v,hv,he⟩ := mem_image.mp (hs (mem_singleton_self _))
  have h₁ : v = z := by exact_mod_cast he
  exact ⟨_,_,hk,hd,h₁ ▸ hv⟩

theorem elementary (n : ℕ) : sizeCost (2^n) ≤ 2*n := by
  refine sizeCost_le fun a b _ hb => Route.generate ?_
  exact binary_gcd (up_mem (by simp)) (up_mem (by simp)) (one_dvd _) (one_dvd _)
    (by rwa [mul_one])

theorem cost_of_coprime {A K : ℕ}
    (h : ∀ a b : ℕ, b < a → 0 < b → a ≤ A → a.Coprime b → G a b ≤ K) :
    sizeCost A ≤ K := by
  have h₁ (a b : ℕ) (hab : b < a) (ha : a ≤ A) : G a b ≤ K := by
    rcases Nat.eq_zero_or_pos b with rfl|hb
    · simp
    let g := a.gcd b
    have hg := Nat.gcd_pos_of_pos_right a hb
    have h₂ : b/g < a/g := by
      suffices g*(b/g) < g*(a/g) from Nat.lt_of_mul_lt_mul_left this
      rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
    rw [G_normalize hg]
    exact h _ _ h₂ (Nat.div_pos (Nat.gcd_le_right a hb) hg)
      ((Nat.div_le_self ..).trans ha) (Nat.coprime_div_gcd_div_gcd hg)
  refine sizeCost_le fun a b ha hb => (generates_G a b).mono_cost ?_
  rcases lt_trichotomy b a with hlt|rfl|hlt
  · exact h₁ _ _ hlt ha
  · simp
  · rw [G_symm]; exact h₁ _ _ hlt hb

end ShortGCD.Packed
