module

public import ShortGCD.TwoSlots.Count

@[expose] public section

/-! # An integer-grid bound with no primality assumption

The result counts successful schedules with two slots, even when either
input may be reloaded for free. The cost measures all remainder calls.
-/

namespace ShortGCD.TwoSlots

open Finset

open Real Hierarchy
open scoped Classical

variable {a k : ℕ} {B R : ℝ}

/-- Any small positive value will do. Both inputs may be reloaded. -/
noncomputable def hits (a k : ℕ) (R : ℝ) :=
  (Ico 1 a).filter fun b =>
    ∃ z : ℕ, 0 < z ∧ (z:ℝ) ≤ R ∧ Hierarchy.Reach remGate {a,b} {a,b} 2 k z

/-- Success in producing the gcd. -/
noncomputable def solves (a k : ℕ) :=
  (Ico 1 a).filter fun b => Can a b 2 k true

theorem small_bound (hr : 0 < R) (ha : (a:ℝ) ≤ B*R) (hB : 1 ≤ B)
    (hR : R ≤ a) (hp : (3*B)^k ≤ R) :
    (#(hits a k R):ℝ) ≤ 2*49^k*√R*√a := by
  have ord (b) (hb : b ∈ hits a k R) : 0 < b ∧ b < a :=
    mem_Ico.mp (mem_filter.mp hb).1
  have fit (b) (hb : b ∈ hits a k R) : Fits a b a b left right :=
    start (ord b hb).2 (ord b hb).1
  have act (b) (hb : b ∈ hits a k R) : Small a b R k a b := by
    obtain ⟨z,hz,hsmall,hg⟩ := (mem_filter.mp hb).2
    exact of_reach (allow:=true) (ord b hb).2 (ord b hb).1 hg hz hsmall
  have w : weight right = 1 := by simp [weight,right]
  have hm : (3*B)^k * weight right ≤ R := by rwa [w,mul_one]
  simpa only [w,mul_one] using
    (estimate hr ha hB k (f:=fun _ => a) (g:=id) (S:=hits a k R) fit
      (fun b hb => Nat.cast_le.2 (ord b hb).2.le) hR hm act)

/-- If the gcd itself exceeds the cutoff, the two reduced integers
determine the second input and both are bounded by `B`. -/
theorem large_gcd (hr : 0 < R) (ha : (a:ℝ) ≤ B*R) (hB : 1 ≤ B) :
    (#((Ico 1 a).filter fun b => R < (a.gcd b:ℝ)):ℝ) ≤ B^2 := by
  let S := (Ico 1 a).filter fun b => R < (a.gcd b:ℝ)
  let form := fun b : ℕ => (a/a.gcd b,b/a.gcd b)
  have div (b) (hb : b ∈ S) :
      0 < b ∧ b < a ∧ 0 < a.gcd b ∧ a/a.gcd b ≤ ⌊B⌋₊ := by
    obtain ⟨hb',hg⟩ := mem_filter.mp hb
    have h := hr.trans hg
    have h' : ((a/a.gcd b : ℕ):ℝ) ≤ B := by
      apply le_of_mul_le_mul_right _ h
      exact (show ((a/a.gcd b:ℕ):ℝ) * (a.gcd b:ℝ) = a by
        exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left a b))).le.trans
        (ha.trans (mul_le_mul_of_nonneg_left hg.le (by linarith)))
    have ho := mem_Ico.mp hb'
    exact ⟨ho.1,ho.2,by exact_mod_cast h,Nat.le_floor h'⟩
  have bound (b) (hb : b ∈ S) : form b ∈ Icc 1 ⌊B⌋₊ ×ˢ Icc 1 ⌊B⌋₊ := by
    obtain ⟨hb',hba,hg,he⟩ := div b hb
    have hp := Nat.gcd_le_right a hb'
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (hp.trans hba.le) hg,he⟩,
      mem_Icc.mpr ⟨Nat.div_pos hp hg,(Nat.div_le_div_right hba.le).trans he⟩⟩
  have inj : Set.InjOn form S := by
    intro b hb c hc e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    have hp : 0 < a/a.gcd b := (mem_Icc.mp (mem_product.mp (bound b hb)).1).1
    have he : a.gcd b = a.gcd c := by
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..),e₁,Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
    calc
      b = b/a.gcd b*a.gcd b := (Nat.div_mul_cancel (Nat.gcd_dvd_right ..)).symm
      _ = c := by rw [e₂,he,Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
  have hc : #S ≤ ⌊B⌋₊^2 := by
    apply (card_le_card_of_injOn form bound inj).trans
    simp [card_product,Nat.card_Icc,sq]
  exact (show (#S:ℝ) ≤ (⌊B⌋₊:ℝ)^2 by exact_mod_cast hc).trans
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by linarith)) _)

theorem grid_bound (hr : 0 < R) (ha : (a:ℝ) ≤ B*R) (hB : 1 ≤ B)
    (hR : R ≤ a) (hp : (3*B)^k ≤ R) :
    (#(solves a k):ℝ) ≤ 2*49^k*√R*√a + B^2 := by
  have hsub : solves a k ⊆ hits a k R ∪
      ((Ico 1 a).filter fun b => R < (a.gcd b:ℝ)) := by
    intro b hb
    obtain ⟨hb',h⟩ := mem_filter.mp hb
    by_cases hg : (a.gcd b:ℝ) ≤ R
    · exact mem_union.mpr (.inl (mem_filter.mpr
        ⟨hb',a.gcd b,Nat.gcd_pos_of_pos_right _ (mem_Ico.mp hb').1,hg,h⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hb',lt_of_not_ge hg⟩))
  have hl := (card_le_card hsub).trans (card_union_le ..)
  exact le_trans (by exact_mod_cast hl) (add_le_add (small_bound hr ha hB hR hp)
    (large_gcd hr ha hB))

end ShortGCD.TwoSlots
