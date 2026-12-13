module

public import ShortGCD.Recent.Triple

@[expose] public section

/-! # Logarithmic cost for reaching the gcd by recent descent
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical

open Filter

variable {a b : ℕ} {T : ℝ}

def small (a : ℕ) (T : ℝ) :=
  (grid a).filter fun b => (a:ℝ)/Nat.gcd a b ≤ T

lemma card_small (ha : 0 < a) (ht : 0 ≤ T) : (#(small a T):ℝ) ≤ T^2 := by
  have sizes (b : ℕ) (hb : b ∈ small a T) :
      a / Nat.gcd a b ∈ Icc 1 ⌊T⌋₊ ∧ b / Nat.gcd a b ∈ Icc 1 ⌊T⌋₊ := by
    obtain ⟨hg,h⟩ := mem_filter.mp hb
    obtain ⟨hb₁,hb₂⟩ := mem_Ico.mp hg
    have hd := Nat.gcd_pos_of_pos_left b ha
    have hu : a/Nat.gcd a b ≤ ⌊T⌋₊ := by
      apply Nat.le_floor
      rwa [Nat.cast_div (Nat.gcd_dvd_left a b) (by positivity : (Nat.gcd a b:ℝ) ≠ 0)]
    have hl := Nat.div_pos (Nat.le_of_dvd hb₁ (Nat.gcd_dvd_right a b)) hd
    have he := Nat.div_le_div_right (c:=a.gcd b) hb₂.le
    exact ⟨mem_Icc.mpr ⟨hl.trans_le he,hu⟩, mem_Icc.mpr ⟨hl,he.trans hu⟩⟩
  let X := Icc 1 ⌊T⌋₊
  have hh : #(small a T) ≤ #(X ×ˢ X) := by
    apply card_le_card_of_injOn (fun b => (a/Nat.gcd a b,b/Nat.gcd a b))
    · exact fun b hb => mem_product.mpr (sizes b hb)
    intro i hi j _ he
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    have hq := (mem_Icc.mp (sizes i hi).1).1
    have hd : a.gcd i = a.gcd j := by
      apply Nat.eq_of_mul_eq_mul_right hq
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),he₁,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
    calc
      i = a.gcd i * (i/a.gcd i) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
      _ = a.gcd j * (j/a.gcd j) := by rw [he₂,hd]
      _ = j := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  unfold X at hh
  rw [card_product, Nat.card_Icc,Nat.add_sub_cancel] at hh
  apply (Nat.cast_le.mpr hh : (#(small a T):ℝ) ≤ _).trans
  rw [Nat.cast_mul,pow_two]
  exact mul_self_le_mul_self (by positivity) (Nat.floor_le ht)

/-- With a power saving in the exceptional count, every descent to
the gcd takes at least a positive constant times the logarithm of a. -/
theorem recent_gcd :
    ∃ δ F : ℝ, 0 < δ ∧ 0 < F ∧
      ∀ᶠ a : ℕ in atTop, ∃ S : Finset ℕ, (#S:ℝ) ≤ F*(a:ℝ)^(1-δ) ∧
        ∀ b ∈ grid a, b ∉ S →
          ∀ {n h i}, Triple a b n h i (Nat.gcd a b) → δ * log a ≤ n := by
  obtain ⟨C,F,hc,hf,hh⟩ := recent
  let δ : ℝ := min (1/3) (1/(12*C))
  have hd : 0 < δ := by unfold δ; positivity
  have hd₁ : δ ≤ 1/3 := min_le_left ..
  have hd₂ : δ*(12*C) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨δ,F+1,hd,by positivity,?_⟩
  have hl : Tendsto (fun a : ℕ => log a) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop (12*C)),eventually_gt_atTop 0]
    with a ha ha'
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha'
  have hu : 0 ≤ log a := (by positivity : 0 ≤ 12*C).trans ha
  let B := δ * log a
  have hb := mul_nonneg hd.le hu
  obtain ⟨S,hs,hg⟩ := hh a ha' B hb
  let T := exp (log a / 3)
  refine ⟨S ∪ small a T,?_,?_⟩
  · have hm : T^2 * exp B ≤ a := by
      rw [pow_two]
      unfold T B
      rw [←exp_add,←exp_add,←log_le_log_iff (exp_pos _) hp,log_exp]
      linarith [mul_le_mul_of_nonneg_right hd₁ hu]
    have hv : (a:ℝ)^(1-δ) * exp B = a := by
      rw [rpow_def_of_pos hp,←exp_add]
      unfold B
      rw [show log (a:ℝ)*(1-δ) + δ*log a = log a by ring, exp_log hp]
    apply le_of_mul_le_mul_right _ (exp_pos B)
    rw [mul_assoc (F+1),hv]
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_union_le ..)) (exp_pos B).le)
    rw [Nat.cast_add]
    have ht := card_small ha' (by unfold T; positivity : 0 ≤ T)
    linarith [mul_le_mul_of_nonneg_right ht (exp_pos B).le]
  intro b hba hok n h i hr
  have hs' : b ∉ S := fun h => hok (mem_union_left _ h)
  have hl' : T < (a:ℝ)/Nat.gcd a b := lt_of_not_ge (fun h =>
    hok (mem_union_right _ (mem_filter.mpr ⟨hba,h⟩)))
  have ht := log_lt_log (exp_pos _) hl'
  rw [log_exp] at ht
  have he := hg b hba hs' hr
  unfold B at he
  change 12*C ≤ log a at ha
  apply le_of_mul_le_mul_left _ hc
  linarith [mul_le_mul_of_nonneg_right hd₂ hu]

end ShortGCD.Recent
