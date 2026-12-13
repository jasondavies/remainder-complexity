module

public import ShortGCD.Search.Tape.Ranks

@[expose] public section

/-! # Cost per success before averaging over random tapes
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Tape

open Query

/-- Twice the expected-cost lower bound at probability one.
The last term charges an untested final guess only on a single input. -/
def price (w h : ℕ) : ℝ :=
  2*(↑(h-1:ℕ) - (w:ℝ)/(level h).card) + (w+1:ℝ)*((level h).card+1:ℝ)

lemma positive (h : ℕ) : 0 < (level h).card :=
  (Nat.factorial_pos _).trans_le (level_factorial _)

lemma offset (h : ℕ) (hh : 2 ≤ h) {w : ℕ} (hw : w ≤ 1) :
    (w:ℝ) / (level h).card ≤ ↑(h-1:ℕ) := by
  have hm : (0:ℝ) < (level h).card := by exact_mod_cast positive h
  rw [div_le_iff₀ hm]
  have hl : w ≤ (h-1)*(level h).card :=
    (show w ≤ h-1 by omega).trans (Nat.le_mul_of_pos_right _ (positive _))
  exact_mod_cast hl

lemma price_pos {w h : ℕ} (hh : 2 ≤ h) (hw : w ≤ 1) : 0 < price w h := by
  have := sub_nonneg.mpr (offset h hh hw)
  unfold price
  positivity

variable {w h n T g u : ℕ} {t a : ℕ → ℕ} {P : Policy w} {F : ∀ d, Chart T d g}

lemma success_sum (h g : ℕ) (a : ℕ → ℕ) :
    (∑ j ∈ level h, if a j = g then (1:ℝ) else 0) = (hits h g a).card := by
  rw [← sum_filter]
  simp [hits]

theorem Costs.expected (r : Costs P h F t a) (hh : 2 ≤ h) (hw : w ≤ 1)
    (ht : horizon w h ≤ T) :
    (hits h g a).card * price w h ≤ 2 * ∑ j ∈ level h, (t j:ℝ) := by
  rcases (hits h g a).eq_empty_or_nonempty with e|hn
  · rw [e,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have hx : 2*↑(h-1:ℕ)*(level h).card + (w+1:ℝ)*(hits h g a).card*((level h).card+1:ℝ) ≤
      2*(∑ j ∈ level h, (t j:ℝ)) + 2*w := by
    exact_mod_cast r.mass (by omega) hw ht hn
  have he : ((hits h g a).card:ℝ) ≤ (level h).card := by exact_mod_cast many h g a
  have hm : (0:ℝ) < (level h).card := by exact_mod_cast positive h
  have hl := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (offset h hh hw))
  have hh' := div_mul_cancel₀ (w:ℝ) hm.ne'
  unfold price
  nlinarith only [hx,hl,hh']

theorem Costs.limit (r : Costs P h F t a) (hh : 0 < h) (hw : w ≤ 1)
    (ht : horizon w h ≤ T) (hb : ∀ i ∈ level h, t i ≤ u) (hl : h-1 ≤ u+w) :
    ↑(h-1:ℕ) + (w+1:ℝ)*(hits h g a).card ≤ (u:ℝ) + w := by
  suffices h-1 + (w+1)*(hits h g a).card ≤ u+w by exact_mod_cast this
  rcases (hits h g a).eq_empty_or_nonempty with e|hn
  · rw [e,card_empty,mul_zero,add_zero]
    exact hl
  have := r.budget hh hw ht hn hb
  unfold gate at this
  omega

end Tape

end ShortGCD.Search
