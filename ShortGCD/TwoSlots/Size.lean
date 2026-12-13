module

public import ShortGCD.TwoSlots.Affine

@[expose] public section

/-! # Size bounds inside one quotient history

The diameter of a set of second inputs controls how many such integers can
have a small positive output. For a continuing history the least quotient
gives a common bound on all dividends and hence all new output scales.
-/

namespace ShortGCD.TwoSlots

open Finset

noncomputable section

variable {a b x y q m : ℕ} {X Y : Form} {R H B : ℝ}

/-- Absolute slope of a form as a function of the second input. -/
def weight (X : Form) : ℝ := |(X.d:ℝ)|

lemma weight_nonneg (X : Form) : 0 ≤ weight X := abs_nonneg _

lemma Fits.growth (h : Fits a b x y X Y) (hq : x/y = q) :
    (q:ℝ)*weight Y ≤ 2*weight (next X Y q) := by
  unfold weight
  exact_mod_cast (h.control hq).1

lemma Fits.budget (h : Fits a b x y X Y) (hq : x/y = q) (hr : R < y)
    (hB : (a:ℝ) ≤ B*R) (hB' : 1 ≤ B) :
    weight (next X Y q) ≤ (3*B)*weight Y := by
  have hy : 0 < (y:ℝ) := by exact_mod_cast h.pos
  have hle : (q:ℝ) ≤ B := by
    rw [← mul_le_mul_iff_left₀ hy]
    have hm : q*y ≤ a := by rw [← hq]; exact (Nat.div_mul_le_self x y).trans h.top
    exact (show (q:ℝ)*y ≤ a by exact_mod_cast hm).trans
      (hB.trans (mul_le_mul_of_nonneg_left hr.le (by linarith)))
  apply le_trans (b:=3*(q:ℝ)*weight Y)
  · unfold weight
    exact_mod_cast h.upper hq
  · have := weight_nonneg Y
    gcongr

lemma Fits.variation {b' x' y' : ℕ} (h : Fits a b x y X Y) (h' : Fits a b' x' y' X Y) :
    |(x:ℤ)-x'| ≤ 2*|(y:ℤ)-y'| := by
  have diff (Z : Form) : Z.val a b - Z.val a b' = Z.d * (b - (b':ℤ)) := by
    unfold Form.val
    ring
  rw [← h.first,← h'.first,← h.second,← h'.second,diff,diff,abs_mul,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.ratio (abs_nonneg _)

lemma Fits.envelope {b' x' y' : ℕ} (h : Fits a b x y X Y) (h' : Fits a b' x' y' X Y)
    (hq : x/y = q) (hm : x'/y' = m) (hy : (y:ℝ) ≤ H) (hy' : (y':ℝ) ≤ H) :
    (y:ℝ) ≤ 4*m*H/q := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (h.quot hq : 0 < q)
  have hvar : |(x:ℝ)-x'| ≤ 2*|(y:ℝ)-y'| := by exact_mod_cast h.variation h'
  have hl : (x':ℝ) ≤ (m+1:ℝ)*y' := by
    have h1 := Nat.mod_lt x' h'.pos
    have h2 := Nat.mod_add_div x' y'
    rw [hm,mul_comm y'] at h2
    exact_mod_cast (show x' ≤ (m+1)*y' by rw [add_mul]; omega)
  have hh : (y:ℝ)*q ≤ x := by
    exact_mod_cast (by rw [← hq]; exact Nat.mul_div_le x y : y*q ≤ x)
  have hd : |(y:ℝ)-y'| ≤ H := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) y],
    by linarith [Nat.cast_nonneg (α:=ℝ) y']⟩
  rw [le_div_iff₀ hq']
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast h'.quot hm
  have hH : 0 ≤ H := (Nat.cast_nonneg _).trans hy
  have hb : (x:ℝ)-x' ≤ 2*H :=
    (le_abs_self _).trans (hvar.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
  nlinarith only [hh,hb,hl,mul_le_mul_of_nonneg_left hy' (by linarith : 0 ≤ (m:ℝ)+1),
      mul_le_mul_of_nonneg_right hm1 hH]

lemma spacing {S : Finset ℕ} {f g : ℕ → ℕ}
    (h : ∀ b ∈ S, Fits a b (f b) (g b) X Y)
    (hl : ∀ b ∈ S, (g b:ℝ) ≤ R) (hpay : weight Y ≤ R) :
    (#S:ℝ)*weight Y ≤ 2*R := by
  have hn := weight_nonneg Y
  by_cases he : S.Nonempty
  · let l := S.min' he
    let r := S.max' he
    have hl' : l ∈ S := min'_mem _ _
    have hr' : r ∈ S := max'_mem _ _
    have hlo : l ≤ r := min'_le _ _ hr'
    have hsub : S ⊆ Icc l r :=
      fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
    have hc : #S ≤ r+1-l := (card_le_card hsub).trans_eq (Nat.card_Icc _ _)
    have hc' : (#S:ℝ) ≤ r-l+1 := by
      have le : (#S:ℝ) + l ≤ r+1 := by exact_mod_cast (show #S+l ≤ r+1 by omega)
      linarith
    have heq : (g r:ℝ)-g l = (Y.d:ℝ)*(r-l:ℝ) := by
      have hi : (g r:ℤ)-g l = Y.d*(r-l:ℤ) := by
        rw [← (h r hr').second,← (h l hl').second]
        unfold Form.val
        ring
      exact_mod_cast hi
    have hdiam : weight Y * (r-l:ℝ) ≤ R := by
      have hx : (l:ℝ) ≤ r := by exact_mod_cast hlo
      unfold weight
      rw [← abs_of_nonneg (by linarith : 0 ≤ (r-l:ℝ)),←abs_mul,←heq]
      exact abs_le.mpr ⟨by linarith [hl l hl',Nat.cast_nonneg (α:=ℝ) (g r)],
        by linarith [hl r hr',Nat.cast_nonneg (α:=ℝ) (g l)]⟩
    nlinarith only [mul_le_mul_of_nonneg_right hc' hn,hdiam,hpay]
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_mul]
    linarith

end
end ShortGCD.TwoSlots
