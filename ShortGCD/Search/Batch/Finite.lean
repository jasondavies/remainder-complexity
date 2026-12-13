module

public import ShortGCD.Search.Batch.Strict
public import ShortGCD.Search.Ratio

@[expose] public section

/-! # Finite windows for the two randomized minimax costs
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Batch

open Query Function

open MeasureTheory Tape

variable {w h k m b : ℕ} {p : ℝ}

def picked (h : ℕ) (p : ℝ) := ⌈p*(level h).card⌉₊

lemma picked_le (h : ℕ) (hp : p ≤ 1) : picked h p ≤ (level h).card :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hp)

lemma average_bounds (hw : w ≤ 1) (hk : (terms h).card ≤ 2^k) (hb : 0 < b)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    p * price w (h+2) ≤ 2*average w (h+2) p ∧
    2*average w (h+2) p ≤ p*pairCost w h k b := by
  have ha := average_upper hw hk hb hp hp'
  have hv : {x | Average w (h+2) p x}.Nonempty := ⟨_,ha⟩
  constructor
  · rw [mul_comm (2:ℝ),← div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply le_csInf hv
    intro x hx
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm x]
    exact Average.lower hx hw (by omega)
  have he : BddBelow {x | Average w (h+2) p x} := ⟨0,fun _ h => h.1⟩
  have hn : average w (h+2) p ≤ _ := csInf_le he ha
  linarith

lemma strict_bounds (hw : w ≤ 1) (hk : (terms h).card ≤ 2^k) (hp : 0 < p) (hp' : p ≤ 1) :
    (↑(h+1:ℕ) + (w+1:ℝ)*(level (h+2)).card*p ≤ (strict w (h+2) p:ℝ)+w) ∧
    strict w (h+2) p ≤ capCost w h k (picked (h+2) p) := by
  have ha := strict_upper hw hk (picked_le _ hp') (Nat.le_ceil _)
  have hv : {n | Strict w (h+2) p n}.Nonempty := ⟨_,ha⟩
  exact ⟨Strict.lower (Nat.sInf_mem hv) hw (by omega) hp,Nat.sInf_le ha⟩

def finiteError (h : ℕ) := 100*(7+Nat.log 2 (h+2))*W (h+1) + 2*((level (h+2)).card/(h+2))

/-- Charge the entire preparation to the smaller levels. -/
lemma overhead_le (hw : w ≤ 1) (hh : 0 < h) :
    overhead w h (rounds h) ≤ 36*(7+Nat.log 2 (h+2))*W (h+1) := by
  have hd := Search.overhead hh
  have hv := h_le_W (h+1)
  have hb := Nat.mul_le_mul_right (W (h+1)+2) (Nat.add_le_add_right hw 1)
  unfold budget at hd
  unfold overhead fee
  rw [terms_card (h+1)]
  nlinarith [Nat.zero_le (Nat.log 2 (h+2)*W (h+1))]

lemma pair_cost_le (hw : w ≤ 1) (hh : 0 < h) :
    pairCost w h (rounds h) (h+2) ≤ (w+1)*(level (h+2)).card + finiteError h := by
  have hv := h_le_W (h+1)
  have ha := overhead_le hw hh
  have hb := Nat.mul_le_mul_right (h+2) (Nat.add_le_add_right hw 1)
  unfold pairCost finiteError
  nlinarith [Nat.zero_le (Nat.log 2 (h+2)*W (h+1))]

lemma strict_cost_le (hw : w ≤ 1) (hh : 0 < h) (hp : 0 ≤ p) :
    (capCost w h (rounds h) (picked (h+2) p) : ℝ) ≤
      p*(w+1:ℝ)*(level (h+2)).card + finiteError h := by
  have hv := h_le_W (h+1)
  have ha := overhead_le hw hh
  have hc : overhead w h (rounds h) + (w+1)+2 ≤ finiteError h := by
    unfold finiteError
    nlinarith [Nat.zero_le (Nat.log 2 (h+2)*W (h+1)),Nat.zero_le ((level (h+2)).card/(h+2))]
  have he : (overhead w h (rounds h):ℝ) + (w+1:ℝ)+2 ≤ finiteError h := by
    exact_mod_cast hc
  have hl : (picked (h+2) p:ℝ) < p*(level (h+2)).card+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hm := mul_le_mul_of_nonneg_left hl.le (show (0:ℝ) ≤ w+1 by positivity)
  unfold capCost
  push_cast
  nlinarith only [he,hm]

/-- A single interval contains both twice the optimal expected cost
and the least hard budget. -/
def Window (h : ℕ) (a y : ℝ) :=
  a*(level (h+2)).card ≤ y ∧ y ≤ a*(level (h+2)).card + finiteError h

theorem finite_bounds (hw : w ≤ 1) (hh : 0 < h) (hp : 0 < p) (hp' : p ≤ 1) :
    Window h (p*(w+1)) (2*average w (h+2) p) ∧
    Window h (p*(w+1)) (strict w (h+2) p) := by
  obtain ⟨hl,hr⟩ := average_bounds hw (enough h) (Nat.succ_pos (h+1)) hp.le hp'
  obtain ⟨ha,hb⟩ := strict_bounds hw (enough h) hp hp'
  refine ⟨⟨?_,hr.trans ?_⟩,⟨?_,le_trans (Nat.cast_le.mpr hb) (strict_cost_le hw hh hp.le)⟩⟩
  · apply le_trans _ hl
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    unfold price
    have he := offset (h+2) (by omega) hw
    linarith [(Nat.cast_nonneg (α:=ℝ) w)]
  · have he : (pairCost w h (rounds h) (h+2):ℝ) ≤
        (w+1:ℝ)*(level (h+2)).card + finiteError h := by exact_mod_cast pair_cost_le hw hh
    have ht := mul_le_mul_of_nonneg_left he hp.le
    linarith only [ht,mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) (finiteError h)) hp']
  have : (w:ℝ) ≤ ↑(h+1:ℕ) := by exact_mod_cast (show w ≤ h+1 by omega)
  linarith only [ha,this]

end Batch

end ShortGCD.Search
