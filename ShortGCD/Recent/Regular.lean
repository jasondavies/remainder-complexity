module

public import ShortGCD.Recent.Residues

@[expose] public section

/-! # Simultaneous Diophantine estimate for the grid
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical

variable {a b : ℕ} {ρ B t : ℝ}

def Regular (ρ B t : ℝ) := ∀ v : Row, 0 < val t v → val t v < 1 →
  ρ * (-log (val t v)) ≤ log (D v) + B

def sparse (a : ℕ) (ρ B : ℝ) := (grid a).filter fun b => ¬ Regular ρ B (atGrid a b)
def shrink (ρ : ℝ) := (2:ℝ)^((1:ℝ) - 1/ρ)

lemma shrink_lt (hp : 0 < ρ) (hu : ρ < 1) : shrink ρ < 1 :=
  rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr ((one_lt_div hp).mpr hu))

lemma slope_count (T : Finset ℤ) (n : ℕ) (h : ∀ p ∈ T, |(p:ℝ)| < 2*2^n) :
    (#T:ℝ) ≤ 5*2^n := by
  let J : ℤ := 2*2^n
  have ht : T ⊆ Icc (-J) J := by
    intro p hp
    have he : |(p:ℝ)| ≤ (J:ℝ) := by simpa [J] using (h p hp).le
    exact mem_Icc.mpr (abs_le.mp (by exact_mod_cast he))
  apply (Nat.cast_le.mpr (card_le_card ht) : (#T:ℝ) ≤ _).trans
  have hj : 0 ≤ J+1- -J := by unfold J; linarith [show (0:ℤ) ≤ 2^n by positivity]
  rw [Int.card_Icc,←Int.cast_natCast,Int.toNat_of_nonneg hj]
  unfold J
  push_cast
  linarith [one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 2)]

def scaleDown (B ρ : ℝ) (n : ℕ) := exp (-B - log ((2:ℝ)^n)/ρ)

lemma scaleDown_pow (B ρ : ℝ) (n : ℕ) :
    2^n * (scaleDown B ρ n * exp B) = shrink ρ ^ n := by
  rw [scaleDown,←exp_add,shrink,←rpow_mul_natCast (by norm_num),mul_comm ((1:ℝ) - 1/ρ),
    rpow_natCast_mul (by norm_num),rpow_sub (by positivity),rpow_one,
    rpow_def_of_pos (by positivity),div_eq_mul_inv (_ ^ n : ℝ) (exp _),←exp_neg]
  congr 2
  ring

lemma tiny {v : Row} (hp : 0 < ρ) (hu : ρ < 1) (hb : 0 ≤ B)
    (h : 0 < val t v) (hf : log (D v) + B < ρ * (-log (val t v)))
    {n : ℕ} (hd : (2:ℝ)^n ≤ D v) : val t v ≤ scaleDown B ρ n := by
  rw [scaleDown,←log_le_log_iff h (exp_pos _),log_exp]
  have he := log_le_log (by positivity) hd
  have hg : log ((2:ℝ)^n)/ρ ≤ -B - log (val t v) := by
    rw [div_le_iff₀ hp]
    nlinarith
  linarith

theorem sparse_count (ha : 0 < a) (hp : 0 < ρ) (hu : ρ < 1) (hb : 0 ≤ B) :
    (#(sparse a ρ B):ℝ) * exp B ≤ (a*5) * (1 - shrink ρ)⁻¹ := by
  let S := sparse a ρ B
  have hS : S ⊆ grid a := filter_subset ..
  have hv (b : ℕ) (h : b ∈ S) :
      ∃ v, 0 < val (atGrid a b) v ∧ val (atGrid a b) v < 1 ∧
        log (D v) + B < ρ * (-log (val (atGrid a b) v)) := by
    have he := (mem_filter.mp h).2
    unfold Regular at he
    push Not at he
    exact he
  choose! v h₁ h₂ h₃ using hv
  let slope := fun b => (v b).2
  change (#S:ℝ)*exp B ≤ _
  rw [←nsmul_eq_mul,←sum_const]
  apply dyadic _ (fun b => D (v b)) zero_lt_one (fun b h => D_lower (h₁ b h) (h₂ b h))
    (by positivity) (by unfold shrink; positivity) (shrink_lt hp hu)
  intro n T hT ht
  simp only [one_mul] at ht
  have hq : (#(T.image slope):ℝ) ≤ 5*2^n := by
    apply slope_count
    intro p he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (ht i hi).2
  calc
    _ ≤ (#(T.image slope):ℝ) * (a * scaleDown B ρ n * exp B) := by
      apply fiber_bound
      intro p _
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (exp_pos B).le
      apply fixed_slope ha (exp_pos _).le ((filter_subset ..).trans (hT.trans hS)) p
      intro i hi
      obtain ⟨hi',rfl⟩ := mem_filter.mp hi
      have he := hT hi'
      exact ⟨(v i).1,h₁ i he,tiny hp hu hb (h₁ i he) (h₃ i he) (ht i hi').1⟩
    _ ≤ 5*2^n * (a * scaleDown B ρ n * exp B) :=
      mul_le_mul_of_nonneg_right hq (by unfold scaleDown; positivity)
    _ = _ := by rw [←scaleDown_pow B]; ring

end ShortGCD.Recent
