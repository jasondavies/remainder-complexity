module

public import ShortGCD.Acceleration.SparseRows

@[expose] public section

/-! # A logarithmic number of points in one interval suffices
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {C n N d j i t x y z a b q H : ℕ}
variable {u v : ℤ × ℤ}

variable {T : Finset ℕ} {f : Formula} {F P M : ℕ → Formula}

open Real

/-- Normalization is for the estimates only. Each available value is a
natural number expressed in the same positive unit. -/
structure InBand (T : Finset ℕ) (U c R : ℝ) : Prop where
  unit : 0 < U
  pos : 0 < c
  precision : 1 ≤ R
  band : ∀ x ∈ T, c ≤ x/U ∧ (x:ℝ)/U < 2*c ∧ (x:ℝ)/U ≤ 1
  spacing : ∀ a ∈ T, ∀ b ∈ T, a < b → 1/(2:ℝ)^R ≤ b/U - a/U

variable {U c R : ℝ}

theorem InBand.comparable (p : InBand T U c R) (hx : x ∈ T) (hy : y ∈ T) : x < 2*y := by
  have h₁ := (p.band x hx).2.1
  have h₂ := (p.band y hy).1
  have he : (x:ℝ)/U < 2*(y/U) := by linarith
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right p.unit] at he
  exact_mod_cast he

theorem InBand.size (p : InBand T U c R) (hx : x ∈ T)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a < b) (ht : R ≤ (2:ℝ)^t) :
    x ≤ 2^(2^t)*(b-a) := by
  have hu := (p.band x hx).2.2
  have h := p.spacing a ha b hb hab
  have hh : 1/(2:ℝ)^(2^t:ℕ) ≤ 1/(2:ℝ)^R := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast ht)
  have hv := hh.trans h
  rw [← sub_div,← Nat.cast_sub hab.le,div_le_div_iff₀ (by positivity) p.unit,
    one_mul,mul_comm] at hv
  rw [div_le_iff₀ p.unit,one_mul] at hu
  exact_mod_cast hu.trans hv

def sparseConstant (H : ℕ) := 3 * sparseSize H

theorem log_bins (hR : 1 ≤ R)
    (hT : (sparseConstant H:ℝ)*Real.logb 2 (R+2) ≤ #T) :
    ∃ t : ℕ, R ≤ (2:ℝ)^t ∧ sparseSize H*(t+1) ≤ #T := by
  let t := ⌈Real.logb 2 R⌉₊
  have h₀ : (1:ℝ) ≤ Real.logb 2 R + 1 := by
    have he : (0:ℝ) ≤ Real.logb 2 R := by
      rw [le_logb_iff_rpow_le (by norm_num) (by linarith),rpow_zero]
      exact hR
    linarith
  have h₁ : Real.logb 2 R ≤ Real.logb 2 (R+2) :=
    logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have h₂ : 1 ≤ Real.logb 2 (R+2) := by
    rw [le_logb_iff_rpow_le (by norm_num) (by linarith),rpow_one]
    linarith
  refine ⟨t,?_,?_⟩
  · rw [← rpow_natCast,← logb_le_iff_le_rpow (by norm_num) (by linarith)]
    exact Nat.le_ceil _
  have h₃ : (t:ℝ)+1 ≤ 3*Real.logb 2 (R+2) := by
    have he : (t:ℝ) < Real.logb 2 R+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have h₄ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) (sparseSize H))
  unfold sparseConstant at hT
  push_cast at hT
  rw [← mul_assoc,mul_comm (↑(sparseSize H):ℝ) 3] at h₄
  exact_mod_cast h₄.trans hT

theorem sparse_list (hH : 0 < H) (s : Segment e N) (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    (hl : ∀ j ≤ N, Real.logb 2 ((e 0:ℝ)/e j) ≤ p*j)
    (hr : (n:ℝ)*(100*p)^(d+(H+5)+3) ≤ N)
    (h : Available e n d T F) (hi : DisjointGaps e T F)
    (hb : InBand T U c R) (ht : (sparseConstant H:ℝ)*Real.logb 2 (R+2) ≤ #T) :
    FromSet e n d H T F := by
  obtain ⟨t,h₁,h₂⟩ := log_bins hb.precision ht
  have hc : 0 < ⌈p⌉₊ := Nat.ceil_pos.mpr (by linarith)
  exact sparse_integer h hc hH (log_bound s hl) (reserve_scale hp hn hr) hi
    (fun _ hx _ hy => hb.comparable hx hy)
    (fun _ hx _ ha _ hb' hab => hb.size hx ha hb' hab h₁) le_rfl h₂

end ShortGCD.Acceleration.Formal
