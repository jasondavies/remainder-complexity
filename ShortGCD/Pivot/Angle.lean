module

public import ShortGCD.Pivot.Distinct
public import ShortGCD.Pivot.Euler
public import ShortGCD.Deterministic.IteratedLog

@[expose] public section

/-! # Exponents for the two integer coordinates
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

open Deterministic

variable {L p J : ℕ}

/-- In the application L is the bit length of the multiplier bit budget. -/
def tilt (L : ℕ) := (bitLength L : ℝ) / (8 * L)

def index (L : ℕ) := 1 - 2 * tilt L

def arc (L : ℕ) := (1:ℝ) / (2 * L)

lemma tilt_pos (h : 0 < L) : 0 < tilt L := by
  have := bitLength_pos L
  unfold tilt
  positivity

lemma tilt_size (h : 0 < L) : tilt L ≤ 1/8 := by
  have ht : (bitLength L:ℝ) ≤ L := by
    exact_mod_cast (show bitLength L ≤ L from Nat.log_lt_self 2 h.ne')
  rw [tilt,div_le_iff₀ (by positivity)]
  linarith

lemma index_ge (h : 0 < L) : 1/2 ≤ index L := by unfold index; linarith [tilt_size h]

theorem fits_range (h : 0 < L) : Range (tilt L) (index L) :=
  ⟨tilt_pos h, by linarith [index_ge h], by unfold index; linarith [tilt_pos h]⟩

lemma small_exponent (h : 0 < L) :
    0 < arc L ∧ arc L ≤ 1 ∧ 4 / arc L = 8 * L := by
  have hh := (show (1:ℝ) ≤ L by exact_mod_cast h)
  unfold arc
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
  field_simp
  ring

lemma root_width (h : 0 < L) : (2:ℝ)^((bitLength L:ℝ)/2) ≤ √(2*L) := by
  rw [← sq_le_sq₀ (by positivity) (by positivity),sq_sqrt (by positivity),sq,
    ← rpow_add (by norm_num),add_halves,rpow_natCast]
  have hh : 2^bitLength L ≤ 2*L := by
    unfold bitLength
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ h.ne')
  exact_mod_cast hh

lemma compare_small (h : 0 < L) (hp : p.Prime) (hl : p ≤ (2^L)^2) :
    down (index L) p ≤ 2 * √(2*L) * down (1+arc L) p := by
  have hh : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ha := (small_exponent h).1
  have hg := tilt_pos h
  let u := 2*tilt L + arc L
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : (p:ℝ)^u ≤ 2 * √(2*L) := by
    calc
      _ ≤ ((2:ℝ)^(2*L))^u := by
        apply rpow_le_rpow (by positivity) _ hu
        rw [mul_comm, pow_mul]
        exact_mod_cast hl
      _ = 2 * (2:ℝ)^((bitLength L:ℝ)/2) := by
        rw [← rpow_natCast_mul (by norm_num),
          show ((2*L:ℕ):ℝ) * u = 1 + (bitLength L:ℝ)/2 by
            unfold u tilt arc
            push_cast
            field_simp
            ring,rpow_add (by norm_num),rpow_one]
      _ ≤ _ := by gcongr; exact root_width h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hv (down_nn ..))
  rw [down,down,← rpow_add hh]
  congr 1
  unfold index u
  ring

lemma compare_large (h : 0 < L) (hp : p.Prime) (hl : (2^L)^2 ≤ p) :
    down (index L) p ≤ ((2:ℝ)^L)⁻¹ := by
  have h₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [down,rpow_neg h₀.le]
  apply inv_anti₀ (by positivity)
  calc
    _ ≤ √(p:ℝ) := (Real.le_sqrt_of_sq_le (by exact_mod_cast hl))
    _ = (p:ℝ)^((1:ℝ)/2) := Real.sqrt_eq_rpow _
    _ ≤ _ := rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.pos) (index_ge h)

lemma sqrt_price (h : 0 < L) : √(2*(L:ℝ)) * log (8*L) ≤ 8 * L := by
  have ht : 0 < (8:ℝ)*L := by positivity
  have h₁ : log ((8:ℝ)*L) ≤ 2*√(8*L) := by
    have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos ht)
    rw [Real.log_sqrt ht.le] at hh
    linarith
  apply (mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg _)).trans_eq
  rw [mul_left_comm,← sqrt_mul (by positivity),
    show 2*(L:ℝ)*(8*L) = (4*L)^2 by ring,sqrt_sq (by positivity)]
  ring

end ShortGCD.Pivot
