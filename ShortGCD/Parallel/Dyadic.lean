module

public import ShortGCD.Parallel.Channels
public import ShortGCD.Packed.Coefficients

@[expose] public section

/-! # From a dyadic approximation to a shorter multiple
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

open FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {L : Menu} {S : Finset Item} {A : Network}
  {s : Finset ℕ} {P U x y H d e i m z v a b c : ℕ} {w : Table} {u : State}

theorem tight {D : ℕ} (hv : v < c) (hD : 0 < D) : D*v/c < D :=
  (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hv)).mpr (Nat.mul_lt_mul_of_pos_left hv hD)

theorem rounding_gap (D v : ℕ) (hc : 0 < c) : Nat.dist (D*v) (D*v/c*c) < c := by
  rw [Nat.dist_eq_sub_of_le_right (Nat.div_mul_le_self ..),
    ← Nat.mod_eq_sub_div_mul]
  exact Nat.mod_lt _ hc

theorem lift_gap {D E : ℕ} (hc : 0 < c) (hb : b ≤ E)
    (he : Nat.dist (b*(D*v/c)) (a*D) ≤ E) :
    D * Nat.dist (b*v) (a*c) ≤ 2*E*c := by
  rw [← Nat.dist_mul_left, mul_left_comm D b, mul_left_comm D a,← mul_assoc a]
  have h := Nat.dist.triangle_inequality (b*(D*v)) (b*(D*v/c)*c) (a*D*c)
  apply h.trans
  rw [Nat.dist_mul_right,mul_assoc b (_/_),Nat.dist_mul_left,two_mul,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul hb (rounding_gap D v hc).le) (Nat.mul_le_mul_right _ he)

/-- Only one bit of precision is lost in rounding the slope. -/
theorem Close.lift (h : Close m (2^(2*m)*v/c) a b) (hc : 0 < c) (hm : 1 ≤ m)
    (ha : ¬ c ∣ b*v) :
    0 < Nat.dist (b*v) (a*c) ∧ 2^(m-1) * Nat.dist (b*v) (a*c) ≤ c := by
  refine ⟨Nat.dist_pos_of_ne fun he => ha (he ▸ dvd_mul_left _ _),?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*2^m by positivity)
  rw [← mul_assoc,← pow_succ',← pow_add,show m+1+(m-1) = 2*m by omega,pow_succ']
  exact lift_gap hc h.den h.error

theorem initial_word (O : Arithmetic M L U) (ha : a ∈ L.items) (ha' : a ≤ U) {t : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hv : v < c) (hl : 1 ≤ t*c) (hu : t*c ≤ U)
    (hv' : Dual M L S d t v) (hc' : Dual M L S d t c) :
    Circuit M L S (d+13) (word ↑(a*v/c:ℕ)) := by
  have h₁ : Circuit M L S (d+1) (word a) := O.literal ha ha'
  have hz : (a:ℝ)*(t*v) ≤ (U:ℝ)^3 := by
    have hvu := (mul_le_mul_of_nonneg_left (show (v:ℝ) ≤ c by exact_mod_cast hv.le) ht.le).trans hu
    apply le_trans _ (pow_le_pow_right₀ O.le (by decide : 2 ≤ 3))
    rw [sq]
    exact mul_le_mul (by exact_mod_cast ha') hvu (by positivity) (by positivity)
  have h₂ := h₁.mulW (hv'.scaled.depth (by omega))
    (by rw [abs_of_nonneg (by positivity)]
        exact hz.trans (by exact_mod_cast (O.power_le (by decide : 3 ≤ 16)).trans O.squared))
  rw [← floor_scale ht hc]
  exact O.divide h₂ (hc'.scaled.depth (by omega)) (by positivity) hz hl
    (hu.trans (by exact_mod_cast O.cube))

end ShortGCD.Parallel
