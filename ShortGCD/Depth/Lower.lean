module

public import ShortGCD.Depth.Growth

@[expose] public section

/-! # A lower bound at the Pell inputs

The threshold 2 · 128^(3^j) gives leading coefficient 1/log₂(3)
in front of log₂ log₂ y. All the estimates below are integral.
-/

namespace ShortGCD.ClosureDepth.Pell

variable {x y : ℕ}

lemma pair (hy : 1 ≤ y) (he : x^2 = 2*y^2+1) : Pair x y := by
  have ha : y ≤ x := by nlinarith
  have hb : x ≤ 2*y := by nlinarith
  exact ⟨by exact_mod_cast hy, by exact_mod_cast ha, by exact_mod_cast hb, by exact_mod_cast he⟩

/-- The square of the gcd of x+1 and y is between (x+1)/2 and 2(x+1). -/
theorem gcd_bounds (he : x^2 = 2*y^2+1) :
    x+1 ≤ 2*Nat.gcd (x+1) y^2 ∧ Nat.gcd (x+1) y^2 ≤ 2*(x+1) := by
  let a := x+1
  let g := Nat.gcd a y
  have eq : a^2 = 2*y^2 + 2*a := by unfold a; nlinarith
  have hx : g^2 ∣ a^2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left a y) _
  have hy : g^2 ∣ y^2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_right a y) _
  have hn : 0 < g := Nat.gcd_pos_of_pos_left y (Nat.succ_pos _)
  have hl : a ∣ 2*y^2 := by
    have h : a ∣ 2*y^2 + 2*a := eq ▸ (dvd_pow_self a (by decide : 2 ≠ 0))
    exact (Nat.dvd_add_iff_left (dvd_mul_left a 2)).mpr h
  constructor
  · have h : a ∣ Nat.gcd (2*a) (2*y^2) := Nat.dvd_gcd (dvd_mul_left a 2) hl
    rw [Nat.gcd_mul_left] at h
    have hd : Nat.gcd a (y^2) ∣ g^2 := by
      simpa only [gcd_eq_nat_gcd] using
        (gcd_pow_right_dvd_pow_gcd (a := a) (b := y) (k := 2))
    exact Nat.le_of_dvd (show 0 < 2*g^2 by positivity) (h.trans (Nat.mul_dvd_mul_left _ hd))
  · rw [eq] at hx
    have hd : g^2 ∣ 2*a :=
      (Nat.dvd_add_iff_right (hy.mul_left 2)).mpr hx
    exact Nat.le_of_dvd (show 0 < 2*a by unfold a; positivity) hd

private lemma excluded {X Y G B : ℤ} (h : Pair X Y) (hb : 1 ≤ B)
    (hs : 256*B^2 ≤ Y) (hg : 0 ≤ G)
    (hl : X+1 ≤ 2*G^2) (hh : G^2 ≤ 2*(X+1)) (U : Form X Y B G) : False := by
  have hy := h.pos
  rcases U.gap h (by nlinarith) with hgap | hgap
  · rw [abs_of_nonneg hg] at hgap
    nlinarith [h.lo]
  · rw [abs_of_nonneg hg] at hgap
    have hu : G^2 ≤ 6*Y := by linarith [h.hi]
    have hn : Y^2 ≤ (6*B*G)^2 := by gcongr
    have hm : 36*B^2*G^2 ≤ 36*B^2*(6*Y) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ Y by omega),
      mul_pos (sq_pos_of_pos (show 0 < B by omega)) (show 0 < Y by omega)]

def threshold (j : ℕ) := 2*128^(3^j)

theorem not_mem (he : x^2 = 2*y^2+1) {j : ℕ} (hy : threshold j ≤ y) :
    (Nat.gcd (x+1) y : ℤ) ∉ stage (x+1) y j := by
  intro hz
  have hpos : 0 < y := (show 0 < threshold j by unfold threshold; positivity).trans_le hy
  have hp := pair hpos he
  have hs : 256 * height j ^ 2 ≤ y := by
    have h : (2:ℤ)*128^(3^j) ≤ y := by exact_mod_cast hy
    rw [← height_formula] at h
    linarith
  obtain ⟨U⟩ := covers hp j (by nlinarith) hz
  obtain ⟨hl, hh⟩ := gcd_bounds he
  exact excluded hp (height_pos _) hs (by positivity) (by exact_mod_cast hl)
    (by exact_mod_cast hh) U

/-- A quantitative improvement of the double-logarithmic lower bound on
the same inputs as van den Dries and Moschovakis, Theorem 3.1. -/
theorem lower (he : x^2 = 2*y^2+1) {j : ℕ} (hy : threshold j ≤ y) :
    j < depth (↑(x+1 : ℕ)) y := by
  by_contra! h
  have hm := stage_mono _ _ h (depth_mem (x+1) y (Nat.succ_pos _))
  rw [Int.gcd_natCast_natCast, Nat.cast_add, Nat.cast_one] at hm
  exact not_mem he hy hm

/-- The Pell recurrence crosses any prescribed positive scale with bounded overshoot. -/
theorem at_scale (m : ℕ) (hm : 1 ≤ m) :
    ∃ x y : ℕ, x^2 = 2*y^2+1 ∧ m ≤ y ∧ y ≤ 7*m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨3, 2, by decide⟩
  | succ m hm ih =>
    obtain ⟨x,y,he,hl,hu⟩ := ih
    by_cases h : m+1 ≤ y
    · exact ⟨x,y,he,h,by omega⟩
    have h' : x ≤ 2*y := by nlinarith
    refine ⟨3*x+4*y, 2*x+3*y, ?_, by omega, by omega⟩
    nlinarith

/-- The lower bound holds at every sufficiently large cutoff, with integer
thresholds and both coordinates bounded by that cutoff. -/
theorem worst (N j : ℕ) (hN : 15 * threshold j ≤ N) :
    ∃ a b : ℕ, 1 ≤ b ∧ b < a ∧ a ≤ N ∧ j < depth a b := by
  have ht : 1 ≤ threshold j := by unfold threshold; exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨x,y,he,hl,hu⟩ := at_scale _ ht
  have ha : y ≤ x := by nlinarith
  have hb : x ≤ 2*y := by nlinarith
  exact ⟨x+1, y, by omega, by omega, by omega, lower he hl⟩

end ShortGCD.ClosureDepth.Pell
