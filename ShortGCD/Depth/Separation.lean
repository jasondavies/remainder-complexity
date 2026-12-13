module

public import ShortGCD.Depth.Affine

@[expose] public section

/-! # A gap for affine forms on Pell solutions

A nonzero linear part has an integral quadratic norm. The other
factor in the norm is controlled even after multiplying it by
the denominator. This gives a gap between sizes B and y/(6B).
-/

namespace ShortGCD.ClosureDepth.Pell

variable {x y B u v : ℤ}

structure Pair (x y : ℤ) : Prop where
  pos : 1 ≤ y
  lo : y ≤ x
  hi : x ≤ 2*y
  pell : x^2 = 2*y^2 + 1

private lemma nonzero {p q : ℤ} (h : p ≠ 0 ∨ q ≠ 0) : 2*p^2 - q^2 ≠ 0 := by
  intro he
  have hp : p ≠ 0 := by
    intro e
    rw [e] at he
    have hq : q = 0 := by nlinarith
    exact h.elim (· e) (· hq)
  have hr : (2:ℝ)*(p:ℝ)^2 - (q:ℝ)^2 = 0 := by exact_mod_cast he
  apply irrational_sqrt_two.ne_rational |q| |p|
  have hpn : (p:ℝ) ≠ 0 := by exact_mod_cast hp
  rw [Int.cast_abs, Int.cast_abs, Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity),
    div_pow, sq_abs, sq_abs, eq_div_iff (by positivity)]
  linarith

private lemma norm {p q : ℤ} (h : Pair x y) (hn : p ≠ 0 ∨ q ≠ 0) :
    y^2 ≤ |p*x + q*y| * |p*x - q*y| + p^2 := by
  have he : (2*p^2-q^2)*y^2 = (p*x + q*y)*(p*x - q*y) - p^2 := by
    linear_combination -p^2 * h.pell
  calc
    _ ≤ |2*p^2-q^2| * |y^2| := by
      rw [abs_of_nonneg (sq_nonneg y)]
      exact le_mul_of_one_le_left (sq_nonneg _) (Int.one_le_abs (nonzero hn))
    _ = |(p*x + q*y)*(p*x - q*y) - p^2| := by rw [← abs_mul, he]
    _ ≤ _ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (show 0 ≤ p^2 from sq_nonneg p)]

namespace Form

lemma conjugate (U : Form x y B u) (h : Pair x y) :
    |U.d| * |U.p*x - U.q*y| ≤ 3*B*y := by
  have hB := U.one
  have hy := h.pos
  have hx : 0 ≤ x := by linarith [h.lo]
  calc
    _ ≤ |U.d| * (|U.p*x| + |U.q*y|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    _ = (|U.d| * |U.p|)*x + (|U.d| * |U.q|)*y := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ x by linarith [h.lo]),
        abs_of_nonneg (show 0 ≤ y by omega)]
      ring
    _ ≤ B*(2*y) + B*y := by gcongr <;> first | exact U.hp | exact U.hq | exact h.hi
    _ = _ := by ring

lemma upper (U : Form x y B u) (h : Pair x y) :
    |U.d|^2 * |u| ≤ 4*B*y := by
  have hB := U.one
  have hy := h.pos
  have hx : 0 ≤ x := by linarith [h.lo]
  calc
    _ = |U.d| * |U.p*x + U.q*y + U.c| := by rw [← U.eq, abs_mul, sq, mul_assoc]
    _ ≤ |U.d| * (|U.p*x| + |U.q*y| + |U.c|) := by
      gcongr
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ = (|U.d| * |U.p|)*x + (|U.d| * |U.q|)*y + |U.d| * |U.c| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ x by linarith [h.lo]),
        abs_of_nonneg (show 0 ≤ y by omega)]
      ring
    _ ≤ B*(2*y) + B*y + B := by
      gcongr <;> first | exact U.hp | exact U.hq | exact U.hc | exact h.hi
    _ ≤ _ := by nlinarith

theorem gap (U : Form x y B u) (h : Pair x y) (hb : 8*B^2 ≤ y) :
    |u| ≤ B ∨ y ≤ 6*B*|u| := by
  have hB := U.one
  have hy := h.pos
  by_cases hz : U.p = 0 ∧ U.q = 0
  · left
    have he := U.eq
    rw [hz.1, hz.2, zero_mul, zero_mul, zero_add, zero_add] at he
    have hs := U.bounds U.hc
    rw [← he, abs_mul] at hs
    exact U.bounds hs
  right
  have hn : U.p ≠ 0 ∨ U.q ≠ 0 := by tauto
  let w := |U.p*x - U.q*y|
  have hw : w ≤ 3*B*y :=
    (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs U.nz)).trans (U.conjugate h)
  have hl : |U.p*x + U.q*y| ≤ |U.d| * |u| + B := by
    rw [show U.p*x + U.q*y = U.d*u - U.c by linarith [U.eq]]
    simpa only [abs_mul] using (abs_sub (U.d*u) U.c).trans
      (add_le_add_right (U.bounds U.hc) _)
  have hm : y^2 ≤ 3*B*y*|u| + 3*B*y*B + B^2 := by
    calc
      _ ≤ |U.p*x + U.q*y| * w + U.p^2 := norm h hn
      _ ≤ (|U.d| * |u| + B) * w + |U.p|^2 := by
        rw [sq_abs]
        exact add_le_add_left (mul_le_mul_of_nonneg_right hl (abs_nonneg _)) _
      _ = (|U.d| * w) * |u| + w*B + |U.p|^2 := by ring
      _ ≤ _ := by
        have he : |U.d| * w ≤ 3*B*y := U.conjugate h
        have hp := U.bounds U.hp
        gcongr
  apply le_of_mul_le_mul_left _ (show 0 < y by omega)
  nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ y by omega),
    mul_le_mul_of_nonneg_left hy (sq_nonneg B)]

end Form
end ShortGCD.ClosureDepth.Pell
