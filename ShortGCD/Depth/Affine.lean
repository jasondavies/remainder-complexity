module

public import ShortGCD.ClosureDepth

@[expose] public section

/-! # Affine height in integer closure

A form represents z by d*z = p*x + q*y + c. Its height accounts
for the denominator twice, once in each coefficient bound and once
in bounding the denominator itself. We keep the sign of d so that
division by a negative integer needs no change of convention.
-/

namespace ShortGCD.ClosureDepth.Pell

/-- A denominator and three numerators with a joint height bound. -/
structure Form (x y B z : ℤ) where
  d : ℤ
  p : ℤ
  q : ℤ
  c : ℤ
  nz : d ≠ 0
  ds : |d|^2 ≤ B
  hp : |d| * |p| ≤ B
  hq : |d| * |q| ≤ B
  hc : |d| * |c| ≤ B
  eq : d*z = p*x + q*y + c

variable {x y B u v : ℤ}

def step (B : ℤ) := 128*B^3

lemma le_sq (h : 1 ≤ B) : B ≤ B^2 := by nlinarith

lemma sq_step (h : 1 ≤ B) : B^2 ≤ step B := by
  unfold step
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg B)]

lemma le_step (h : 1 ≤ B) : B ≤ step B := (le_sq h).trans (sq_step h)

namespace Form

def const (x y : ℤ) (h : 1 ≤ B) (hu : |u| ≤ B) : Form x y B u :=
  ⟨1,0,0,u,by decide,by simpa,by simpa using (show 0 ≤ B by omega),
    by simpa using (show 0 ≤ B by omega),by simpa,by simp⟩

def weaken (U : Form x y B u) {T : ℤ} (h : B ≤ T) : Form x y T u :=
  ⟨U.d, U.p, U.q, U.c, U.nz, U.ds.trans h, U.hp.trans h, U.hq.trans h, U.hc.trans h, U.eq⟩

lemma one (U : Form x y B u) : 1 ≤ B :=
  (Int.one_le_abs U.nz).trans ((le_sq (Int.one_le_abs U.nz)).trans U.ds)

lemma bounds (U : Form x y B u) {t : ℤ} (ht : |U.d| * |t| ≤ B) : |t| ≤ B :=
  (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs U.nz)).trans ht

lemma blend_bound {p q d e k : ℤ} (h : 1 ≤ B) (he : |e|^2 ≤ B)
    (hp : |d| * |p| ≤ B) (hq : |e| * |q| ≤ B) (hk : |d|^2 * |k| ≤ 64*B^2) :
    |d*e| * |e*p + d*k*q| ≤ step B := by
  rw [abs_mul]
  calc
    _ ≤ |d| * |e| * (|e*p| + |d*k*q|) := by
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ = |e|^2 * (|d| * |p|) + (|d|^2 * |k|) * (|e| * |q|) := by
      simp only [abs_mul]; ring
    _ ≤ B * B + (64*B^2)*B := by gcongr
    _ ≤ step B := by
      unfold step
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg B)]

/-- One merge covers both addition and the remainder by a large divisor.
The quotient bound is weighted by the dividend denominator. -/
def blend (U : Form x y B u) (V : Form x y B v) (k : ℤ)
    (hk : |U.d|^2 * |k| ≤ 64*B^2) : Form x y (step B) (u + k*v) where
  d := U.d * V.d
  p := V.d*U.p + U.d*k*V.p
  q := V.d*U.q + U.d*k*V.q
  c := V.d*U.c + U.d*k*V.c
  nz := mul_ne_zero U.nz V.nz
  ds := by
    rw [abs_mul, mul_pow]
    exact (mul_le_mul U.ds V.ds (sq_nonneg _) (by linarith [U.one])).trans
      (by rw [← sq]; exact sq_step U.one)
  hp := blend_bound U.one V.ds U.hp V.hp hk
  hq := blend_bound U.one V.ds U.hq V.hq hk
  hc := blend_bound U.one V.ds U.hc V.hc hk
  eq := by linear_combination V.d * U.eq + U.d*k * V.eq

/-- A linear combination with controlled coefficient has a cubic height bound. -/
theorem combination (U : Form x y B u) (V : Form x y B v) (k : ℤ)
    (hk : |U.d|^2 * |k| ≤ 64*B^2) : Nonempty (Form x y (128*B^3) (u+k*v)) :=
  ⟨U.blend V k hk⟩

lemma div_height {d : ℤ} (hb : 1 ≤ B) (hd : |d|^2 ≤ B) (hv : |v| ≤ B) :
    |d*v|^2 ≤ step B := by
  rw [abs_mul, mul_pow]
  calc
    _ ≤ B * B^2 := by gcongr
    _ ≤ step B := by unfold step; nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg B)]

lemma div_bound {p d : ℤ} (hb : 1 ≤ B) (hp : |d| * |p| ≤ B)
    (hv : |v| ≤ B) : |d*v| * |p| ≤ step B := by
  rw [abs_mul, mul_right_comm]
  exact (mul_le_mul hp hv (abs_nonneg _) (by omega)).trans
    (by rw [← sq]; exact sq_step hb)

lemma div_error {c d r : ℤ} (hb : 1 ≤ B) (hd : |d|^2 ≤ B)
    (hc : |d| * |c| ≤ B) (hv : |v| ≤ B) (hr : |r| ≤ B) :
    |d*v| * |c - d*r| ≤ step B := by
  calc
    _ ≤ |d*v| * (|c| + |d*r|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    _ = (|d| * |c|) * |v| + |d|^2 * |v| * |r| := by simp only [abs_mul]; ring
    _ ≤ B*B + B*B*B := by gcongr
    _ ≤ step B := by
      unfold step
      nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg B)]

/-- A division by a small integer multiplies the denominator. -/
def smallDiv (U : Form x y B u) {t r : ℤ} (hn : v ≠ 0)
    (hv : |v| ≤ B) (hr : |r| ≤ B) (he : r = u - v*t) :
    Form x y (step B) t where
  d := U.d * v
  p := U.p
  q := U.q
  c := U.c - U.d*r
  nz := mul_ne_zero U.nz hn
  ds := div_height U.one U.ds hv
  hp := div_bound U.one U.hp hv
  hq := div_bound U.one U.hq hv
  hc := div_error U.one U.ds U.hc hv hr
  eq := by linear_combination U.eq + U.d * he

end Form

/-- Signed integer quotient rounds down, even when the divisor is negative. -/
lemma rem_abs (u : ℤ) (hv : v ≠ 0) : |rem u v| < |v| := by
  have h₁ := Int.floor_le ((u:ℚ) / v)
  have h₂ := Int.lt_floor_add_one ((u:ℚ) / v)
  unfold rem iq
  rw [ite_eq_right hv]
  rcases lt_or_gt_of_ne hv with h | h
  · have h' : (v:ℚ) < 0 := by exact_mod_cast h
    have h₃ := (le_div_iff_of_neg h').mp h₁
    have h₄ := (div_lt_iff_of_neg h').mp h₂
    rw [abs_of_neg h, abs_lt]
    constructor <;> qify <;> linarith
  · have h' : (0:ℚ) < v := by exact_mod_cast h
    have h₃ := (le_div_iff₀ h').mp h₁
    have h₄ := (div_lt_iff₀ h').mp h₂
    rw [abs_of_pos h, abs_lt]
    constructor <;> qify <;> linarith

end ShortGCD.ClosureDepth.Pell
