module

public import Mathlib

@[expose] public section

/-! # Two-register slopes, real Pierce iteration and local moment estimates

The quotient constraints below are necessary conditions for positive
Euclid and Pierce paths. They are imposed symbolically. The last five
lemmas compare endpoint expressions on a single affine interval. The
hypotheses include the needed ratio and overlap inequalities.
-/

namespace ShortGCD.Moments

theorem lt_iff_rem_rem_eq_zero {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    x < y ↔ (x % y ≠ 0 ∧ (x % y) % x = 0) := by
  constructor
  · intro hlt
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_self]
    exact ⟨by omega, rfl⟩
  · rintro ⟨hmod_ne, hrem0⟩
    by_contra hge
    push Not at hge
    have hlt_y : x % y < y := Nat.mod_lt x hy
    have hlt_x : x % y < x := lt_of_lt_of_le hlt_y hge
    rw [Nat.mod_eq_of_lt hlt_x] at hrem0
    exact hmod_ne hrem0

theorem eq_iff_rem_eq_zero_and {x y : ℕ} (_hx : 0 < x) (_hy : 0 < y) :
    x = y ↔ (x % y = 0 ∧ y % x = 0) := by
  constructor
  · rintro rfl; exact ⟨Nat.mod_self x, Nat.mod_self x⟩
  · rintro ⟨h1, h2⟩
    have hd1 : y ∣ x := Nat.dvd_of_mod_eq_zero h1
    have hd2 : x ∣ y := Nat.dvd_of_mod_eq_zero h2
    exact Nat.dvd_antisymm hd2 hd1

/-- After forming `r = x % y`, retain `y` (Euclid) or `x` (Pierce). -/
inductive TwoRegMove where
  | euclid : TwoRegMove
  | pierce : TwoRegMove
  deriving DecidableEq, Repr

/-- Slopes with respect to the second input. The flag records a preceding
Pierce step, which forces a quotient of at least two when the divisor is positive. -/
structure SlopeState where
  dx : ℤ
  dy : ℤ
  halfBound : Bool

def SlopeState.step (s : SlopeState) (m : TwoRegMove) (q : ℕ) : SlopeState :=
  match m with
  | .euclid => ⟨s.dy, s.dx - (q : ℤ) * s.dy, false⟩
  | .pierce => ⟨s.dx, s.dx - (q : ℤ) * s.dy, true⟩

def SlopeState.Valid (s : SlopeState) : Prop :=
  s.dx.natAbs ≤ s.dy.natAbs ∧ (0 < s.dx * s.dy → s.halfBound = true)

/-- Necessary quotient conditions for this flag. -/
def SlopeState.ValidQ (s : SlopeState) (q : ℕ) : Prop :=
  1 ≤ q ∧ (s.halfBound = true → 2 ≤ q)

private lemma natAbs_sub_mul_ge_of_opp {a b : ℤ} {q : ℕ} (hopp : a * b ≤ 0) :
    q * b.natAbs ≤ (a - (q : ℤ) * b).natAbs := by
  have h1 : (a - (q : ℤ) * b) ^ 2 = a ^ 2 + (q : ℤ) ^ 2 * b ^ 2 - 2 * (q : ℤ) * (a * b) := by
    ring
  have h2 : ((q : ℤ) * b) ^ 2 ≤ (a - (q : ℤ) * b) ^ 2 := by
    have hnn1 : 0 ≤ a ^ 2 := sq_nonneg a
    have hnn2 : 0 ≤ -2 * (q : ℤ) * (a * b) := by
      have hq : (0 : ℤ) ≤ q := Int.natCast_nonneg q
      nlinarith
    nlinarith
  have h3 : (((q * b.natAbs : ℕ) : ℤ)) ^ 2 ≤ (((a - (q : ℤ) * b).natAbs : ℕ) : ℤ) ^ 2 := by
    have hl : (((q * b.natAbs : ℕ) : ℤ)) ^ 2 = ((q : ℤ) * b) ^ 2 := by
      push_cast
      rw [mul_pow, sq_abs]
      ring
    have hr : (((a - (q : ℤ) * b).natAbs : ℕ) : ℤ) ^ 2 = (a - (q : ℤ) * b) ^ 2 :=
      Int.natAbs_sq _
    rw [hl, hr]
    exact h2
  have h4 : (q * b.natAbs) ^ 2 ≤ (a - (q : ℤ) * b).natAbs ^ 2 := by exact_mod_cast h3
  exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp h4

private lemma natAbs_sub_mul_ge_of_same {a b : ℤ} {q : ℕ} (hle : a.natAbs ≤ b.natAbs)
    (hq : 2 ≤ q) :
    q * b.natAbs ≤ 2 * (a - (q : ℤ) * b).natAbs := by
  have htri : ((q : ℤ) * b).natAbs ≤ (a - (q : ℤ) * b).natAbs + a.natAbs := by
    have h := Int.natAbs_add_le (a - (q : ℤ) * b) (-a)
    have heq : a - (q : ℤ) * b + -a = -((q : ℤ) * b) := by ring
    rw [heq, Int.natAbs_neg, Int.natAbs_neg] at h
    exact h
  have hqb : ((q : ℤ) * b).natAbs = q * b.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [hqb] at htri
  have h1 : (q - 1) * b.natAbs ≤ (a - (q : ℤ) * b).natAbs := by
    have hsub : (q - 1) * b.natAbs + b.natAbs = q * b.natAbs := by
      conv_rhs => rw [show q = (q - 1) + 1 by omega]
      rw [add_mul, one_mul]
    omega
  have h2 : q ≤ 2 * (q - 1) := by omega
  calc q * b.natAbs ≤ (2 * (q - 1)) * b.natAbs := Nat.mul_le_mul_right _ h2
    _ = 2 * ((q - 1) * b.natAbs) := by ring
    _ ≤ 2 * (a - (q : ℤ) * b).natAbs := Nat.mul_le_mul_left 2 h1

theorem twoReg_step_invariant {s : SlopeState} {m : TwoRegMove} {q : ℕ}
    (hv : s.Valid) (hq : s.ValidQ q) :
    (s.step m q).Valid ∧ q * s.dy.natAbs ≤ 2 * (s.step m q).dy.natAbs := by
  have hdy_grow : q * s.dy.natAbs ≤ 2 * (s.dx - (q : ℤ) * s.dy).natAbs ∧
      s.dy.natAbs ≤ (s.dx - (q : ℤ) * s.dy).natAbs := by
    by_cases hpos : 0 < s.dx * s.dy
    · have hq2 : 2 ≤ q := hq.2 (hv.2 hpos)
      have hg := natAbs_sub_mul_ge_of_same hv.1 hq2
      refine ⟨hg, ?_⟩
      have h2dy : 2 * s.dy.natAbs ≤ q * s.dy.natAbs := Nat.mul_le_mul_right _ hq2
      omega
    · push Not at hpos
      have hg := natAbs_sub_mul_ge_of_opp (q := q) hpos
      have h1dy : s.dy.natAbs ≤ q * s.dy.natAbs := by
        calc s.dy.natAbs = 1 * s.dy.natAbs := (one_mul _).symm
          _ ≤ q * s.dy.natAbs := Nat.mul_le_mul_right _ hq.1
      exact ⟨by omega, h1dy.trans hg⟩
  cases m with
  | pierce =>
    refine ⟨⟨hv.1.trans hdy_grow.2, fun _ => rfl⟩, hdy_grow.1⟩
  | euclid =>
    refine ⟨⟨hdy_grow.2, ?_⟩, hdy_grow.1⟩
    -- For Euclid, `dx' = dy` and `dy' = dx - q * dy`. We show `dy * (dx - q * dy) ≤ 0`.
    intro hstrict
    exfalso
    simp only [SlopeState.step] at hstrict
    have hmul : s.dy * (s.dx - (q : ℤ) * s.dy) = s.dx * s.dy - (q : ℤ) * s.dy ^ 2 := by ring
    rw [hmul] at hstrict
    have hsq : s.dx * s.dy ≤ s.dy ^ 2 := by
      have habs : (s.dx * s.dy).natAbs ≤ (s.dy ^ 2).natAbs := by
        rw [Int.natAbs_mul, sq, Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ hv.1
      have h1 : s.dx * s.dy ≤ ((s.dx * s.dy).natAbs : ℤ) := Int.le_natAbs
      have h2 : ((s.dy ^ 2).natAbs : ℤ) = s.dy ^ 2 := Int.natAbs_of_nonneg (sq_nonneg s.dy)
      have h3 : ((s.dx * s.dy).natAbs : ℤ) ≤ ((s.dy ^ 2).natAbs : ℤ) := by exact_mod_cast habs
      omega
    have hq1 : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.1
    have hdy2 : 0 ≤ s.dy ^ 2 := sq_nonneg s.dy
    nlinarith

def SlopeState.exec (s : SlopeState) : List (TwoRegMove × ℕ) → SlopeState
  | [] => s
  | (m, q) :: rest => (s.step m q).exec rest

def SlopeState.ValidTraj (s : SlopeState) : List (TwoRegMove × ℕ) → Prop
  | [] => True
  | (m, q) :: rest => s.ValidQ q ∧ (s.step m q).ValidTraj rest

theorem twoReg_slope_ge_aux (s : SlopeState) (traj : List (TwoRegMove × ℕ))
    (hv : s.Valid) (ht : s.ValidTraj traj) :
    (traj.map Prod.snd).prod * s.dy.natAbs ≤ 2 ^ traj.length * (s.exec traj).dy.natAbs := by
  induction traj generalizing s with
  | nil => simp [SlopeState.exec]
  | cons p rest ih =>
    cases p with
    | mk m q =>
      obtain ⟨hq, ht_rest⟩ := ht
      obtain ⟨hv', hgrow⟩ := twoReg_step_invariant hv hq
      have hih := ih (s.step m q) hv' ht_rest
      simp only [List.map_cons, List.prod_cons, List.length_cons, SlopeState.exec]
      calc q * (rest.map Prod.snd).prod * s.dy.natAbs
          = (rest.map Prod.snd).prod * (q * s.dy.natAbs) := by ring
        _ ≤ (rest.map Prod.snd).prod * (2 * (s.step m q).dy.natAbs) :=
            Nat.mul_le_mul_left _ hgrow
        _ = 2 * ((rest.map Prod.snd).prod * (s.step m q).dy.natAbs) := by ring
        _ ≤ 2 * (2 ^ rest.length * ((s.step m q).exec rest).dy.natAbs) :=
            Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (rest.length + 1) * ((s.step m q).exec rest).dy.natAbs := by
            rw [pow_succ]; ring

/-- The quotient product measures the growth of the second slope up to a factor
of two at each step. -/
theorem twoReg_slope_ge (traj : List (TwoRegMove × ℕ))
    (ht : (SlopeState.mk 0 1 false).ValidTraj traj) :
    (traj.map Prod.snd).prod ≤ 2 ^ traj.length * ((SlopeState.mk 0 1 false).exec traj).dy.natAbs := by
  have hv0 : (SlopeState.mk 0 1 false).Valid := ⟨by decide, by simp⟩
  simpa using twoReg_slope_ge_aux ⟨0, 1, false⟩ traj hv0 ht

/-- The real Pierce step with first input one. -/
noncomputable def pierceRealStep (x : ℝ) : ℝ :=
  1 - (⌊1 / x⌋ : ℝ) * x

noncomputable def pierceReal (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => pierceRealStep (pierceReal x n)

/-- The power traces for the polynomial `X² − M X + 1`. -/
def lucasSeq (M : ℕ) : ℕ → ℤ
  | 0 => 2
  | 1 => (M : ℤ)
  | d + 2 => (M : ℤ) * lucasSeq M (d + 1) - lucasSeq M d

lemma lucasSeq_ge_three {M : ℕ} (hM : 3 ≤ M) :
    ∀ d : ℕ, 1 ≤ d → 3 ≤ lucasSeq M d ∧ lucasSeq M (d - 1) < lucasSeq M d := by
  intro d
  induction d with
  | zero => intro h; omega
  | succ d ih =>
    cases d with
    | zero =>
      intro _
      simp only [Nat.add_sub_cancel, lucasSeq]
      omega
    | succ d =>
      intro _
      obtain ⟨hge, hlt⟩ := ih (by omega)
      simp only [lucasSeq, Nat.add_sub_cancel]
      have hM3 : (3 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
      have hlt' : lucasSeq M d < lucasSeq M (d + 1) := by simpa using hlt
      constructor <;> nlinarith

lemma lucasSeq_eq_pow_add_inv {lam : ℝ} {M : ℕ} (hlam : 1 < lam) (hsum : lam + lam⁻¹ = (M : ℝ)) :
    ∀ d : ℕ, (lucasSeq M d : ℝ) = lam ^ d + (lam⁻¹) ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => simp [lucasSeq]; norm_num
    | 1 => simpa [lucasSeq] using hsum.symm
    | d + 2 =>
      have h1 := ih (d + 1) (by omega)
      have h0 := ih d (by omega)
      simp only [lucasSeq, Int.cast_sub, Int.cast_mul, Int.cast_natCast, h1, h0, ← hsum]
      have hne : lam ≠ 0 := by linarith
      have hinv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hne
      have hmul : (lam + lam⁻¹) * (lam ^ (d + 1) + (lam⁻¹) ^ (d + 1)) =
          (lam ^ (d + 2) + (lam⁻¹) ^ (d + 2)) + (lam ^ d + (lam⁻¹) ^ d) := by
        calc (lam + lam⁻¹) * (lam ^ (d + 1) + (lam⁻¹) ^ (d + 1))
            = lam * lam ^ (d + 1) + lam⁻¹ * (lam⁻¹) ^ (d + 1) +
              (lam * lam⁻¹) * (lam⁻¹) ^ d + (lam * lam⁻¹) * lam ^ d := by
              rw [pow_succ', pow_succ']; ring
          _ = lam ^ (d + 2) + (lam⁻¹) ^ (d + 2) + (lam ^ d + (lam⁻¹) ^ d) := by
              rw [hinv, pow_succ', pow_succ']; ring
      linarith

/-- Two steps cube the reciprocal power of the quadratic unit. -/
theorem pierceReal_two_steps_lucas {lam : ℝ} {M : ℕ} (hlam : 1 < lam) (hM : 3 ≤ M)
    (hsum : lam + lam⁻¹ = (M : ℝ)) {d : ℕ} (hd : 1 ≤ d) :
    pierceRealStep (pierceRealStep ((lam⁻¹) ^ d)) = (lam⁻¹) ^ (3 * d) := by
  have hlampos : 0 < lam := by linarith
  have hinv_pos : 0 < lam⁻¹ := inv_pos.mpr hlampos
  have hinv_lt1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hx_pos : 0 < (lam⁻¹) ^ d := pow_pos hinv_pos d
  have hx_lt1 : (lam⁻¹) ^ d < 1 := pow_lt_one₀ hinv_pos.le hinv_lt1 (by omega)
  have hL : (lucasSeq M d : ℝ) = lam ^ d + (lam⁻¹) ^ d := lucasSeq_eq_pow_add_inv hlam hsum d
  have hinv_pow : 1 / (lam⁻¹) ^ d = lam ^ d := by
    rw [one_div, ← inv_pow, inv_inv]
  -- Step 1: 1 / (lam⁻¹)^d = lam^d = L_d - (lam⁻¹)^d ∈ (L_d - 1, L_d), so ⌊1 / x⌋ = L_d - 1
  have hfl1 : ⌊1 / (lam⁻¹) ^ d⌋ = lucasSeq M d - 1 := by
    rw [Int.floor_eq_iff, hinv_pow]
    push_cast
    constructor <;> linarith
  have hstep1 : pierceRealStep ((lam⁻¹) ^ d) = (lam⁻¹) ^ d - (lam⁻¹) ^ (2 * d) := by
    unfold pierceRealStep
    rw [hfl1]
    push_cast
    rw [hL]
    have hmul1 : lam ^ d * (lam⁻¹) ^ d = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hlampos.ne', one_pow]
    have hpow2 : (lam⁻¹) ^ d * (lam⁻¹) ^ d = (lam⁻¹) ^ (2 * d) := by
      rw [← pow_add, two_mul]
    nlinarith
  -- Step 2: let y = (lam⁻¹)^d - (lam⁻¹)^(2d) > 0. Check 1 - (L_d + 1) * y = (lam⁻¹)^(3d) ∈ (0, y).
  set y : ℝ := (lam⁻¹) ^ d - (lam⁻¹) ^ (2 * d) with hy_def
  have hpow2 : (lam⁻¹) ^ (2 * d) = (lam⁻¹) ^ d * (lam⁻¹) ^ d := by rw [two_mul, pow_add]
  have hpow3 : (lam⁻¹) ^ (3 * d) = (lam⁻¹) ^ d * (lam⁻¹) ^ (2 * d) := by
    rw [show 3 * d = d + 2 * d by omega, pow_add]
  have hy_pos : 0 < y := by
    rw [hy_def, hpow2]
    nlinarith
  have hid : (lucasSeq M d + 1 : ℝ) * y = 1 - (lam⁻¹) ^ (3 * d) := by
    rw [hL, hy_def, hpow3, hpow2]
    have hmul1 : lam ^ d * (lam⁻¹) ^ d = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hlampos.ne', one_pow]
    calc (lam ^ d + (lam⁻¹) ^ d + 1) * ((lam⁻¹) ^ d - (lam⁻¹) ^ d * (lam⁻¹) ^ d)
        = (lam ^ d * (lam⁻¹) ^ d) * (1 - (lam⁻¹) ^ d) + (lam⁻¹) ^ d - (lam⁻¹) ^ d * ((lam⁻¹) ^ d * (lam⁻¹) ^ d) := by
          ring
      _ = 1 - (lam⁻¹) ^ d * ((lam⁻¹) ^ d * (lam⁻¹) ^ d) := by rw [hmul1]; ring
  have h3_lt_y : (lam⁻¹) ^ (3 * d) < y := by
    have hinv_half : lam⁻¹ < 1 / 2 := by
      have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hlam2 : 2 < lam := by nlinarith
      rw [inv_lt_comm₀ hlampos (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
      exact hlam2
    have hxd_half : (lam⁻¹) ^ d < 1 / 2 := by
      calc (lam⁻¹) ^ d ≤ (lam⁻¹) ^ 1 := pow_le_pow_of_le_one hinv_pos.le hinv_lt1.le hd
        _ = lam⁻¹ := pow_one _
        _ < 1 / 2 := hinv_half
    rw [hy_def, hpow3, hpow2]
    nlinarith
  have h3_pos : 0 < (lam⁻¹) ^ (3 * d) := pow_pos hinv_pos (3 * d)
  have hfl2 : ⌊1 / y⌋ = lucasSeq M d + 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ hy_pos, hid]
      linarith
    · rw [div_lt_iff₀ hy_pos]
      have : (lucasSeq M d + 1 + 1 : ℝ) * y = (lucasSeq M d + 1 : ℝ) * y + y := by ring
      rw [this, hid]
      linarith
  rw [hstep1]
  unfold pierceRealStep
  rw [hfl2]
  push_cast
  rw [hid]
  ring

/-- Exact even iterates for an irrational starting point. -/
theorem pierce_lucas_iter_eq {lam : ℝ} {M : ℕ} (hlam : 1 < lam) (hM : 3 ≤ M)
    (hsum : lam + lam⁻¹ = (M : ℝ)) :
    ∀ r : ℕ, pierceReal lam⁻¹ (2 * r) = (lam⁻¹) ^ (3 ^ r) := by
  intro r
  induction r with
  | zero => simp [pierceReal]
  | succ r ih =>
    have h2 : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
    rw [h2, pierceReal, pierceReal, ih]
    have h3pos : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by omega)
    rw [pierceReal_two_steps_lucas hlam hM hsum h3pos, pow_succ']

/-- The two endpoint equations of a complete quotient interval give a bounded
ratio in either of the stated cases. -/
theorem fullCell_y_ratio_le_two {xstar c y0 y1 : ℝ} {q : ℤ}
    (hy0 : 0 < y0) (hy1 : 0 < y1)
    (h0 : xstar + c * y0 = (q : ℝ) * y0)
    (h1 : xstar + c * y1 = ((q : ℝ) + 1) * y1)
    (hcase : (0 < xstar ∧ c + 1 ≤ (q : ℝ)) ∨ xstar < 0) :
    y0 ≤ 2 * y1 := by
  have heq0 : ((q : ℝ) - c) * y0 = xstar := by linarith
  have heq1 : ((q : ℝ) + 1 - c) * y1 = xstar := by linarith
  rcases hcase with ⟨hxp, hqc⟩ | hxn
  · -- x_* > 0 and q - c ≥ 1 => (q + 1 - c) ≤ 2 * (q - c) => y0 ≤ 2 * y1
    have hmul : ((q : ℝ) - c) * y0 ≤ ((q : ℝ) - c) * (2 * y1) := by
      have h2 : (q : ℝ) + 1 - c ≤ 2 * ((q : ℝ) - c) := by linarith
      calc ((q : ℝ) - c) * y0 = xstar := heq0
        _ = ((q : ℝ) + 1 - c) * y1 := heq1.symm
        _ ≤ (2 * ((q : ℝ) - c)) * y1 := mul_le_mul_of_nonneg_right h2 hy1.le
        _ = ((q : ℝ) - c) * (2 * y1) := by ring
    exact le_of_mul_le_mul_left hmul (by linarith)
  · -- x_* < 0 => c - q > 0 and y0 < y1 < 2 * y1
    have hneg : ((q : ℝ) + 1 - c) < 0 := by nlinarith
    have hlt : y0 < y1 := by
      have hdiff : ((q : ℝ) - c) * (y0 - y1) = y1 := by linarith
      nlinarith
    linarith

/-- Compare the closed form of the integral for an affine remainder from zero to
`y1` with the lower rectangle of the divisor moment. -/
theorem fullCell_negMoment_le {L y0 y1 σ : ℝ} (hL : 0 ≤ L) (hy0 : 0 < y0) (hy1 : 0 < y1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hratio : y0 ≤ 2 * y1) :
    (L / (1 - σ)) * y1 ^ (-σ) ≤
      (2 ^ σ / (1 - σ)) * (L * (max y0 y1) ^ (-σ)) := by
  have hmax_le : max y0 y1 ≤ 2 * y1 := max_le hratio (by linarith)
  have hmax_pos : 0 < max y0 y1 := lt_max_of_lt_left hy0
  have hpow : (2 * y1) ^ (-σ) ≤ (max y0 y1) ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos hmax_pos hmax_le (by linarith)
  have h2mul : (2 * y1) ^ (-σ) = 2 ^ (-σ) * y1 ^ (-σ) :=
    Real.mul_rpow (by norm_num) hy1.le
  rw [h2mul] at hpow
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ σ := Real.rpow_pos_of_pos (by norm_num) σ
  have hinv2 : (2 : ℝ) ^ σ * (2 : ℝ) ^ (-σ) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
  have hstep : y1 ^ (-σ) ≤ (2 : ℝ) ^ σ * (max y0 y1) ^ (-σ) := by
    calc y1 ^ (-σ) = ((2 : ℝ) ^ σ * (2 : ℝ) ^ (-σ)) * y1 ^ (-σ) := by rw [hinv2, one_mul]
      _ = (2 : ℝ) ^ σ * ((2 : ℝ) ^ (-σ) * y1 ^ (-σ)) := by ring
      _ ≤ (2 : ℝ) ^ σ * (max y0 y1) ^ (-σ) := mul_le_mul_of_nonneg_left hpow h2pos.le
  have h1s : 0 < 1 - σ := by linarith
  calc (L / (1 - σ)) * y1 ^ (-σ)
      ≤ (L / (1 - σ)) * ((2 : ℝ) ^ σ * (max y0 y1) ^ (-σ)) :=
        mul_le_mul_of_nonneg_left hstep (div_nonneg hL h1s.le)
    _ = ((2 : ℝ) ^ σ / (1 - σ)) * (L * (max y0 y1) ^ (-σ)) := by ring

/-- Adjacent interval estimate under explicit slope and height hypotheses. -/
theorem adjPartial_negMoment_le {vL yL y0 sq sadj σ : ℝ}
    (hvL0 : 0 < vL) (hvLy : vL ≤ yL) (hy0 : 0 < y0) (hsq : 0 < sq) (hsadj : 0 < sadj)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hs_ratio : sadj ≤ 2 * sq) (hy_ratio : yL ≤ 2 * y0) :
    vL ^ (1 - σ) / ((1 - σ) * sq) ≤
      (4 / (1 - σ)) * ((y0 / sadj) * y0 ^ (-σ)) := by
  have h1s : 0 < 1 - σ := by linarith
  have hpow_v : vL ^ (1 - σ) ≤ (2 * y0) ^ (1 - σ) :=
    Real.rpow_le_rpow hvL0.le (hvLy.trans hy_ratio) h1s.le
  have h2pow : (2 : ℝ) ^ (1 - σ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - σ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have hmul_pow : (2 * y0) ^ (1 - σ) = (2 : ℝ) ^ (1 - σ) * y0 ^ (1 - σ) :=
    Real.mul_rpow (by norm_num) hy0.le
  have hy_split : y0 ^ (1 - σ) = y0 * y0 ^ (-σ) := by
    rw [sub_eq_add_neg, Real.rpow_add hy0, Real.rpow_one]
  have hnum : vL ^ (1 - σ) ≤ 2 * (y0 * y0 ^ (-σ)) := by
    calc vL ^ (1 - σ) ≤ (2 * y0) ^ (1 - σ) := hpow_v
      _ = (2 : ℝ) ^ (1 - σ) * y0 ^ (1 - σ) := hmul_pow
      _ ≤ 2 * y0 ^ (1 - σ) := mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hy0.le _)
      _ = 2 * (y0 * y0 ^ (-σ)) := by rw [hy_split]
  have hinv_s : 1 / sq ≤ 2 / sadj := by
    rw [div_le_div_iff₀ hsq hsadj]
    linarith
  have hprod : vL ^ (1 - σ) * (1 / sq) ≤ (2 * (y0 * y0 ^ (-σ))) * (2 / sadj) :=
    mul_le_mul hnum hinv_s (by positivity) (by positivity)
  have hdiv := div_le_div_of_nonneg_right hprod h1s.le
  calc vL ^ (1 - σ) / ((1 - σ) * sq)
      = (vL ^ (1 - σ) * (1 / sq)) / (1 - σ) := by field_simp
    _ ≤ ((2 * (y0 * y0 ^ (-σ))) * (2 / sadj)) / (1 - σ) := hdiv
    _ = (4 / (1 - σ)) * ((y0 / sadj) * y0 ^ (-σ)) := by ring

/-- Comparison with a tail having absolute slope `sy`. -/
theorem oppSign_overlap_negMoment_le {vb yb sx sy σ : ℝ} {q : ℕ}
    (hvb0 : 0 < vb) (hvby : vb ≤ yb) (hsx : 0 < sx) (hsy : 0 < sy)
    (hq : 1 ≤ q) (hσ1 : σ < 1) :
    vb ^ (1 - σ) / ((1 - σ) * (sx + (q : ℝ) * sy)) ≤
      yb ^ (1 - σ) / ((1 - σ) * sy) := by
  have h1s : 0 < 1 - σ := by linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqsy : sy ≤ (q : ℝ) * sy := by nlinarith
  have hden : (1 - σ) * sy ≤ (1 - σ) * (sx + (q : ℝ) * sy) := by nlinarith
  have hnum : vb ^ (1 - σ) ≤ yb ^ (1 - σ) :=
    Real.rpow_le_rpow hvb0.le hvby h1s.le
  calc vb ^ (1 - σ) / ((1 - σ) * (sx + (q : ℝ) * sy))
      ≤ yb ^ (1 - σ) / ((1 - σ) * (sx + (q : ℝ) * sy)) :=
        div_le_div_of_nonneg_right hnum (by nlinarith)
    _ ≤ yb ^ (1 - σ) / ((1 - σ) * sy) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (lt_of_lt_of_le hvb0 hvby).le _)
          (by positivity) hden

/-- A lower bound on the absolute remainder slope controls the endpoint ratio. -/
theorem noDrop_fullCell_y_ratio_le_three {d1 d2 y0 y1 D : ℝ} {q : ℤ}
    (_hy0 : 0 < y0) (hy1 : 0 < y1) (hd2 : 0 < |d2|) (_hD : 0 < D)
    (heq0 : |d1 - (q : ℝ) * d2| * y0 = D)
    (heq1 : |d1 - ((q : ℝ) + 1) * d2| * y1 = D)
    (hnodrop : |d2| ≤ 2 * |d1 - (q : ℝ) * d2|) :
    y0 ≤ 3 * y1 := by
  have htri : |d1 - ((q : ℝ) + 1) * d2| ≤ |d1 - (q : ℝ) * d2| + |d2| := by
    have hsplit : d1 - ((q : ℝ) + 1) * d2 = (d1 - (q : ℝ) * d2) + (-d2) := by ring
    rw [hsplit]
    simpa [abs_neg] using abs_add_le (d1 - (q : ℝ) * d2) (-d2)
  have h3 : |d1 - ((q : ℝ) + 1) * d2| ≤ 3 * |d1 - (q : ℝ) * d2| := by linarith
  have hspos : 0 < |d1 - (q : ℝ) * d2| := by linarith
  have hmul : |d1 - (q : ℝ) * d2| * y0 ≤ |d1 - (q : ℝ) * d2| * (3 * y1) := by
    calc |d1 - (q : ℝ) * d2| * y0 = D := heq0
      _ = |d1 - ((q : ℝ) + 1) * d2| * y1 := heq1.symm
      _ ≤ (3 * |d1 - (q : ℝ) * d2|) * y1 := mul_le_mul_of_nonneg_right h3 hy1.le
      _ = |d1 - (q : ℝ) * d2| * (3 * y1) := by ring
  exact le_of_mul_le_mul_left hmul hspos

end ShortGCD.Moments
