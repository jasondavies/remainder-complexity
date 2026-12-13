module

public import Mathlib

@[expose] public section

/-! # A uniform capacity estimate for the six moves

The current modulus h starts at t on the real inputs 1,t. Moves A and B
cost one call, C and D cost two, and E and F cost three. The measure of
the small positive outputs, summed over all words of cost k on Jstar, is
bounded by 35^k times the square root of the size threshold.
-/

open MeasureTheory Set Finset
open scoped ENNReal Classical

namespace ShortGCD.Modulus.Capacity

/-! ## Real Remainder, Six-Move Language, and Safe Domain -/

/-- Real remainder `x rem y = x - ⌊x / y⌋₊ * y` (matching `Transfer.execReal`). -/
noncomputable def realRem (x y : ℝ) : ℝ :=
  x - (Nat.floor (x / y) : ℝ) * y

lemma realRem_eq_of_quot {x y : ℝ} {q : ℕ} (hy : 0 < y)
    (hlo : (q : ℝ) * y ≤ x) (hhi : x < ((q + 1 : ℕ) : ℝ) * y) :
    realRem x y = x - (q : ℝ) * y := by
  have hfl : Nat.floor (x / y) = q := by
    rw [Nat.floor_eq_iff (div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) q]) hy.le)]
    exact ⟨(le_div_iff₀ hy).2 hlo, (div_lt_iff₀ hy).2 (by simpa using hhi)⟩
  unfold realRem
  rw [hfl]

lemma realRem_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ realRem x y ∧ realRem x y < y := by
  unfold realRem
  have hdiv : 0 ≤ x / y := div_nonneg hx hy.le
  have h1 : (Nat.floor (x / y) : ℝ) ≤ x / y := Nat.floor_le hdiv
  have h2 : x / y < (Nat.floor (x / y) : ℝ) + 1 := Nat.lt_floor_add_one (x / y)
  constructor
  · have := (le_div_iff₀ hy).1 h1; linarith
  · have := (div_lt_iff₀ hy).1 h2; linarith

lemma realRem_le_self {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 < y) : realRem x y ≤ x := by
  unfold realRem
  have : 0 ≤ (Nat.floor (x / y) : ℝ) * y := by positivity
  linarith

lemma realRem_self {x : ℝ} (hx : 0 < x) : realRem x x = 0 := by
  unfold realRem
  rw [div_self hx.ne']
  simp

/-- The six moves of the scalar modulus language. -/
inductive Move where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- Primitive remainder-call cost of a single move. -/
def Move.cost : Move → ℕ
  | .A => 1
  | .B => 1
  | .C => 2
  | .D => 2
  | .E => 3
  | .F => 3

/-- A six-move word is a list of moves (applied left-to-right). -/
abbrev Word := List Move

/-- Total primitive remainder-call cost of a word. -/
def wordCost : Word → ℕ
  | [] => 0
  | m :: rest => m.cost + wordCost rest

lemma wordCost_append (w₁ w₂ : Word) : wordCost (w₁ ++ w₂) = wordCost w₁ + wordCost w₂ := by
  induction w₁ with
  | nil => simp [wordCost]
  | cons m rest ih => simp [wordCost, ih, Nat.add_assoc]

/-- Evaluate one move on `(1, t)` and current positive modulus `h`, returning `none` if any
divisor is `≤ 0` or if the output is `≤ 0`. -/
noncomputable def evalMove (m : Move) (t h : ℝ) : Option ℝ :=
  if h ≤ 0 then none
  else match m with
  | .A => let r := realRem 1 h; if r ≤ 0 then none else some r
  | .B => let r := realRem t h; if r ≤ 0 then none else some r
  | .C =>
      let u := realRem 1 h
      if u ≤ 0 then none else let r := realRem h u; if r ≤ 0 then none else some r
  | .D =>
      let v := realRem t h
      if v ≤ 0 then none else let r := realRem h v; if r ≤ 0 then none else some r
  | .E =>
      let u := realRem 1 h
      let v := realRem t h
      if u ≤ 0 then none else let r := realRem v u; if r ≤ 0 then none else some r
  | .F =>
      let u := realRem 1 h
      let v := realRem t h
      if v ≤ 0 then none else let r := realRem u v; if r ≤ 0 then none else some r

/-- Evaluate a six-move word starting from modulus `h`, requiring every completed move
to yield a positive modulus. -/
noncomputable def evalWordFrom : Word → ℝ → ℝ → Option ℝ
  | [], _, h => if h ≤ 0 then none else some h
  | m :: rest, t, h =>
      match evalMove m t h with
      | none => none
      | some h' => evalWordFrom rest t h'

/-- Evaluate a six-move word starting from `h = t`. -/
noncomputable def evalWord (w : Word) (t : ℝ) : Option ℝ :=
  evalWordFrom w t t

lemma evalWordFrom_append (w₁ w₂ : Word) (t h : ℝ) :
    evalWordFrom (w₁ ++ w₂) t h =
      match evalWordFrom w₁ t h with
      | none => none
      | some h' => evalWordFrom w₂ t h' := by
  induction w₁ generalizing h with
  | nil =>
    simp only [List.nil_append, evalWordFrom]
    split_ifs with h0
    · cases w₂ with
      | nil => simp [evalWordFrom, h0]
      | cons m rest => simp [evalWordFrom, evalMove, h0]
    · rfl
  | cons m rest ih =>
    simp only [List.cons_append, evalWordFrom]
    cases evalMove m t h with
    | none => rfl
    | some h' => exact ih h'

lemma evalMove_pos_and_lt {m : Move} {t h h' : ℝ} (ht : 0 ≤ t)
    (heval : evalMove m t h = some h') :
    0 < h' ∧ h' < h := by
  unfold evalMove at heval
  split_ifs at heval with hh
  cases m <;> dsimp only at heval
  · split_ifs at heval with hr
    simp only [Option.some.injEq] at heval; subst heval
    exact ⟨lt_of_not_ge hr, (realRem_bounds (by norm_num) (lt_of_not_ge hh)).2⟩
  · split_ifs at heval with hr
    simp only [Option.some.injEq] at heval; subst heval
    exact ⟨lt_of_not_ge hr, (realRem_bounds ht (lt_of_not_ge hh)).2⟩
  · split_ifs at heval with hu hr
    simp only [Option.some.injEq] at heval; subst heval
    have hu_lt := (realRem_bounds (x := 1) (by norm_num) (lt_of_not_ge hh)).2
    have hr_lt := (realRem_bounds (lt_of_not_ge hh).le (lt_of_not_ge hu)).2
    exact ⟨lt_of_not_ge hr, lt_trans hr_lt hu_lt⟩
  · split_ifs at heval with hv hr
    simp only [Option.some.injEq] at heval; subst heval
    have hv_lt := (realRem_bounds ht (lt_of_not_ge hh)).2
    have hr_lt := (realRem_bounds (lt_of_not_ge hh).le (lt_of_not_ge hv)).2
    exact ⟨lt_of_not_ge hr, lt_trans hr_lt hv_lt⟩
  · split_ifs at heval with hu hr
    simp only [Option.some.injEq] at heval; subst heval
    have hu_lt := (realRem_bounds (x := 1) (by norm_num) (lt_of_not_ge hh)).2
    have hv_nn := (realRem_bounds ht (lt_of_not_ge hh)).1
    have hr_lt := (realRem_bounds hv_nn (lt_of_not_ge hu)).2
    exact ⟨lt_of_not_ge hr, lt_trans hr_lt hu_lt⟩
  · split_ifs at heval with hv hr
    simp only [Option.some.injEq] at heval; subst heval
    have hv_lt := (realRem_bounds ht (lt_of_not_ge hh)).2
    have hu_nn := (realRem_bounds (x := 1) (by norm_num) (lt_of_not_ge hh)).1
    have hr_lt := (realRem_bounds hu_nn (lt_of_not_ge hv)).2
    exact ⟨lt_of_not_ge hr, lt_trans hr_lt hv_lt⟩

/-- The safe input set `J* = [4/11, 3/7] ∪ [4/7, 3/4]`. -/
def Jstar : Set ℝ :=
  Set.Icc (4 / 11 : ℝ) (3 / 7) ∪ Set.Icc (4 / 7 : ℝ) (3 / 4)

/-- Admissible modulus after the first call.
`t ∈ J*`, `0 < h < t`, and `h ≤ realRem 1 t`. -/
def SafeModulus (t h : ℝ) : Prop :=
  t ∈ Jstar ∧ 0 < h ∧ h < t ∧ h ≤ realRem 1 t

lemma mem_Jstar_bounds {t : ℝ} (ht : t ∈ Jstar) : (4 / 11 : ℝ) ≤ t ∧ t ≤ 3 / 4 := by
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

lemma mem_Jstar_Ioo {t : ℝ} (ht : t ∈ Jstar) : t ∈ Set.Ioo (0 : ℝ) 1 := by
  have ⟨h1, h2⟩ := mem_Jstar_bounds ht
  exact ⟨by linarith, by linarith⟩

/-- On `J*`, `realRem 1 t ≤ 3/7` and
`|t - 1/p| ≥ 1/33` for every integer `p ≥ 1`. -/
lemma realRem_one_on_Jstar {t : ℝ} (ht : t ∈ Jstar) :
    ((4 / 11 : ℝ) ≤ t ∧ t ≤ 3 / 7 ∧ realRem 1 t = 1 - 2 * t) ∨
    ((4 / 7 : ℝ) ≤ t ∧ t ≤ 3 / 4 ∧ realRem 1 t = 1 - t) := by
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨h1, h2, ?_⟩
    have h := realRem_eq_of_quot (x := 1) (y := t) (q := 2) (by linarith) (by norm_num; linarith) (by norm_num; linarith)
    simpa using h
  · right
    refine ⟨h1, h2, ?_⟩
    have h := realRem_eq_of_quot (x := 1) (y := t) (q := 1) (by linarith) (by norm_num; linarith) (by norm_num; linarith)
    simpa using h

lemma safe_h_le_three_sevenths {t h : ℝ} (hs : SafeModulus t h) : h ≤ 3 / 7 := by
  rcases realRem_one_on_Jstar hs.1 with ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩
  · linarith [hs.2.2.2]
  · linarith [hs.2.2.2]

lemma dist_Jstar_inv_nat {t : ℝ} (ht : t ∈ Jstar) {p : ℕ} (hp : 1 ≤ p) :
    (1 / 33 : ℝ) ≤ |t - 1 / (p : ℝ)| := by
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hp1 : p = 1
    · subst hp1; rw [abs_of_nonpos (by norm_num; linarith)]; norm_num; linarith
    · by_cases hp2 : p = 2
      · subst hp2; rw [abs_of_nonpos (by norm_num; linarith)]; norm_num; linarith
      · by_cases hp3 : p = 3
        · subst hp3; rw [abs_of_nonneg (by norm_num; linarith)]; norm_num; linarith
        · have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 4 ≤ p)
          have hinv : 1 / (p : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hp4
          rw [abs_of_nonneg (by linarith)]; linarith
  · by_cases hp1 : p = 1
    · subst hp1; rw [abs_of_nonpos (by norm_num; linarith)]; norm_num; linarith
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
      have hinv : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      rw [abs_of_nonneg (by linarith)]; linarith

/-- Every positive move from a safe modulus produces a strictly smaller safe modulus. -/
lemma evalMove_safe {m : Move} {t h h' : ℝ} (hs : SafeModulus t h)
    (heval : evalMove m t h = some h') :
    SafeModulus t h' ∧ h' < h := by
  have ht0 : 0 ≤ t := (mem_Jstar_Ioo hs.1).1.le
  have ⟨hpos, hlt⟩ := evalMove_pos_and_lt ht0 heval
  exact ⟨⟨hs.1, hpos, lt_trans hlt hs.2.2.1, le_trans hlt.le hs.2.2.2⟩, hlt⟩

/-- Starting from `h = t` (`t ∈ J*`), only `A` and `C` can return `some h'`, and the result is
safe. -/
lemma evalMove_from_t_only_AC {m : Move} {t h' : ℝ} (ht : t ∈ Jstar)
    (heval : evalMove m t t = some h') :
    (m = .A ∨ m = .C) ∧ SafeModulus t h' := by
  have htpos : 0 < t := (mem_Jstar_Ioo ht).1
  have hrem_t : realRem t t = 0 := realRem_self htpos
  cases m with
  | A =>
    unfold evalMove at heval
    have hnot : ¬ t ≤ 0 := not_le.2 htpos
    simp only [hnot, ↓reduceIte] at heval
    split_ifs at heval with hr
    simp only [Option.some.injEq] at heval; subst heval
    have hlt := (realRem_bounds (x := 1) (by norm_num) htpos).2
    exact ⟨Or.inl rfl, ⟨ht, lt_of_not_ge hr, hlt, le_rfl⟩⟩
  | B =>
    unfold evalMove at heval
    simp [not_le.2 htpos, hrem_t] at heval
  | C =>
    unfold evalMove at heval
    have hnot : ¬ t ≤ 0 := not_le.2 htpos
    simp only [hnot, ↓reduceIte] at heval
    split_ifs at heval with hu hr
    simp only [Option.some.injEq] at heval; subst heval
    have hu_pos : 0 < realRem 1 t := lt_of_not_ge hu
    have hu_lt : realRem 1 t < t := (realRem_bounds (x := 1) (by norm_num) htpos).2
    have hr_lt : realRem t (realRem 1 t) < realRem 1 t := (realRem_bounds htpos.le hu_pos).2
    exact ⟨Or.inr rfl, ⟨ht, lt_of_not_ge hr, lt_trans hr_lt hu_lt, hr_lt.le⟩⟩
  | D =>
    unfold evalMove at heval
    simp [not_le.2 htpos, hrem_t] at heval
  | E =>
    unfold evalMove at heval
    have hnot : ¬ t ≤ 0 := not_le.2 htpos
    simp only [hnot, hrem_t, ↓reduceIte] at heval
    split_ifs at heval with hu hr
    · exfalso
      have h0 : realRem 0 (realRem 1 t) = 0 := by
        unfold realRem; simp
      rw [h0] at hr; exact hr le_rfl
  | F =>
    unfold evalMove at heval
    simp [not_le.2 htpos, hrem_t] at heval

/-! ## Elementary `ENNReal` Infinite Series Bounds (`p^(-3/2)`) -/

/-- Purely algebraic telescoping step: for `a > 0`,
`(a + 1)^(-3/2) ≤ 2 * (1 / √a - 1 / √(a + 1))`. -/
lemma rpow_neg_three_halves_step {a : ℝ} (ha : 0 < a) :
    1 / ((a + 1) * Real.sqrt (a + 1)) ≤ 2 * (1 / Real.sqrt a - 1 / Real.sqrt (a + 1)) := by
  have ha1 : 0 < a + 1 := by linarith
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsa1 : 0 < Real.sqrt (a + 1) := Real.sqrt_pos.2 ha1
  have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have hsqa1 : Real.sqrt (a + 1) * Real.sqrt (a + 1) = a + 1 := Real.mul_self_sqrt ha1.le
  have hle : Real.sqrt a ≤ Real.sqrt (a + 1) := Real.sqrt_le_sqrt (by linarith)
  have hdiff : (Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a) = 1 := by
    nlinarith
  have h1 : 1 / Real.sqrt a - 1 / Real.sqrt (a + 1) =
      (Real.sqrt (a + 1) - Real.sqrt a) / (Real.sqrt a * Real.sqrt (a + 1)) := by
    field_simp
  rw [h1]
  rw [div_le_iff₀ (by positivity)]
  have hrew : 2 * ((Real.sqrt (a + 1) - Real.sqrt a) / (Real.sqrt a * Real.sqrt (a + 1))) *
      ((a + 1) * Real.sqrt (a + 1)) =
      (2 * (Real.sqrt (a + 1) - Real.sqrt a) * ((a + 1) * Real.sqrt (a + 1))) /
        (Real.sqrt a * Real.sqrt (a + 1)) := by ring
  rw [hrew, le_div_iff₀ (by positivity), one_mul]
  have hsum_pos : 0 < Real.sqrt (a + 1) + Real.sqrt a := by positivity
  have hmul_le : (Real.sqrt a * Real.sqrt (a + 1)) * (Real.sqrt (a + 1) + Real.sqrt a) ≤
      2 * ((a + 1) * Real.sqrt (a + 1)) := by
    have : Real.sqrt a * (Real.sqrt (a + 1) + Real.sqrt a) ≤ 2 * (a + 1) := by nlinarith
    nlinarith
  have hrhs : (2 * (Real.sqrt (a + 1) - Real.sqrt a) * ((a + 1) * Real.sqrt (a + 1))) *
      (Real.sqrt (a + 1) + Real.sqrt a) = 2 * ((a + 1) * Real.sqrt (a + 1)) := by
    calc _ = 2 * ((Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a)) *
             ((a + 1) * Real.sqrt (a + 1)) := by ring
      _ = 2 * 1 * ((a + 1) * Real.sqrt (a + 1)) := by rw [hdiff]
      _ = 2 * ((a + 1) * Real.sqrt (a + 1)) := by ring
  nlinarith

/-- Tail sum in `ℝ≥0∞`: for `r₀ > 0`,
`∑' j : ℕ, ofReal (1 / ((r₀ + j) * √(r₀ + j))) ≤ ofReal (1 / (r₀ * √r₀) + 2 / √r₀)`. -/
lemma tsum_shift_inv_three_halves_le {r₀ : ℝ} (hr₀ : 0 < r₀) :
    (∑' j : ℕ, ENNReal.ofReal (1 / ((r₀ + j) * Real.sqrt (r₀ + j)))) ≤
      ENNReal.ofReal (1 / (r₀ * Real.sqrt r₀) + 2 / Real.sqrt r₀) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  -- Bound finite sum over s by finite sum over Finset.range (N + 1)
  let N := s.sup id
  have hsub : s ⊆ Finset.range (N + 1) := fun j hj =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  refine le_trans (Finset.sum_le_sum_of_subset hsub) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  -- Prove by induction on N that ∑ j ∈ range (N + 1), ... ≤ 1/(r0√r0) + 2*(1/√r0 - 1/√(r0 + N))
  suffices h : ∀ M : ℕ,
      ∑ j ∈ Finset.range (M + 1), 1 / ((r₀ + (j : ℝ)) * Real.sqrt (r₀ + (j : ℝ))) ≤
        1 / (r₀ * Real.sqrt r₀) + 2 * (1 / Real.sqrt r₀ - 1 / Real.sqrt (r₀ + (M : ℝ))) by
    have hnn : 0 ≤ 1 / Real.sqrt (r₀ + (N : ℝ)) := by positivity
    exact (h N).trans (by rw [show 2 / Real.sqrt r₀ = 2 * (1 / Real.sqrt r₀) by ring]; linarith)
  intro M
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm : 0 < r₀ + (m : ℝ) := by positivity
    have hstep := rpow_neg_three_halves_step hm
    have hcast : r₀ + ((m + 1 : ℕ) : ℝ) = (r₀ + (m : ℝ)) + 1 := by push_cast; ring
    rw [hcast]
    linarith

/-- Standard `p^(-3/2)` sum: `∑' n : ℕ, ofReal (1 / ((n + 1) * √(n + 1))) ≤ 3`. -/
lemma tsum_nat_inv_three_halves_le_three :
    (∑' n : ℕ, ENNReal.ofReal (1 / (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)))) ≤ 3 := by
  have h := tsum_shift_inv_three_halves_le (r₀ := 1) (by norm_num)
  have heq : (∑' n : ℕ, ENNReal.ofReal (1 / (((n + 1 : ℕ) : ℝ) * Real.sqrt ((n + 1 : ℕ) : ℝ)))) =
      (∑' j : ℕ, ENNReal.ofReal (1 / ((1 + (j : ℝ)) * Real.sqrt (1 + (j : ℝ))))) := by
    congr 1; funext n; push_cast; ring_nf
  rw [heq]
  calc _ ≤ ENNReal.ofReal (1 / (1 * Real.sqrt 1) + 2 / Real.sqrt 1) := h
    _ = 3 := by norm_num

/-! ## Proper Inverse Cells and Capacity Measure Bound -/

/-- A proper inverse cell `t = α + β * h`, `0 < h < L`, where `α = P / Q`, `β = ε / Q`,
`Q ≥ 1`, `ε ∈ {+1, -1}`, and `0 < h < α + β * h < 1` on all of `(0, L)`. -/
structure ProperCell where
  P : ℤ
  Q : ℕ
  hQ : 1 ≤ Q
  eps : ℤ
  heps : eps = 1 ∨ eps = -1
  L : ℝ
  hLpos : 0 < L
  hproper : ∀ h : ℝ, 0 < h → h < L →
    h < (P : ℝ) / (Q : ℝ) + ((eps : ℝ) / (Q : ℝ)) * h ∧
    (P : ℝ) / (Q : ℝ) + ((eps : ℝ) / (Q : ℝ)) * h < 1

noncomputable def ProperCell.α (C : ProperCell) : ℝ := (C.P : ℝ) / (C.Q : ℝ)
noncomputable def ProperCell.β (C : ProperCell) : ℝ := (C.eps : ℝ) / (C.Q : ℝ)
noncomputable def ProperCell.cap (C : ProperCell) : ℝ := |C.β| * Real.sqrt C.L

def ProperCell.contains (C : ProperCell) (t h : ℝ) : Prop :=
  0 < h ∧ h ≤ C.L ∧ t = C.α + C.β * h

lemma ProperCell.Q_pos (C : ProperCell) : (0 : ℝ) < (C.Q : ℝ) := by
  have := C.hQ
  exact_mod_cast (by omega : 0 < C.Q)

lemma ProperCell.abs_eps (C : ProperCell) : |(C.eps : ℝ)| = 1 := by
  rcases C.heps with h | h <;> simp [h]

lemma ProperCell.abs_beta (C : ProperCell) : |C.β| = 1 / (C.Q : ℝ) := by
  unfold ProperCell.β
  rw [abs_div, C.abs_eps, abs_of_pos C.Q_pos]

lemma ProperCell.cap_nonneg (C : ProperCell) : 0 ≤ C.cap := by
  unfold ProperCell.cap; positivity

/-- Elementary properties of a `ProperCell`. -/
lemma ProperCell.props (C : ProperCell) :
    0 < C.α ∧ C.α ≤ 1 ∧ (-1 : ℝ) ≤ C.β ∧ C.β ≤ 1 / 2 ∧ C.L ≤ 1 ∧
    (1 - C.β) * C.L ≤ C.α ∧ (0 < C.β → C.α ≤ 1 - C.β) := by
  have hQpos : (0 : ℝ) < C.Q := C.Q_pos
  -- Endpoint limits at h → 0⁺ and h → L⁻ via a single sequence / direct epsilon argument
  have hlim_zero_ge : 0 ≤ C.α := by
    by_contra hlt
    push Not at hlt
    -- Choose h = min (C.L / 2) ((-C.α) / (1 + |C.β|)) > 0
    let h0 := min (C.L / 2) ((-C.α) / (2 * (1 + |C.β|)))
    have hh0_pos : 0 < h0 := lt_min (by linarith [C.hLpos]) (div_pos (by linarith) (by positivity))
    have hh0_lt : h0 < C.L := lt_of_le_of_lt (min_le_left _ _) (by linarith [C.hLpos])
    have hh0_le : h0 ≤ (-C.α) / (2 * (1 + |C.β|)) := min_le_right _ _
    have hprop := (C.hproper h0 hh0_pos hh0_lt).1
    have hbh : C.β * h0 ≤ |C.β| * h0 := mul_le_mul_of_nonneg_right (le_abs_self _) hh0_pos.le
    have hmul : (1 + |C.β|) * h0 ≤ (-C.α) / 2 := by
      have hden : (0 : ℝ) < 2 * (1 + |C.β|) := by positivity
      have := (le_div_iff₀ hden).1 hh0_le
      linarith
    have hCα : (C.P : ℝ) / (C.Q : ℝ) = C.α := rfl
    have hCβ : (C.eps : ℝ) / (C.Q : ℝ) = C.β := rfl
    rw [hCα, hCβ] at hprop
    linarith
  have hlim_zero_le : C.α ≤ 1 := by
    by_contra hgt
    push Not at hgt
    let h0 := min (C.L / 2) ((C.α - 1) / (2 * (1 + |C.β|)))
    have hh0_pos : 0 < h0 := lt_min (by linarith [C.hLpos]) (div_pos (by linarith) (by positivity))
    have hh0_lt : h0 < C.L := lt_of_le_of_lt (min_le_left _ _) (by linarith [C.hLpos])
    have hh0_le : h0 ≤ (C.α - 1) / (2 * (1 + |C.β|)) := min_le_right _ _
    have hprop := (C.hproper h0 hh0_pos hh0_lt).2
    have hbh : -(|C.β| * h0) ≤ C.β * h0 := by
      have := neg_abs_le C.β
      nlinarith
    have hmul : (1 + |C.β|) * h0 ≤ (C.α - 1) / 2 := by
      have hden : (0 : ℝ) < 2 * (1 + |C.β|) := by positivity
      have := (le_div_iff₀ hden).1 hh0_le
      linarith
    have hCα : (C.P : ℝ) / (C.Q : ℝ) = C.α := rfl
    have hCβ : (C.eps : ℝ) / (C.Q : ℝ) = C.β := rfl
    rw [hCα, hCβ] at hprop
    linarith
  have hlim_L : (1 - C.β) * C.L ≤ C.α := by
    by_contra hgt
    push Not at hgt
    -- At h = C.L - δ with small δ > 0, h ≥ C.α + C.β * h
    have h1b : 0 < 1 - C.β := by
      -- Since C.β ≤ 1 (in fact |C.β| = 1/Q ≤ 1), wait: could C.β = 1?
      -- If C.β = 1, then (1 - 1)*L = 0 ≤ C.α, contradicting hgt.
      have hble1 : C.β ≤ 1 := by
        have := le_abs_self C.β
        rw [C.abs_beta] at this
        have hQ1 : (1 : ℝ) ≤ (C.Q : ℝ) := by exact_mod_cast C.hQ
        have hinv : 1 / (C.Q : ℝ) ≤ 1 := div_le_one_of_le₀ hQ1 hQpos.le
        linarith
      rcases eq_or_lt_of_le hble1 with hbeq | hblt
      · rw [hbeq, sub_self, zero_mul] at hgt; linarith
      · linarith
    let δ := min (C.L / 2) (((1 - C.β) * C.L - C.α) / (2 * (1 - C.β)))
    have hδ_pos : 0 < δ := lt_min (by linarith [C.hLpos]) (div_pos (by linarith) (by linarith))
    have hδ_le1 : δ ≤ C.L / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ ((1 - C.β) * C.L - C.α) / (2 * (1 - C.β)) := min_le_right _ _
    have hprop := (C.hproper (C.L - δ) (by linarith [C.hLpos]) (by linarith)).1
    have hmul : (1 - C.β) * δ ≤ ((1 - C.β) * C.L - C.α) / 2 := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (1 - C.β))).1 hδ_le2
      linarith
    have hCα : (C.P : ℝ) / (C.Q : ℝ) = C.α := rfl
    have hCβ : (C.eps : ℝ) / (C.Q : ℝ) = C.β := rfl
    rw [hCα, hCβ] at hprop
    linarith
  have hβ_ge : (-1 : ℝ) ≤ C.β := by
    have := neg_abs_le C.β
    rw [C.abs_beta] at this
    have hQ1 : (1 : ℝ) ≤ (C.Q : ℝ) := by exact_mod_cast C.hQ
    have hinv : 1 / (C.Q : ℝ) ≤ 1 := div_le_one_of_le₀ hQ1 hQpos.le
    linarith
  have hβ_not_one : C.β ≠ 1 := by
    intro hbeq
    have hQ1 : C.Q = 1 ∧ C.eps = 1 := by
      unfold ProperCell.β at hbeq
      have h1 : (C.eps : ℝ) = (C.Q : ℝ) := (div_eq_one_iff_eq hQpos.ne').1 hbeq
      rcases C.heps with h | h
      · rw [h] at h1; exact ⟨by exact_mod_cast h1.symm, h⟩
      · rw [h] at h1; norm_num at h1; linarith
    have hP_pos : 0 < C.P := by
      have hmid := (C.hproper (C.L / 2) (by linarith [C.hLpos]) (by linarith [C.hLpos])).1
      rw [hQ1.1, hQ1.2] at hmid
      simp at hmid
      exact_mod_cast hmid
    have hmid2 := (C.hproper (C.L / 2) (by linarith [C.hLpos]) (by linarith [C.hLpos])).2
    rw [hQ1.1, hQ1.2] at hmid2
    simp at hmid2
    have hP1 : (1 : ℝ) ≤ (C.P : ℝ) := by exact_mod_cast hP_pos
    linarith [C.hLpos]
  have hβ_le_half : C.β ≤ 1 / 2 := by
    rcases C.heps with he | he
    · have hQ2 : 2 ≤ C.Q := by
        have hQ1le := C.hQ
        by_contra hlt
        have hQ1 : C.Q = 1 := by omega
        apply hβ_not_one
        unfold ProperCell.β; rw [he, hQ1]; norm_num
      unfold ProperCell.β; rw [he]
      have hQ2R : (2 : ℝ) ≤ (C.Q : ℝ) := by exact_mod_cast hQ2
      have : (1 : ℝ) / (C.Q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hQ2R
      simpa using this
    · unfold ProperCell.β; rw [he]
      have : (-1 : ℝ) / (C.Q : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hQpos
      linarith
  have hα_pos : 0 < C.α := by
    have : (1 - C.β) * C.L > 0 := mul_pos (by linarith) C.hLpos
    linarith
  have hL_le_one : C.L ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hprop := C.hproper 1 (by norm_num) hgt
    linarith
  have hα_sub_β : 0 < C.β → C.α ≤ 1 - C.β := by
    intro hβpos
    have he1 : C.eps = 1 := by
      rcases C.heps with h | h
      · exact h
      · unfold ProperCell.β at hβpos; rw [h] at hβpos
        have : (-1 : ℝ) / (C.Q : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hQpos
        linarith
    -- Since α + β * (L/2) < 1 and β > 0, α < 1, so P < Q, hence P ≤ Q - 1, so α ≤ 1 - 1/Q = 1 - β!
    have hmid := (C.hproper (C.L / 2) (by linarith [C.hLpos]) (by linarith [C.hLpos])).2
    have hCα : (C.P : ℝ) / (C.Q : ℝ) = C.α := rfl
    have hCβ : (C.eps : ℝ) / (C.Q : ℝ) = C.β := rfl
    rw [hCα, hCβ] at hmid
    have hαlt1 : C.α < 1 := by nlinarith [C.hLpos]
    have hPltQ : C.P < (C.Q : ℤ) := by
      have : (C.P : ℝ) < (C.Q : ℝ) := (div_lt_one hQpos).1 hαlt1
      exact_mod_cast this
    have hPle : C.P ≤ (C.Q : ℤ) - 1 := by omega
    unfold ProperCell.α ProperCell.β
    rw [he1]
    have hPleR : (C.P : ℝ) ≤ (C.Q : ℝ) - 1 := by exact_mod_cast hPle
    rw [div_le_iff₀ hQpos]
    have hcalc : (1 - ((1 : ℤ) : ℝ) / (C.Q : ℝ)) * (C.Q : ℝ) = (C.Q : ℝ) - 1 := by
      push_cast; field_simp [hQpos.ne']
    rw [hcalc]
    exact hPleR
  exact ⟨hα_pos, hlim_zero_le, hβ_ge, hβ_le_half, hL_le_one, hlim_L, hα_sub_β⟩

/-- **Core Measure Bound on a ProperCell:**
The Lebesgue measure of `{t | ∃ h, C.contains t h ∧ h < δ}` is at most `C.cap * √δ`. -/
theorem ProperCell.measure_small (C : ProperCell) {δ : ℝ} (hδ : 0 < δ) :
    volume {t : ℝ | ∃ h, C.contains t h ∧ h < δ} ≤ ENNReal.ofReal (C.cap * Real.sqrt δ) := by
  have hsub : {t : ℝ | ∃ h, C.contains t h ∧ h < δ} ⊆
      (fun h : ℝ => C.α + C.β * h) '' Set.Ioc 0 (min C.L δ) := by
    rintro t ⟨h, ⟨hh0, hhL, rfl⟩, hhδ⟩
    exact ⟨h, ⟨hh0, le_min hhL hhδ.le⟩, rfl⟩
  refine le_trans (measure_mono hsub) ?_
  -- Exact interval image by sign of C.β to keep exact factor 1 (not 2).
  have hexact : volume ((fun h : ℝ => C.α + C.β * h) '' Set.Ioc 0 (min C.L δ)) ≤
      ENNReal.ofReal (|C.β| * min C.L δ) := by
    by_cases hβ : 0 ≤ C.β
    · have hsub1 : (fun h : ℝ => C.α + C.β * h) '' Set.Ioc 0 (min C.L δ) ⊆
          Set.Icc C.α (C.α + C.β * min C.L δ) := by
        rintro t ⟨h, ⟨hh0, hhM⟩, rfl⟩
        exact ⟨by nlinarith, by nlinarith⟩
      refine le_trans (measure_mono hsub1) ?_
      rw [Real.volume_Icc, abs_of_nonneg hβ]
      simp
    · push Not at hβ
      have hsub2 : (fun h : ℝ => C.α + C.β * h) '' Set.Ioc 0 (min C.L δ) ⊆
          Set.Icc (C.α + C.β * min C.L δ) C.α := by
        rintro t ⟨h, ⟨hh0, hhM⟩, rfl⟩
        exact ⟨by nlinarith, by nlinarith⟩
      refine le_trans (measure_mono hsub2) ?_
      rw [Real.volume_Icc, abs_of_neg hβ]
      ring_nf
      exact le_rfl
  refine le_trans hexact (ENNReal.ofReal_le_ofReal ?_)
  unfold ProperCell.cap
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  -- min L δ ≤ √L * √δ
  rcases le_total C.L δ with hle | hle
  · rw [min_eq_left hle]
    calc C.L = Real.sqrt C.L * Real.sqrt C.L := (Real.mul_self_sqrt C.hLpos.le).symm
      _ ≤ Real.sqrt C.L * Real.sqrt δ :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)
  · rw [min_eq_right hle]
    calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ.le).symm
      _ ≤ Real.sqrt C.L * Real.sqrt δ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)

/-! ## Safe Reachability Lemmas -/

/-- If a `ProperCell` contains at least one safe pair `(t, h)`, then `α ≥ 1/3`,
and either `α ≤ 7/8` or `(P, Q, eps) = (1, 1, -1)` (i.e., `h = 1 - t` identically). -/
lemma safe_cell_alpha_bounds {C : ProperCell} {t h : ℝ}
    (hs : SafeModulus t h) (hc : C.contains t h) :
    (1 / 3 : ℝ) ≤ C.α ∧ (C.α ≤ 7 / 8 ∨ (C.P = 1 ∧ C.Q = 1 ∧ C.eps = -1)) := by
  have hQpos : (0 : ℝ) < C.Q := C.Q_pos
  have hprops := C.props
  have hα_pos := hprops.1
  have hα_le1 := hprops.2.1
  have hβ_le := hprops.2.2.2.1
  have ht_eq : t = C.α + C.β * h := hc.2.2
  have hrem := realRem_one_on_Jstar hs.1
  constructor
  · -- Prove α ≥ 1/3
    rcases C.heps with he1 | heneg
    · -- β = 1/Q > 0 => h = Q*t - P
      have hQt : h = (C.Q : ℝ) * t - (C.P : ℝ) := by
        unfold ProperCell.α ProperCell.β at ht_eq
        rw [he1] at ht_eq
        push_cast at ht_eq
        field_simp [hQpos.ne'] at ht_eq ⊢
        linarith
      rcases hrem with ⟨ht1, ht2, hreq⟩ | ⟨ht1, ht2, hreq⟩
      · -- d = 2, 1/3 < 4/11 ≤ t ≤ 3/7, h ≤ 1 - 2t => (Q + 2)t ≤ P + 1 => (Q + 2) < 3(P + 1)
        have hle : ((C.Q : ℝ) + 2) * t ≤ (C.P : ℝ) + 1 := by linarith [hs.2.2.2]
        have hlt : ((C.Q : ℝ) + 2) < 3 * ((C.P : ℝ) + 1) := by nlinarith
        have hZ : (C.Q : ℤ) + 2 < 3 * (C.P + 1) := by exact_mod_cast hlt
        have hZ2 : (C.Q : ℤ) ≤ 3 * C.P := by omega
        have hR : (C.Q : ℝ) ≤ 3 * (C.P : ℝ) := by exact_mod_cast hZ2
        unfold ProperCell.α
        rw [le_div_iff₀ hQpos]; linarith
      · -- d = 1, 1/2 < 4/7 ≤ t ≤ 3/4, h ≤ 1 - t => (Q + 1)t ≤ P + 1 => Q + 1 < 2(P + 1) => Q ≤ 2P ≤ 3P
        have hle : ((C.Q : ℝ) + 1) * t ≤ (C.P : ℝ) + 1 := by linarith [hs.2.2.2]
        have hlt : ((C.Q : ℝ) + 1) < 2 * ((C.P : ℝ) + 1) := by nlinarith
        have hZ : (C.Q : ℤ) + 1 < 2 * (C.P + 1) := by exact_mod_cast hlt
        have hZ2 : (C.Q : ℤ) ≤ 2 * C.P := by omega
        have hPnn : 0 ≤ C.P := by
          have : (0 : ℝ) < (C.P : ℝ) := (div_pos_iff_of_pos_right hQpos).1 hα_pos
          exact_mod_cast this.le
        have hZ3 : (C.Q : ℤ) ≤ 3 * C.P := by omega
        have hR : (C.Q : ℝ) ≤ 3 * (C.P : ℝ) := by exact_mod_cast hZ3
        unfold ProperCell.α
        rw [le_div_iff₀ hQpos]; linarith
    · -- β = -1/Q < 0 => α = t + h/Q > t ≥ 4/11 > 1/3
      have hβneg : C.β < 0 := by
        unfold ProperCell.β; rw [heneg]
        exact div_neg_of_neg_of_pos (by norm_num) hQpos
      have ht_lo := (mem_Jstar_bounds hs.1).1
      nlinarith [hs.2.1]
  · -- Prove α ≤ 7/8 or (P, Q, eps) = (1, 1, -1)
    rcases C.heps with he1 | heneg
    · left
      have hβpos : 0 < C.β := by
        unfold ProperCell.β; rw [he1]; exact div_pos (by norm_num) hQpos
      have ht_hi := (mem_Jstar_bounds hs.1).2
      nlinarith [hs.2.1]
    · by_cases hQ2 : 2 ≤ C.Q
      · left
        have hQ2R : (2 : ℝ) ≤ (C.Q : ℝ) := by exact_mod_cast hQ2
        have hαeq : C.α = t + h / (C.Q : ℝ) := by
          unfold ProperCell.β at ht_eq; rw [heneg] at ht_eq
          have : (-1 : ℝ) / (C.Q : ℝ) * h = -(h / (C.Q : ℝ)) := by ring
          linarith
        have h1mt : h ≤ 1 - t := by
          rcases hrem with ⟨ht1, ht2, hreq⟩ | ⟨ht1, ht2, hreq⟩ <;> linarith [hs.2.2.2]
        have hdiv : h / (C.Q : ℝ) ≤ (1 - t) / 2 := by
          calc h / (C.Q : ℝ) ≤ h / 2 := div_le_div_of_nonneg_left hs.2.1.le (by norm_num) hQ2R
            _ ≤ (1 - t) / 2 := div_le_div_of_nonneg_right h1mt (by norm_num)
        have ht_hi := (mem_Jstar_bounds hs.1).2
        linarith
      · right
        have hQ1 : C.Q = 1 := by have := C.hQ; omega
        have hP1 : C.P = 1 := by
          unfold ProperCell.α at hα_pos hα_le1
          rw [hQ1] at hα_pos hα_le1
          simp at hα_pos hα_le1
          have h1 : 0 < C.P := by exact_mod_cast hα_pos
          have h2 : C.P ≤ 1 := by exact_mod_cast hα_le1
          omega
        exact ⟨hP1, hQ1, heneg⟩

/-- If a `ProperCell` has a nonempty safe domain and `1 - p * α ≠ 0` (`p ≥ 1`), then
`|1 - p * α| ≥ p / 84`. -/
lemma safe_cell_gap_F {C : ProperCell} {t h : ℝ} {p : ℕ}
    (hs : SafeModulus t h) (hc : C.contains t h) (hp : 1 ≤ p)
    (hne : 1 - (p : ℝ) * C.α ≠ 0) :
    (p : ℝ) / 84 ≤ |1 - (p : ℝ) * C.α| := by
  have hQpos : (0 : ℝ) < C.Q := C.Q_pos
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hα3 := (safe_cell_alpha_bounds hs hc).1
  by_cases hp4 : 4 ≤ p
  · have hp4R : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
    have hge : (p : ℝ) / 12 ≤ (p : ℝ) * C.α - 1 := by nlinarith
    have habs : (p : ℝ) * C.α - 1 ≤ |1 - (p : ℝ) * C.α| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · -- p ≤ 3
    have hp3R : (p : ℝ) ≤ 3 := by exact_mod_cast (by omega : p ≤ 3)
    by_cases hQ29 : 29 ≤ C.Q
    · -- |t - α| = h / Q ≤ (3/7) / 29 < 1/66, and |t - 1/p| ≥ 1/33 => |α - 1/p| ≥ 1/66 => |1 - pα| ≥ p/66
      have hQ29R : (29 : ℝ) ≤ (C.Q : ℝ) := by exact_mod_cast hQ29
      have hh37 := safe_h_le_three_sevenths hs
      have hdist_tα : |t - C.α| ≤ 1 / 66 := by
        have heq : t - C.α = C.β * h := by linarith [hc.2.2]
        rw [heq, abs_mul, C.abs_beta, abs_of_pos hs.2.1]
        have hh_nn : 0 ≤ h := hs.2.1.le
        have h1 : 1 / (C.Q : ℝ) * h ≤ 1 / 29 * (3 / 7) := by
          gcongr
        linarith
      have hdist_tp := dist_Jstar_inv_nat hs.1 hp
      have htri : |t - 1 / (p : ℝ)| ≤ |t - C.α| + |C.α - 1 / (p : ℝ)| := by
        have : t - 1 / (p : ℝ) = (t - C.α) + (C.α - 1 / (p : ℝ)) := by ring
        rw [this]; exact abs_add_le _ _
      have hdist_αp : (1 / 66 : ℝ) ≤ |C.α - 1 / (p : ℝ)| := by linarith
      have hmul : (p : ℝ) * |C.α - 1 / (p : ℝ)| = |1 - (p : ℝ) * C.α| := by
        have hppos : (0 : ℝ) < (p : ℝ) := by linarith
        rw [← abs_of_pos hppos, ← abs_mul, abs_sub_comm]
        congr 1
        rw [abs_of_pos hppos]
        field_simp [hppos.ne']
      nlinarith
    · -- Q ≤ 28 and p ≤ 3: nonzero integer Q - p * P gives |1 - p * α| ≥ 1/Q ≥ 1/28 ≥ p/84
      have hQ28R : (C.Q : ℝ) ≤ 28 := by exact_mod_cast (by omega : C.Q ≤ 28)
      have hZ_ne : (C.Q : ℤ) - (p : ℤ) * C.P ≠ 0 := by
        intro h0
        apply hne
        unfold ProperCell.α
        have h0R : (C.Q : ℝ) - (p : ℝ) * (C.P : ℝ) = 0 := by exact_mod_cast h0
        field_simp [hQpos.ne']
        linarith
      have hZ_ge1 : (1 : ℝ) ≤ |((C.Q : ℤ) - (p : ℤ) * C.P : ℝ)| := by
        have h1 : 1 ≤ ((C.Q : ℤ) - (p : ℤ) * C.P).natAbs := Int.natAbs_pos.2 hZ_ne
        have h2 : (1 : ℝ) ≤ (((C.Q : ℤ) - (p : ℤ) * C.P).natAbs : ℝ) := by exact_mod_cast h1
        simpa [Int.cast_abs] using h2
      have hrew : |1 - (p : ℝ) * C.α| = |((C.Q : ℤ) - (p : ℤ) * C.P : ℝ)| / (C.Q : ℝ) := by
        unfold ProperCell.α
        rw [← abs_of_pos hQpos, ← abs_div]
        congr 1
        rw [abs_of_pos hQpos]
        push_cast; field_simp [hQpos.ne']
      rw [hrew]
      have h1 : (1 : ℝ) / 28 ≤ 1 / (C.Q : ℝ) := one_div_le_one_div_of_le hQpos hQ28R
      have h2 : 1 / (C.Q : ℝ) ≤ |((C.Q : ℤ) - (p : ℤ) * C.P : ℝ)| / (C.Q : ℝ) :=
        div_le_div_of_nonneg_right hZ_ge1 hQpos.le
      linarith

/-! ## `CellCover` Abstraction, General Properness, and Moves A, B, C, D -/

/-- A countable cover of `(t, h)` pairs by `ProperCell`s, indexed by `ℕ`. -/
structure CellCover where
  cells : ℕ → Option ProperCell

noncomputable def optCap : Option ProperCell → ℝ≥0∞
  | none => 0
  | some C => ENNReal.ofReal C.cap

noncomputable def CellCover.totalCap (cov : CellCover) : ℝ≥0∞ :=
  ∑' n : ℕ, optCap (cov.cells n)

def CellCover.covers (cov : CellCover) (t h : ℝ) : Prop :=
  ∃ n : ℕ, ∃ C : ProperCell, cov.cells n = some C ∧ C.contains t h

/-- Empty cover with zero capacity. -/
def CellCover.empty : CellCover := ⟨fun _ => none⟩

lemma CellCover.totalCap_empty : CellCover.empty.totalCap = 0 := by
  simp [CellCover.totalCap, CellCover.empty, optCap]

/-- Pack a `ℕ × ℕ`-indexed family into a `CellCover` via `Nat.unpair`. -/
def CellCover.ofProd (f : ℕ × ℕ → Option ProperCell) : CellCover :=
  ⟨fun n => f (Nat.unpair n)⟩

lemma CellCover.totalCap_ofProd (f : ℕ × ℕ → Option ProperCell) :
    (CellCover.ofProd f).totalCap = ∑' p : ℕ × ℕ, optCap (f p) := by
  unfold CellCover.totalCap CellCover.ofProd
  exact (Equiv.tsum_eq Nat.pairEquiv.symm (fun p => optCap (f p)))

lemma CellCover.covers_ofProd {f : ℕ × ℕ → Option ProperCell} {t h : ℝ} :
    (CellCover.ofProd f).covers t h ↔ ∃ p : ℕ × ℕ, ∃ C : ProperCell, f p = some C ∧ C.contains t h := by
  constructor
  · rintro ⟨n, C, heq, hc⟩
    exact ⟨Nat.unpair n, C, heq, hc⟩
  · rintro ⟨p, C, heq, hc⟩
    refine ⟨Nat.pair p.1 p.2, C, ?_, hc⟩
    simpa [CellCover.ofProd] using heq

/-- Binary union of two covers, interleaving indices `2*n` and `2*n + 1`. -/
def CellCover.union (cov₁ cov₂ : CellCover) : CellCover :=
  ⟨fun n => if n % 2 = 0 then cov₁.cells (n / 2) else cov₂.cells (n / 2)⟩

lemma CellCover.totalCap_union (cov₁ cov₂ : CellCover) :
    (cov₁.union cov₂).totalCap = cov₁.totalCap + cov₂.totalCap := by
  unfold CellCover.totalCap CellCover.union
  let e : Bool × ℕ ≃ ℕ :=
    { toFun := fun x => if x.1 then 2 * x.2 + 1 else 2 * x.2
      invFun := fun n => (decide (n % 2 = 1), n / 2)
      left_inv := fun x => by
        rcases x with ⟨b, k⟩
        cases b
        · simp
        · simp; omega
      right_inv := fun n => by
        dsimp only
        by_cases h : n % 2 = 1 <;> simp [h] <;> omega }
  rw [← Equiv.tsum_eq e, ENNReal.tsum_prod', tsum_bool]
  congr 1
  · refine tsum_congr fun k => ?_; simp [e]
  · refine tsum_congr fun k => ?_
    simp [e, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]

lemma CellCover.covers_union {cov₁ cov₂ : CellCover} {t h : ℝ} :
    (cov₁.union cov₂).covers t h ↔ cov₁.covers t h ∨ cov₂.covers t h := by
  constructor
  · rintro ⟨n, C, heq, hc⟩
    dsimp [CellCover.union] at heq
    split_ifs at heq with hpar
    · exact Or.inl ⟨n / 2, C, heq, hc⟩
    · exact Or.inr ⟨n / 2, C, heq, hc⟩
  · rintro (⟨n, C, heq, hc⟩ | ⟨n, C, heq, hc⟩)
    · refine ⟨2 * n, C, ?_, hc⟩; simp [CellCover.union, heq]
    · refine ⟨2 * n + 1, C, ?_, hc⟩
      simp [CellCover.union, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega, heq]

/-- Monadic bind (flatMap) of a cover through a cell-to-cover transition. -/
def CellCover.bind (cov : CellCover) (step : ProperCell → CellCover) : CellCover :=
  CellCover.ofProd fun p =>
    match cov.cells p.1 with
    | none => none
    | some C => (step C).cells p.2

lemma CellCover.totalCap_bind_le (cov : CellCover) (step : ProperCell → CellCover) (M : ℝ≥0∞)
    (hM : ∀ C : ProperCell, (step C).totalCap ≤ M * ENNReal.ofReal C.cap) :
    (cov.bind step).totalCap ≤ M * cov.totalCap := by
  unfold CellCover.bind
  rw [CellCover.totalCap_ofProd, ENNReal.tsum_prod']
  unfold CellCover.totalCap
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  cases h : cov.cells n with
  | none => simp [h, optCap]
  | some C =>
    simp only [h, optCap]
    exact hM C

lemma CellCover.covers_bind {cov : CellCover} {step : ProperCell → CellCover} {t h : ℝ}
    (hc : ∃ C : ProperCell, (∃ n, cov.cells n = some C) ∧ (step C).covers t h) :
    (cov.bind step).covers t h := by
  obtain ⟨C, ⟨n, hn⟩, ⟨m, C', hm, hC'⟩⟩ := hc
  unfold CellCover.bind
  rw [CellCover.covers_ofProd]
  exact ⟨(n, m), C', by simp [hn, hm], hC'⟩

/-- **Core Measure Bound on any `CellCover`:** -/
theorem CellCover.measure_small (cov : CellCover) {δ : ℝ} (hδ : 0 < δ) :
    volume {t : ℝ | ∃ h, cov.covers t h ∧ h < δ} ≤ cov.totalCap * ENNReal.ofReal (Real.sqrt δ) := by
  have hsub : {t : ℝ | ∃ h, cov.covers t h ∧ h < δ} ⊆
      ⋃ n : ℕ, {t : ℝ | ∃ C : ProperCell, cov.cells n = some C ∧ ∃ h, C.contains t h ∧ h < δ} := by
    rintro t ⟨h, ⟨n, C, hn, hC⟩, hhδ⟩
    exact Set.mem_iUnion.2 ⟨n, C, hn, h, hC, hhδ⟩
  refine le_trans (measure_mono hsub) ?_
  refine le_trans (measure_iUnion_le _) ?_
  unfold CellCover.totalCap
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun n => ?_
  cases h : cov.cells n with
  | none =>
    simp [optCap]
  | some C =>
    simp only [optCap, Option.some.injEq, exists_eq_left']
    rw [← ENNReal.ofReal_mul C.cap_nonneg]
    exact C.measure_small hδ

/-- **General Properness Constructor:**
Given integer parameters `(P', Q', eps')` with `Q' ≥ 1` and `eps' ∈ {+1, -1}`, and a nonempty
set `S ⊆ ℝ` bounded above by `B` such that every `z ∈ S` satisfies
`0 < z ∧ z < P'/Q' + (eps'/Q') * z < 1`, taking `L' = sSup S` yields a `ProperCell`
containing every `(P'/Q' + (eps'/Q')*z, z)` for `z ∈ S`, with `L' ≤ B`. -/
noncomputable def ProperCell.ofWitnessSet (P' : ℤ) (Q' : ℕ) (hQ' : 1 ≤ Q')
    (eps' : ℤ) (heps' : eps' = 1 ∨ eps' = -1)
    (S : Set ℝ) (hne : S.Nonempty) (B : ℝ) (hB : ∀ z ∈ S, z ≤ B)
    (hS : ∀ z ∈ S, 0 < z ∧ z < (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * z ∧
      (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * z < 1) :
    { C : ProperCell // C.P = P' ∧ C.Q = Q' ∧ C.eps = eps' ∧ C.L = sSup S ∧ C.L ≤ B ∧
        ∀ z ∈ S, C.contains ((P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * z) z } := by
  have hQpos : (0 : ℝ) < (Q' : ℝ) := by exact_mod_cast (by omega : 0 < Q')
  have hbdd : BddAbove S := ⟨B, hB⟩
  set α' : ℝ := (P' : ℝ) / (Q' : ℝ)
  set β' : ℝ := (eps' : ℝ) / (Q' : ℝ)
  set L' : ℝ := sSup S
  let z0 : ℝ := hne.some
  have hz0 : z0 ∈ S := hne.some_mem
  have ⟨hz0_pos, hz0_lt_t, hz0_t_lt1⟩ := hS z0 hz0
  have hL'_pos : 0 < L' := lt_of_lt_of_le hz0_pos (le_csSup hbdd hz0)
  have hL'_le_B : L' ≤ B := csSup_le hne hB
  -- Deduce α' > 0, α' ≤ 1, β' ≤ 1/2, (β' > 0 → α' ≤ 1 - β'), and L' ≤ α' / (1 - β')
  have hβ_le1 : β' ≤ 1 := by
    have hQ1 : (1 : ℝ) ≤ (Q' : ℝ) := by exact_mod_cast hQ'
    rcases heps' with h | h
    · dsimp [β']; rw [h]; push_cast; exact div_le_one_of_le₀ hQ1 hQpos.le
    · dsimp [β']; rw [h]; have : (-1 : ℝ) / (Q' : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hQpos; linarith
  have hα'_pos : 0 < α' := by
    rcases heps' with h | h
    · have : 0 < α' - (1 - β') * z0 := by linarith
      have : 0 ≤ (1 - β') * z0 := mul_nonneg (by linarith) hz0_pos.le
      linarith
    · have hβneg : β' < 0 := by dsimp [β']; rw [h]; exact div_neg_of_neg_of_pos (by norm_num) hQpos
      nlinarith
  have hβ_ne1 : β' ≠ 1 := by
    intro hbeq
    have hQ1 : Q' = 1 ∧ eps' = 1 := by
      dsimp [β'] at hbeq
      have h1 : (eps' : ℝ) = (Q' : ℝ) := (div_eq_one_iff_eq hQpos.ne').1 hbeq
      rcases heps' with h | h
      · rw [h] at h1; exact ⟨by exact_mod_cast h1.symm, h⟩
      · rw [h] at h1; norm_num at h1; linarith
    have hP_pos : (0 : ℝ) < (P' : ℝ) := by dsimp [α'] at hα'_pos; rw [hQ1.1] at hα'_pos; simpa using hα'_pos
    have hP0 : (0 : ℤ) < P' := by exact_mod_cast hP_pos
    have hP1 : (1 : ℤ) ≤ P' := by omega
    have hP1R : (1 : ℝ) ≤ (P' : ℝ) := by exact_mod_cast hP1
    dsimp [α', β'] at hz0_t_lt1
    rw [hQ1.1, hQ1.2] at hz0_t_lt1; simp at hz0_t_lt1; linarith
  have hβ_lt1 : β' < 1 := lt_of_le_of_ne hβ_le1 hβ_ne1
  have hα'_le1 : α' ≤ 1 := by
    rcases heps' with h | h
    · have hβpos : 0 < β' := by dsimp [β']; rw [h]; exact div_pos (by norm_num) hQpos
      nlinarith
    · -- eps' = -1: if P' ≥ Q' + 1 then α' + β' * z0 = (P' - z0)/Q' > 1 since z0 < 1.
      by_contra hgt
      push Not at hgt
      have hPgt : (Q' : ℤ) < P' := by
        have : (Q' : ℝ) < (P' : ℝ) := (one_lt_div hQpos).1 hgt
        exact_mod_cast this
      have hPge : (Q' : ℤ) + 1 ≤ P' := by omega
      have hPgeR : (Q' : ℝ) + 1 ≤ (P' : ℝ) := by exact_mod_cast hPge
      have hz0_lt1 : z0 < 1 := lt_trans hz0_lt_t hz0_t_lt1
      have hge1 : 1 ≤ α' + β' * z0 := by
        dsimp [α', β']; rw [h]
        rw [show (P' : ℝ) / (Q' : ℝ) + ((-1 : ℤ) : ℝ) / (Q' : ℝ) * z0 = ((P' : ℝ) - z0) / (Q' : ℝ) by push_cast; ring]
        rw [one_le_div hQpos]; linarith
      linarith
  have hα'_sub_β : 0 < β' → α' ≤ 1 - β' := by
    intro hβpos
    have he1 : eps' = 1 := by
      rcases heps' with h | h
      · exact h
      · dsimp [β'] at hβpos; rw [h] at hβpos
        have : (-1 : ℝ) / (Q' : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hQpos; linarith
    have hα_lt1 : α' < 1 := by nlinarith
    have hPlt : P' < (Q' : ℤ) := by
      have : (P' : ℝ) < (Q' : ℝ) := (div_lt_one hQpos).1 hα_lt1
      exact_mod_cast this
    have hPle : (P' : ℝ) ≤ (Q' : ℝ) - 1 := by exact_mod_cast (show P' ≤ (Q' : ℤ) - 1 by omega)
    dsimp [α', β']; rw [he1, div_le_iff₀ hQpos]
    have hcalc : (1 - ((1 : ℤ) : ℝ) / (Q' : ℝ)) * (Q' : ℝ) = (Q' : ℝ) - 1 := by
      push_cast; field_simp [hQpos.ne']
    rw [hcalc]; exact hPle
  have hL'_le_cap : (1 - β') * L' ≤ α' := by
    have h1b : 0 < 1 - β' := by linarith
    rw [mul_comm, ← le_div_iff₀ h1b]
    refine csSup_le hne fun z hz => ?_
    have ⟨_, hzt, _⟩ := hS z hz
    rw [le_div_iff₀ h1b]; linarith
  have hL'_le1 : L' ≤ 1 := by
    refine csSup_le hne fun z hz => ?_
    have ⟨_, h1, h2⟩ := hS z hz
    linarith
  have hproper : ∀ h : ℝ, 0 < h → h < L' → h < α' + β' * h ∧ α' + β' * h < 1 := by
    intro h hh0 hhL
    constructor
    · nlinarith
    · rcases heps' with he1 | heneg
      · have hβpos : 0 < β' := by dsimp [β']; rw [he1]; exact div_pos (by norm_num) hQpos
        have hαle := hα'_sub_β hβpos
        nlinarith
      · have hβneg : β' < 0 := by dsimp [β']; rw [heneg]; exact div_neg_of_neg_of_pos (by norm_num) hQpos
        nlinarith
  exact ⟨⟨P', Q', hQ', eps', heps', L', hL'_pos, hproper⟩, rfl, rfl, rfl, rfl, hL'_le_B,
    fun z hz => ⟨(hS z hz).1, le_csSup hbdd hz, rfl⟩⟩

/-! ### Elementary capacity sum helper for moves A, B, C, D -/

/-- Exact capacity sum helper for a 1-parameter branch family (`A` and `B`):
For any `α > 0`, `L > 0`, `β ∈ [-1, 1/2]` with `α / L ≥ 1/2`, the sum over all `q ≥ 1`
satisfying `α / (q - β + 1) < L` of `(1 / (q - β)) * √(α / (q - β + 1))` is at most `12 * √L`.
 -/
lemma sum_AB_cap_le {α β L : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hβ1 : -1 ≤ β) (hβ2 : β ≤ 1 / 2) :
    (∑' q : ℕ,
      if α / (((q + 1 : ℕ) : ℝ) - β + 1) < L then
        ENNReal.ofReal ((1 / (((q + 1 : ℕ) : ℝ) - β)) * Real.sqrt (α / (((q + 1 : ℕ) : ℝ) - β + 1)))
      else 0) ≤ ENNReal.ofReal (12 * Real.sqrt L) := by
  by_cases hlam : α ≤ 3 * L
  · -- Case λ = α / L ≤ 3: d ≥ q/2 and d + 1 ≥ q, so summand ≤ 2 √α * q^(-3/2) ≤ 2 √(3 L) * q^(-3/2)
    have hterm : ∀ q : ℕ,
        (if α / (((q + 1 : ℕ) : ℝ) - β + 1) < L then
          ENNReal.ofReal ((1 / (((q + 1 : ℕ) : ℝ) - β)) * Real.sqrt (α / (((q + 1 : ℕ) : ℝ) - β + 1)))
        else 0) ≤
        ENNReal.ofReal (2 * Real.sqrt α) *
          ENNReal.ofReal (1 / (((q + 1 : ℕ) : ℝ) * Real.sqrt ((q + 1 : ℕ) : ℝ))) := by
      intro q
      split_ifs with hcond
      · rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        set qR : ℝ := ((q + 1 : ℕ) : ℝ)
        have hq1 : 1 ≤ qR := by dsimp [qR]; exact_mod_cast (Nat.succ_pos q)
        have hd_ge : qR / 2 ≤ qR - β := by linarith
        have hd1_ge : qR ≤ qR - β + 1 := by linarith
        have hd_pos : 0 < qR - β := by linarith
        have h1 : 1 / (qR - β) ≤ 2 / qR := by rw [div_le_div_iff₀ hd_pos (by linarith)]; linarith
        have h2 : Real.sqrt (α / (qR - β + 1)) ≤ Real.sqrt α / Real.sqrt qR := by
          rw [Real.sqrt_div hα.le]
          exact div_le_div_of_nonneg_left (Real.sqrt_nonneg α) (Real.sqrt_pos.2 (by linarith))
            (Real.sqrt_le_sqrt hd1_ge)
        calc (1 / (qR - β)) * Real.sqrt (α / (qR - β + 1))
            ≤ (2 / qR) * (Real.sqrt α / Real.sqrt qR) :=
              mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
          _ = 2 * Real.sqrt α * (1 / (qR * Real.sqrt qR)) := by ring
      · exact bot_le
    calc _ ≤ ∑' q : ℕ, ENNReal.ofReal (2 * Real.sqrt α) *
              ENNReal.ofReal (1 / (((q + 1 : ℕ) : ℝ) * Real.sqrt ((q + 1 : ℕ) : ℝ))) :=
            ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (2 * Real.sqrt α) *
            ∑' q : ℕ, ENNReal.ofReal (1 / (((q + 1 : ℕ) : ℝ) * Real.sqrt ((q + 1 : ℕ) : ℝ))) :=
            ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (2 * Real.sqrt α) * 3 := by
            gcongr; exact tsum_nat_inv_three_halves_le_three
      _ = ENNReal.ofReal (6 * Real.sqrt α) := by
            rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
      _ ≤ ENNReal.ofReal (12 * Real.sqrt L) := by
            apply ENNReal.ofReal_le_ofReal
            have hsq : Real.sqrt α ≤ Real.sqrt (3 * L) := Real.sqrt_le_sqrt hlam
            have h3 : Real.sqrt 3 ≤ 2 := by
              rw [Real.sqrt_le_iff]; norm_num
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at hsq
            nlinarith [Real.sqrt_nonneg L]
  · -- Case λ = α / L > 3: intersection forces q + 1 - β > λ - 1 > 2.
    -- Shift index to j ≥ 0 starting from the first integer q₀ ≥ 1 with q₀ - β > λ - 1.
    push Not at hlam
    set lam : ℝ := α / L
    have hlam3 : 3 < lam := (lt_div_iff₀ hL).2 (by linarith)
    set q0 : ℕ := Nat.floor (lam - 1 + β) + 1
    have hq0_pos : 1 ≤ q0 := Nat.succ_pos _
    have hq0_gt : lam - 1 < (q0 : ℝ) - β := by
      have hfl := Nat.lt_floor_add_one (lam - 1 + β)
      have hcast : (q0 : ℝ) = (Nat.floor (lam - 1 + β) : ℝ) + 1 := by dsimp [q0]; push_cast; ring
      linarith
    have hcond_ge : ∀ q : ℕ, α / (((q + 1 : ℕ) : ℝ) - β + 1) < L → q0 ≤ q + 1 := by
      intro q hcond
      have hden : 0 < ((q + 1 : ℕ) : ℝ) - β + 1 := by
        have : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos q)
        linarith
      have h1 : α < L * (((q + 1 : ℕ) : ℝ) - β + 1) := (div_lt_iff₀ hden).1 hcond
      have h2 : lam - 1 + β < ((q + 1 : ℕ) : ℝ) := by
        have : lam < ((q + 1 : ℕ) : ℝ) - β + 1 := (div_lt_iff₀ hL).2 (by linarith)
        linarith
      have h3 : Nat.floor (lam - 1 + β) < q + 1 := (Nat.floor_lt (by linarith)).2 h2
      omega
    -- Reindex active terms via q + 1 = q0 + j (j ≥ 0)
    have hsum_le :
        (∑' q : ℕ,
          if α / (((q + 1 : ℕ) : ℝ) - β + 1) < L then
            ENNReal.ofReal ((1 / (((q + 1 : ℕ) : ℝ) - β)) * Real.sqrt (α / (((q + 1 : ℕ) : ℝ) - β + 1)))
          else 0) ≤
        ∑' j : ℕ, ENNReal.ofReal (Real.sqrt α) *
          ENNReal.ofReal (1 / (((lam - 1) + (j : ℝ)) * Real.sqrt ((lam - 1) + (j : ℝ)))) := by
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      -- Map each active q ∈ s to j = q + 1 - q0
      let s_act := s.filter (fun q => α / (((q + 1 : ℕ) : ℝ) - β + 1) < L)
      have hfilt : ∑ q ∈ s, (if α / (((q + 1 : ℕ) : ℝ) - β + 1) < L then
            ENNReal.ofReal ((1 / (((q + 1 : ℕ) : ℝ) - β)) * Real.sqrt (α / (((q + 1 : ℕ) : ℝ) - β + 1)))
          else 0) =
          ∑ q ∈ s_act, ENNReal.ofReal ((1 / (((q + 1 : ℕ) : ℝ) - β)) * Real.sqrt (α / (((q + 1 : ℕ) : ℝ) - β + 1))) := by
        rw [Finset.sum_filter]
      rw [hfilt]
      let f : ℕ → ℕ := fun q => q + 1 - q0
      have hinj : Set.InjOn f s_act := fun q₁ hq₁ q₂ hq₂ heq => by
        have h1 := hcond_ge q₁ (Finset.mem_filter.1 hq₁).2
        have h2 := hcond_ge q₂ (Finset.mem_filter.1 hq₂).2
        dsimp [f] at heq; omega
      calc ∑ q ∈ s_act, ENNReal.ofReal ((1 / (((q + 1 : ℕ) : ℝ) - β)) * Real.sqrt (α / (((q + 1 : ℕ) : ℝ) - β + 1)))
          ≤ ∑ q ∈ s_act, ENNReal.ofReal (Real.sqrt α) *
              ENNReal.ofReal (1 / (((lam - 1) + ((f q : ℕ) : ℝ)) * Real.sqrt ((lam - 1) + ((f q : ℕ) : ℝ)))) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hge := hcond_ge q (Finset.mem_filter.1 hq).2
            rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg α)]
            apply ENNReal.ofReal_le_ofReal
            have hd_ge : (lam - 1) + ((f q : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) - β := by
              have hcast : ((f q : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) - (q0 : ℝ) := by
                dsimp [f]; rw [Nat.cast_sub hge]
              linarith
            have hlam1_pos : 0 < lam - 1 := by linarith
            have hr0_pos : 0 < (lam - 1) + ((f q : ℕ) : ℝ) := by positivity
            have hd_pos : 0 < ((q + 1 : ℕ) : ℝ) - β := by linarith
            have hd1_ge : (lam - 1) + ((f q : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) - β + 1 := by linarith
            have h1 : 1 / (((q + 1 : ℕ) : ℝ) - β) ≤ 1 / ((lam - 1) + ((f q : ℕ) : ℝ)) :=
              one_div_le_one_div_of_le hr0_pos hd_ge
            have h2 : Real.sqrt (α / (((q + 1 : ℕ) : ℝ) - β + 1)) ≤
                Real.sqrt α / Real.sqrt ((lam - 1) + ((f q : ℕ) : ℝ)) := by
              rw [Real.sqrt_div hα.le]
              exact div_le_div_of_nonneg_left (Real.sqrt_nonneg α) (Real.sqrt_pos.2 hr0_pos)
                (Real.sqrt_le_sqrt hd1_ge)
            calc (1 / (((q + 1 : ℕ) : ℝ) - β)) * Real.sqrt (α / (((q + 1 : ℕ) : ℝ) - β + 1))
                ≤ (1 / ((lam - 1) + ((f q : ℕ) : ℝ))) * (Real.sqrt α / Real.sqrt ((lam - 1) + ((f q : ℕ) : ℝ))) :=
                  mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
              _ = Real.sqrt α * (1 / (((lam - 1) + ((f q : ℕ) : ℝ)) * Real.sqrt ((lam - 1) + ((f q : ℕ) : ℝ)))) := by
                  simp only [one_div, mul_inv]; ring
        _ = ∑ j ∈ s_act.image f, ENNReal.ofReal (Real.sqrt α) *
              ENNReal.ofReal (1 / (((lam - 1) + (j : ℝ)) * Real.sqrt ((lam - 1) + (j : ℝ)))) :=
            (Finset.sum_image (f := fun j : ℕ => ENNReal.ofReal (Real.sqrt α) *
              ENNReal.ofReal (1 / (((lam - 1) + (j : ℝ)) * Real.sqrt ((lam - 1) + (j : ℝ)))))
              (fun x hx y hy h => hinj hx hy h)).symm
        _ ≤ ∑' j : ℕ, ENNReal.ofReal (Real.sqrt α) *
              ENNReal.ofReal (1 / (((lam - 1) + (j : ℝ)) * Real.sqrt ((lam - 1) + (j : ℝ)))) :=
            ENNReal.sum_le_tsum _
    refine le_trans hsum_le ?_
    rw [ENNReal.tsum_mul_left]
    have htail :
        ENNReal.ofReal (Real.sqrt α) *
          (∑' j : ℕ, ENNReal.ofReal (1 / (((lam - 1) + (j : ℝ)) * Real.sqrt ((lam - 1) + (j : ℝ))))) ≤
        ENNReal.ofReal (Real.sqrt α) *
          ENNReal.ofReal (1 / ((lam - 1) * Real.sqrt (lam - 1)) + 2 / Real.sqrt (lam - 1)) := by
      gcongr
      exact tsum_shift_inv_three_halves_le (r₀ := lam - 1) (by linarith)
    refine le_trans htail ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg α)]
    apply ENNReal.ofReal_le_ofReal
    -- √α * (1/((lam-1)√(lam-1)) + 2/√(lam-1)) ≤ (5/2) * √(lam / (lam - 1)) * √L ≤ (5/2)*√(3/2)*√L ≤ 12*√L
    have hlam1_ge2 : 2 ≤ lam - 1 := by linarith
    have hα_eq : α = lam * L := by dsimp [lam]; field_simp [hL.ne']
    have hsqα : Real.sqrt α = Real.sqrt lam * Real.sqrt L := by
      rw [hα_eq, Real.sqrt_mul (by linarith)]
    have hlam_ratio : lam ≤ (3 / 2 : ℝ) * (lam - 1) := by linarith
    have hsq_ratio : Real.sqrt lam / Real.sqrt (lam - 1) ≤ 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith))]
      have : Real.sqrt lam ≤ Real.sqrt (4 * (lam - 1)) := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at this
      have h4 : Real.sqrt 4 = 2 := by norm_num
      rw [h4] at this; exact this
    have h1 : 1 / ((lam - 1) * Real.sqrt (lam - 1)) + 2 / Real.sqrt (lam - 1) ≤ 3 / Real.sqrt (lam - 1) := by
      have hpos : 0 < Real.sqrt (lam - 1) := Real.sqrt_pos.2 (by linarith)
      have hinv : 1 / ((lam - 1) * Real.sqrt (lam - 1)) ≤ 1 / Real.sqrt (lam - 1) :=
        one_div_le_one_div_of_le hpos (by nlinarith)
      have hadd : 1 / Real.sqrt (lam - 1) + 2 / Real.sqrt (lam - 1) = 3 / Real.sqrt (lam - 1) := by ring
      linarith
    calc Real.sqrt α * (1 / ((lam - 1) * Real.sqrt (lam - 1)) + 2 / Real.sqrt (lam - 1))
        ≤ Real.sqrt α * (3 / Real.sqrt (lam - 1)) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg α)
      _ = 3 * (Real.sqrt lam / Real.sqrt (lam - 1)) * Real.sqrt L := by rw [hsqα]; ring
      _ ≤ 3 * 2 * Real.sqrt L := by nlinarith [Real.sqrt_nonneg L]
      _ ≤ 12 * Real.sqrt L := by linarith [Real.sqrt_nonneg L]

/-- Exact capacity sum helper for a 2-parameter branch family (`C` and `D`):
For any `α > 0`, `L > 0`, `β ∈ [-1, 1/2]`, the double sum over `p ≥ 1, q ≥ 1` satisfying
`p * α / (1 + p * (q - β)) < L` of `(1 / (1 + p * (q - β))) * √(α / (1 + (p + 1) * (q - β)))`
is at most `48 * √L`. -/
lemma sum_CD_cap_le {α β L : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hβ1 : -1 ≤ β) (hβ2 : β ≤ 1 / 2) :
    (∑' pq : ℕ × ℕ,
      let pR : ℝ := ((pq.1 + 1 : ℕ) : ℝ)
      let d : ℝ := ((pq.2 + 1 : ℕ) : ℝ) - β
      if pR * α / (1 + pR * d) < L then
        ENNReal.ofReal ((1 / (1 + pR * d)) * Real.sqrt (α / (1 + (pR + 1) * d)))
      else 0) ≤ ENNReal.ofReal (48 * Real.sqrt L) := by
  by_cases hlam : α ≤ 3 * L
  · -- Each summand ≤ √α * (pR * √pR)^(-1) * (d * √d)^(-1) ≤ √α * 2√2 * p^(-3/2) * q^(-3/2)
    have hterm : ∀ pq : ℕ × ℕ,
        (let pR : ℝ := ((pq.1 + 1 : ℕ) : ℝ)
         let d : ℝ := ((pq.2 + 1 : ℕ) : ℝ) - β
         if pR * α / (1 + pR * d) < L then
           ENNReal.ofReal ((1 / (1 + pR * d)) * Real.sqrt (α / (1 + (pR + 1) * d)))
         else 0) ≤
        ENNReal.ofReal (Real.sqrt (8 * α)) *
          (ENNReal.ofReal (1 / (((pq.1 + 1 : ℕ) : ℝ) * Real.sqrt ((pq.1 + 1 : ℕ) : ℝ))) *
           ENNReal.ofReal (1 / (((pq.2 + 1 : ℕ) : ℝ) * Real.sqrt ((pq.2 + 1 : ℕ) : ℝ)))) := by
      intro pq
      dsimp only
      split_ifs with hcond
      · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        set pR : ℝ := ((pq.1 + 1 : ℕ) : ℝ)
        set qR : ℝ := ((pq.2 + 1 : ℕ) : ℝ)
        set d : ℝ := qR - β
        have hp1 : 1 ≤ pR := by dsimp [pR]; exact_mod_cast (Nat.succ_pos pq.1)
        have hq1 : 1 ≤ qR := by dsimp [qR]; exact_mod_cast (Nat.succ_pos pq.2)
        have hd_ge : qR / 2 ≤ d := by dsimp [d]; linarith
        have hd_pos : 0 < d := by linarith
        have h1 : 1 / (1 + pR * d) ≤ 1 / (pR * (qR / 2)) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have h2 : Real.sqrt (α / (1 + (pR + 1) * d)) ≤ Real.sqrt α / Real.sqrt (pR * (qR / 2)) := by
          rw [Real.sqrt_div hα.le]
          exact div_le_div_of_nonneg_left (Real.sqrt_nonneg α) (Real.sqrt_pos.2 (by positivity))
            (Real.sqrt_le_sqrt (by nlinarith))
        have hsq8 : Real.sqrt (8 * α) = 2 * Real.sqrt 2 * Real.sqrt α := by
          have : (8 : ℝ) * α = (4 * 2) * α := by ring
          rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by norm_num]
        have hsq_pq : Real.sqrt (pR * (qR / 2)) = Real.sqrt pR * Real.sqrt qR / Real.sqrt 2 := by
          rw [Real.sqrt_mul (by linarith), Real.sqrt_div (by linarith)]
          ring
        calc (1 / (1 + pR * d)) * Real.sqrt (α / (1 + (pR + 1) * d))
            ≤ (1 / (pR * (qR / 2))) * (Real.sqrt α / Real.sqrt (pR * (qR / 2))) :=
              mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
          _ = Real.sqrt (8 * α) * (1 / (pR * Real.sqrt pR) * (1 / (qR * Real.sqrt qR))) := by
              rw [hsq8, hsq_pq]
              have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
              have hsqp : Real.sqrt pR ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
              have hsqq : Real.sqrt qR ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
              field_simp [hsq2, hsqp, hsqq]
      · exact bot_le
    refine le_trans (ENNReal.tsum_le_tsum hterm) ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
    have hfactor :
        (∑' p : ℕ, ∑' q : ℕ,
          ENNReal.ofReal (1 / (((p + 1 : ℕ) : ℝ) * Real.sqrt ((p + 1 : ℕ) : ℝ))) *
          ENNReal.ofReal (1 / (((q + 1 : ℕ) : ℝ) * Real.sqrt ((q + 1 : ℕ) : ℝ)))) ≤ 9 := by
      have h1 : ∀ p : ℕ,
          (∑' q : ℕ,
            ENNReal.ofReal (1 / (((p + 1 : ℕ) : ℝ) * Real.sqrt ((p + 1 : ℕ) : ℝ))) *
            ENNReal.ofReal (1 / (((q + 1 : ℕ) : ℝ) * Real.sqrt ((q + 1 : ℕ) : ℝ)))) ≤
          ENNReal.ofReal (1 / (((p + 1 : ℕ) : ℝ) * Real.sqrt ((p + 1 : ℕ) : ℝ))) * 3 := by
        intro p; rw [ENNReal.tsum_mul_left]; gcongr; exact tsum_nat_inv_three_halves_le_three
      refine le_trans (ENNReal.tsum_le_tsum h1) ?_
      rw [ENNReal.tsum_mul_right]
      calc _ ≤ (3 : ℝ≥0∞) * 3 := by gcongr; exact tsum_nat_inv_three_halves_le_three
        _ = 9 := by norm_num
    have hmul9 :
        ENNReal.ofReal (Real.sqrt (8 * α)) *
          (∑' p : ℕ, ∑' q : ℕ,
            ENNReal.ofReal (1 / (((p + 1 : ℕ) : ℝ) * Real.sqrt ((p + 1 : ℕ) : ℝ))) *
            ENNReal.ofReal (1 / (((q + 1 : ℕ) : ℝ) * Real.sqrt ((q + 1 : ℕ) : ℝ)))) ≤
        ENNReal.ofReal (Real.sqrt (8 * α)) * 9 := by
      gcongr
    refine le_trans hmul9 ?_
    rw [show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    -- 9 * √(8 α) ≤ 9 * √(24 L) ≤ 9 * 5 * √L = 45 √L ≤ 48 √L!
    have hsq : Real.sqrt (8 * α) ≤ Real.sqrt (24 * L) := Real.sqrt_le_sqrt (by linarith)
    have h24 : Real.sqrt 24 ≤ 5 := by rw [Real.sqrt_le_iff]; norm_num
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24)] at hsq
    nlinarith [Real.sqrt_nonneg L]
  · -- Case λ = α / L > 3: intersection forces d > λ - 1/p ≥ λ - 1 > 2.
    push Not at hlam
    set lam : ℝ := α / L
    have hlam3 : 3 < lam := (lt_div_iff₀ hL).2 (by linarith)
    set q0 : ℕ := Nat.floor (lam - 1 + β) + 1
    have hcond_ge : ∀ p q : ℕ,
        (((p + 1 : ℕ) : ℝ) * α) / (1 + ((p + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) - β)) < L →
        q0 ≤ q + 1 := by
      intro p q hcond
      set pR : ℝ := ((p + 1 : ℕ) : ℝ)
      set d : ℝ := ((q + 1 : ℕ) : ℝ) - β
      have hp1 : 1 ≤ pR := by dsimp [pR]; exact_mod_cast (Nat.succ_pos p)
      have hdpos : 0 < d := by
        have : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos q)
        dsimp [d]; linarith
      have h1 : pR * α < L * (1 + pR * d) := (div_lt_iff₀ (by positivity)).1 hcond
      have h2 : lam < 1 / pR + d := by
        have : pR * lam < 1 + pR * d := by
          have hαeq : α = lam * L := by dsimp [lam]; field_simp [hL.ne']
          rw [hαeq] at h1; nlinarith
        have : lam - d < 1 / pR := (lt_div_iff₀ (by linarith : 0 < pR)).2 (by linarith)
        linarith
      have hinv1 : 1 / pR ≤ 1 := div_le_one_of_le₀ hp1 (by linarith)
      have h3 : lam - 1 + β < ((q + 1 : ℕ) : ℝ) := by dsimp [d] at h2; linarith
      have h4 : Nat.floor (lam - 1 + β) < q + 1 := (Nat.floor_lt (by linarith)).2 h3
      omega
    -- Rewrite double sum as ∑_p ∑_q and bound inner q-sum using shifted tail ≥ lam - 1.
    rw [ENNReal.tsum_prod']
    have hinner : ∀ p : ℕ,
        (∑' q : ℕ,
          let pR : ℝ := ((p + 1 : ℕ) : ℝ)
          let d : ℝ := ((q + 1 : ℕ) : ℝ) - β
          if pR * α / (1 + pR * d) < L then
            ENNReal.ofReal ((1 / (1 + pR * d)) * Real.sqrt (α / (1 + (pR + 1) * d)))
          else 0) ≤
        ENNReal.ofReal (1 / (((p + 1 : ℕ) : ℝ) * Real.sqrt ((p + 1 : ℕ) : ℝ))) *
          ENNReal.ofReal (Real.sqrt α * (1 / ((lam - 1) * Real.sqrt (lam - 1)) + 2 / Real.sqrt (lam - 1))) := by
      intro p
      set pR : ℝ := ((p + 1 : ℕ) : ℝ)
      have hp1 : 1 ≤ pR := by dsimp [pR]; exact_mod_cast (Nat.succ_pos p)
      have hle_j :
          (∑' q : ℕ,
            let d : ℝ := ((q + 1 : ℕ) : ℝ) - β
            if pR * α / (1 + pR * d) < L then
              ENNReal.ofReal ((1 / (1 + pR * d)) * Real.sqrt (α / (1 + (pR + 1) * d)))
            else 0) ≤
          ∑' j : ℕ, ENNReal.ofReal (1 / (pR * Real.sqrt pR)) *
            (ENNReal.ofReal (Real.sqrt α) *
              ENNReal.ofReal (1 / (((lam - 1) + (j : ℝ)) * Real.sqrt ((lam - 1) + (j : ℝ))))) := by
        rw [ENNReal.tsum_eq_iSup_sum]
        refine iSup_le fun s => ?_
        let s_act := s.filter (fun q => pR * α / (1 + pR * (((q + 1 : ℕ) : ℝ) - β)) < L)
        rw [← Finset.sum_filter]
        let f : ℕ → ℕ := fun q => q + 1 - q0
        have hinj : Set.InjOn f s_act := fun q₁ hq₁ q₂ hq₂ heq => by
          have h1 := hcond_ge p q₁ (Finset.mem_filter.1 hq₁).2
          have h2 := hcond_ge p q₂ (Finset.mem_filter.1 hq₂).2
          dsimp [f] at heq; omega
        calc ∑ q ∈ s_act, ENNReal.ofReal ((1 / (1 + pR * (((q + 1 : ℕ) : ℝ) - β))) *
                Real.sqrt (α / (1 + (pR + 1) * (((q + 1 : ℕ) : ℝ) - β))))
            ≤ ∑ q ∈ s_act, ENNReal.ofReal (1 / (pR * Real.sqrt pR)) *
                (ENNReal.ofReal (Real.sqrt α) *
                  ENNReal.ofReal (1 / (((lam - 1) + ((f q : ℕ) : ℝ)) * Real.sqrt ((lam - 1) + ((f q : ℕ) : ℝ))))) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hge := hcond_ge p q (Finset.mem_filter.1 hq).2
              rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg α), ← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              set r : ℝ := (lam - 1) + ((f q : ℕ) : ℝ)
              set d : ℝ := ((q + 1 : ℕ) : ℝ) - β
              have hq0_gt : lam - 1 < (q0 : ℝ) - β := by
                have hfl := Nat.lt_floor_add_one (lam - 1 + β)
                have hcast : (q0 : ℝ) = (Nat.floor (lam - 1 + β) : ℝ) + 1 := by dsimp [q0]; push_cast; ring
                linarith
              have hr_le_d : r ≤ d := by
                have hcast : ((f q : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) - (q0 : ℝ) := by
                  dsimp [f]; rw [Nat.cast_sub hge]
                dsimp [r, d]; linarith
              have hlam1_pos : 0 < lam - 1 := by linarith
              have hr_pos : 0 < r := by dsimp [r]; positivity
              have h1 : 1 / (1 + pR * d) ≤ 1 / (pR * r) :=
                one_div_le_one_div_of_le (by positivity) (by nlinarith)
              have h2 : Real.sqrt (α / (1 + (pR + 1) * d)) ≤ Real.sqrt α / Real.sqrt (pR * r) := by
                rw [Real.sqrt_div hα.le]
                exact div_le_div_of_nonneg_left (Real.sqrt_nonneg α) (Real.sqrt_pos.2 (by positivity))
                  (Real.sqrt_le_sqrt (by nlinarith))
              calc (1 / (1 + pR * d)) * Real.sqrt (α / (1 + (pR + 1) * d))
                  ≤ (1 / (pR * r)) * (Real.sqrt α / Real.sqrt (pR * r)) :=
                    mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
                _ = 1 / (pR * Real.sqrt pR) * (Real.sqrt α * (1 / (r * Real.sqrt r))) := by
                    rw [Real.sqrt_mul (by linarith)]
                    simp only [one_div, mul_inv]; ring
          _ = ∑ j ∈ s_act.image f, ENNReal.ofReal (1 / (pR * Real.sqrt pR)) *
                (ENNReal.ofReal (Real.sqrt α) *
                  ENNReal.ofReal (1 / (((lam - 1) + (j : ℝ)) * Real.sqrt ((lam - 1) + (j : ℝ))))) :=
              (Finset.sum_image (f := fun j : ℕ => ENNReal.ofReal (1 / (pR * Real.sqrt pR)) *
                (ENNReal.ofReal (Real.sqrt α) *
                  ENNReal.ofReal (1 / (((lam - 1) + (j : ℝ)) * Real.sqrt ((lam - 1) + (j : ℝ))))))
                (fun x hx y hy h => hinj hx hy h)).symm
          _ ≤ _ := ENNReal.sum_le_tsum _
      refine le_trans hle_j ?_
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      gcongr
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg α)]
      gcongr
      exact tsum_shift_inv_three_halves_le (r₀ := lam - 1) (by linarith)
    refine le_trans (ENNReal.tsum_le_tsum hinner) ?_
    rw [ENNReal.tsum_mul_right]
    have hmul3 :
        (∑' p : ℕ, ENNReal.ofReal (1 / (((p + 1 : ℕ) : ℝ) * Real.sqrt ((p + 1 : ℕ) : ℝ)))) *
          ENNReal.ofReal (Real.sqrt α * (1 / ((lam - 1) * Real.sqrt (lam - 1)) + 2 / Real.sqrt (lam - 1))) ≤
        3 * ENNReal.ofReal (Real.sqrt α * (1 / ((lam - 1) * Real.sqrt (lam - 1)) + 2 / Real.sqrt (lam - 1))) := by
      gcongr
      exact tsum_nat_inv_three_halves_le_three
    refine le_trans hmul3 ?_
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hα_eq : α = lam * L := by dsimp [lam]; field_simp [hL.ne']
    have hsqα : Real.sqrt α = Real.sqrt lam * Real.sqrt L := by
      rw [hα_eq, Real.sqrt_mul (by linarith)]
    have hsq_ratio : Real.sqrt lam / Real.sqrt (lam - 1) ≤ 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith))]
      have : Real.sqrt lam ≤ Real.sqrt (4 * (lam - 1)) := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at this
      have h4 : Real.sqrt 4 = 2 := by norm_num
      rw [h4] at this; exact this
    have h1 : 1 / ((lam - 1) * Real.sqrt (lam - 1)) + 2 / Real.sqrt (lam - 1) ≤ 3 / Real.sqrt (lam - 1) := by
      have hpos : 0 < Real.sqrt (lam - 1) := Real.sqrt_pos.2 (by linarith)
      have hinv : 1 / ((lam - 1) * Real.sqrt (lam - 1)) ≤ 1 / Real.sqrt (lam - 1) :=
        one_div_le_one_div_of_le hpos (by nlinarith)
      have hadd : 1 / Real.sqrt (lam - 1) + 2 / Real.sqrt (lam - 1) = 3 / Real.sqrt (lam - 1) := by ring
      linarith
    calc 3 * (Real.sqrt α * (1 / ((lam - 1) * Real.sqrt (lam - 1)) + 2 / Real.sqrt (lam - 1)))
        ≤ 3 * (Real.sqrt α * (3 / Real.sqrt (lam - 1))) := by gcongr
      _ = 9 * (Real.sqrt lam / Real.sqrt (lam - 1)) * Real.sqrt L := by rw [hsqα]; ring
      _ ≤ 9 * 2 * Real.sqrt L := by nlinarith [Real.sqrt_nonneg L]
      _ ≤ 48 * Real.sqrt L := by linarith [Real.sqrt_nonneg L]

/-! ## Covers for Moves A, B, C, D, E, F, Initial Moves, and Capacity Bound -/

/-- Helper: capacity bound for a cell built via `ProperCell.ofWitnessSet`. -/
lemma ProperCell.cap_le_of_params {C : ProperCell} {B : ℝ} (hB : C.L ≤ B) :
    C.cap ≤ (1 / (C.Q : ℝ)) * Real.sqrt B := by
  unfold ProperCell.cap
  rw [C.abs_beta]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (by positivity)

/-- Helper: `realRem x y = x - ⌊x / y⌋₊ * y` by definition. -/
lemma realRem_eq_sub_floor_mul (x y : ℝ) :
    realRem x y = x - (Nat.floor (x / y) : ℝ) * y := rfl

/-! ### Move A: `h' = realRem 1 h`, multiplier `≤ 12` -/

noncomputable def branchA (C : ProperCell) (q0 : ℕ) : Option ProperCell :=
  let q : ℕ := q0 + 1
  let P' : ℤ := C.P * (q : ℤ) + C.eps
  let Q' : ℕ := C.Q * q
  let eps' : ℤ := -C.eps
  let S : Set ℝ := {z : ℝ | ∃ t h, SafeModulus t h ∧ C.contains t h ∧
      Nat.floor (1 / h) = q ∧ evalMove .A t h = some z}
  if hne : S.Nonempty then
    have hQ' : 1 ≤ Q' := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one C.hQ) (Nat.succ_pos q0)
    have heps' : eps' = 1 ∨ eps' = -1 := by rcases C.heps with h | h <;> simp [eps', h]
    have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.succ_pos q0)
    have hB : ∀ z ∈ S, z ≤ 1 / ((q : ℝ) + 1) := by
      rintro z ⟨t, h, hs, _, hfl, hev⟩
      unfold evalMove at hev
      have hnot : ¬ h ≤ 0 := not_le.2 hs.2.1
      simp only [hnot, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hrem : realRem 1 h = 1 - (q : ℝ) * h := by
        rw [realRem_eq_sub_floor_mul, hfl]
      have hlt : realRem 1 h < h := (realRem_bounds (x := 1) (by norm_num) hs.2.1).2
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hS : ∀ z ∈ S, 0 < z ∧ z < (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * z ∧
        (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * z < 1 := by
      rintro z ⟨t, h, hs, hc, hfl, hev⟩
      have ⟨hs', _⟩ := evalMove_safe hs hev
      unfold evalMove at hev
      have hnot : ¬ h ≤ 0 := not_le.2 hs.2.1
      simp only [hnot, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hz_eq : realRem 1 h = 1 - (q : ℝ) * h := by
        rw [realRem_eq_sub_floor_mul, hfl]
      have ht_eq : t = (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * realRem 1 h := by
        have hct : t = (C.P : ℝ) / (C.Q : ℝ) + ((C.eps : ℝ) / (C.Q : ℝ)) * h := hc.2.2
        have hh_eq : h = (1 - realRem 1 h) / (q : ℝ) := by
          rw [eq_div_iff hqpos.ne']; linarith
        rw [hh_eq] at hct
        dsimp [P', Q', eps']
        push_cast
        rw [hct]; field_simp [hQpos.ne', hqpos.ne']; ring
      rw [← ht_eq]
      exact ⟨hs'.2.1, hs'.2.2.1, (mem_Jstar_Ioo hs'.1).2⟩
    some (ProperCell.ofWitnessSet P' Q' hQ' eps' heps' S hne (1 / ((q : ℝ) + 1)) hB hS).1
  else none

noncomputable def coverA (C : ProperCell) : CellCover :=
  ⟨branchA C⟩

lemma covers_coverA {C : ProperCell} {t h h' : ℝ}
    (hs : SafeModulus t h) (hc : C.contains t h) (hev : evalMove .A t h = some h') :
    (coverA C).covers t h' := by
  have hhlt1 : h < 1 := lt_trans hs.2.2.1 (mem_Jstar_Ioo hs.1).2
  have h1h : 1 < 1 / h := (one_lt_div hs.2.1).2 hhlt1
  set q : ℕ := Nat.floor (1 / h)
  have hq1 : 1 ≤ q := (Nat.one_le_floor_iff _).2 h1h.le
  refine ⟨q - 1, ?_⟩
  have hqeq : q - 1 + 1 = q := by omega
  let S : Set ℝ := {z : ℝ | ∃ t0 h0, SafeModulus t0 h0 ∧ C.contains t0 h0 ∧
      Nat.floor (1 / h0) = q - 1 + 1 ∧ evalMove .A t0 h0 = some z}
  have hmem : h' ∈ S := ⟨t, h, hs, hc, hqeq.symm, hev⟩
  have hne : S.Nonempty := ⟨h', hmem⟩
  unfold coverA branchA
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  refine ⟨_, rfl, ?_⟩
  have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
  have hqpos : (0 : ℝ) < ((q - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (q - 1))
  have hflq : Nat.floor (1 / h) = q - 1 + 1 := hqeq.symm
  have hz_eq : h' = 1 - ((q - 1 + 1 : ℕ) : ℝ) * h := by
    unfold evalMove at hev
    simp only [not_le.2 hs.2.1, ↓reduceIte] at hev
    split_ifs at hev with hr
    simp only [Option.some.injEq] at hev; subst hev
    rw [realRem_eq_sub_floor_mul, hflq]
  have ht_eq : t = (((C.P * ((q - 1 + 1 : ℕ) : ℤ) + C.eps : ℤ) : ℝ) / ((C.Q * (q - 1 + 1) : ℕ) : ℝ)) +
      (((-C.eps : ℤ) : ℝ) / ((C.Q * (q - 1 + 1) : ℕ) : ℝ)) * h' := by
    have hct : t = (C.P : ℝ) / (C.Q : ℝ) + ((C.eps : ℝ) / (C.Q : ℝ)) * h := hc.2.2
    have hh_eq : h = (1 - h') / ((q - 1 + 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hqpos.ne']; linarith
    rw [hh_eq] at hct
    rw [hct]; push_cast; field_simp [hQpos.ne', hqpos.ne']; ring
  rw [ht_eq]
  exact (ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _).2.2.2.2.2.2 h' hmem

lemma totalCap_coverA_le (C : ProperCell) :
    (coverA C).totalCap ≤ 12 * ENNReal.ofReal C.cap := by
  unfold CellCover.totalCap coverA
  have hterm : ∀ q0 : ℕ,
      optCap (branchA C q0) ≤
        ENNReal.ofReal |C.β| *
          (if (1 : ℝ) / (((q0 + 1 : ℕ) : ℝ) - 0 + 1) < C.L then
            ENNReal.ofReal ((1 / (((q0 + 1 : ℕ) : ℝ) - 0)) *
              Real.sqrt ((1 : ℝ) / (((q0 + 1 : ℕ) : ℝ) - 0 + 1)))
          else 0) := by
    intro q0
    unfold branchA
    dsimp only
    split_ifs with hne hcond
    · simp only [optCap]
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      set res := ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _
      have ⟨_, hQeq, _, _, hLle, _⟩ := res.2
      have hcap := ProperCell.cap_le_of_params hLle
      have hQcast : (res.1.Q : ℝ) = (C.Q : ℝ) * ((q0 + 1 : ℕ) : ℝ) := by rw [hQeq, Nat.cast_mul]
      rw [hQcast] at hcap
      rw [C.abs_beta]
      calc res.1.cap ≤ (1 / ((C.Q : ℝ) * ((q0 + 1 : ℕ) : ℝ))) * Real.sqrt (1 / (((q0 + 1 : ℕ) : ℝ) + 1)) := hcap
        _ = 1 / (C.Q : ℝ) * (1 / (((q0 + 1 : ℕ) : ℝ) - 0) * Real.sqrt (1 / (((q0 + 1 : ℕ) : ℝ) - 0 + 1))) := by
            simp only [one_div, mul_inv, sub_zero]; ring
    · exfalso
      apply hcond
      rcases hne with ⟨z, t, h, hs, hc, hfl, hev⟩
      have hqlt : 1 / h < ((q0 + 1 : ℕ) : ℝ) + 1 := by
        rw [← hfl]; exact Nat.lt_floor_add_one (1 / h)
      have h1 : 1 / (((q0 + 1 : ℕ) : ℝ) + 1) < h := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hs.2.1).1 hqlt
        linarith
      have hle : h ≤ C.L := hc.2.1
      simpa only [sub_zero] using lt_of_lt_of_le h1 hle
    · simp [optCap]
    · simp [optCap]
  refine le_trans (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left]
  have hsum := sum_AB_cap_le (α := 1) (β := 0) (L := C.L) (by norm_num) C.hLpos (by norm_num) (by norm_num)
  have hmul : ENNReal.ofReal |C.β| *
      (∑' q : ℕ, if (1 : ℝ) / (((q + 1 : ℕ) : ℝ) - 0 + 1) < C.L then
        ENNReal.ofReal ((1 / (((q + 1 : ℕ) : ℝ) - 0)) * Real.sqrt ((1 : ℝ) / (((q + 1 : ℕ) : ℝ) - 0 + 1)))
      else 0) ≤ ENNReal.ofReal |C.β| * ENNReal.ofReal (12 * Real.sqrt C.L) := by
    gcongr
  refine le_trans hmul ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  unfold ProperCell.cap; linarith

/-! ### Move B: `h' = realRem t h`, multiplier `≤ 12` -/

lemma cell_Q_mul_sub_eps_pos (C : ProperCell) {q : ℕ} (hq : 1 ≤ q) :
    (1 : ℤ) ≤ (C.Q : ℤ) * (q : ℤ) - C.eps := by
  have hprops := C.props
  have hβ_le := hprops.2.2.2.1
  have hQ1 : 1 ≤ C.Q := C.hQ
  rcases C.heps with he1 | heneg
  · have hQ2 : 2 ≤ C.Q := by
      by_contra hlt
      have hQeq : C.Q = 1 := by omega
      unfold ProperCell.β at hβ_le
      rw [he1, hQeq] at hβ_le
      norm_num at hβ_le
    rw [he1]; nlinarith
  · rw [heneg]; nlinarith

noncomputable def branchB (C : ProperCell) (q0 : ℕ) : Option ProperCell :=
  let q : ℕ := q0 + 1
  let P' : ℤ := C.P * (q : ℤ)
  let Q'Z : ℤ := (C.Q : ℤ) * (q : ℤ) - C.eps
  let Q' : ℕ := Q'Z.toNat
  let eps' : ℤ := -C.eps
  let S : Set ℝ := {z : ℝ | ∃ t h, SafeModulus t h ∧ C.contains t h ∧
      Nat.floor (t / h) = q ∧ evalMove .B t h = some z}
  if hne : S.Nonempty then
    have hQ'Z : (1 : ℤ) ≤ Q'Z := cell_Q_mul_sub_eps_pos C (Nat.succ_pos q0)
    have hQ' : 1 ≤ Q' := by dsimp [Q']; omega
    have hQ'eq : (Q' : ℝ) = (C.Q : ℝ) * ((q : ℝ) - C.β) := by
      have h1 : (Q' : ℤ) = Q'Z := Int.toNat_of_nonneg (by omega)
      have h2 : (Q' : ℝ) = (Q'Z : ℝ) := by exact_mod_cast h1
      rw [h2]; dsimp [Q'Z]; unfold ProperCell.β
      have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
      push_cast; field_simp [hQpos.ne']
    have heps' : eps' = 1 ∨ eps' = -1 := by rcases C.heps with h | h <;> simp [eps', h]
    have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
    have hβ_le : C.β ≤ 1 / 2 := C.props.2.2.2.1
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_pos q0)
    have hd_pos : 0 < (q : ℝ) - C.β := by linarith
    have hB : ∀ z ∈ S, z ≤ C.α / ((q : ℝ) - C.β + 1) := by
      rintro z ⟨t, h, hs, hc, hfl, hev⟩
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hrem : realRem t h = C.α - ((q : ℝ) - C.β) * h := by
        rw [realRem_eq_sub_floor_mul, hfl, hc.2.2]; ring
      have hlt : realRem t h < h := (realRem_bounds (mem_Jstar_Ioo hs.1).1.le hs.2.1).2
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hS : ∀ z ∈ S, 0 < z ∧ z < (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * z ∧
        (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * z < 1 := by
      rintro z ⟨t, h, hs, hc, hfl, hev⟩
      have ⟨hs', _⟩ := evalMove_safe hs hev
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hz_eq : realRem t h = C.α - ((q : ℝ) - C.β) * h := by
        rw [realRem_eq_sub_floor_mul, hfl, hc.2.2]; ring
      have ht_eq : t = (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * realRem t h := by
        have hQ'pos : (0 : ℝ) < (Q' : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hQ')
        have hQt : (C.Q : ℝ) * t = (C.P : ℝ) + (C.eps : ℝ) * h := by
          have hct := hc.2.2; unfold ProperCell.α ProperCell.β at hct
          field_simp [hQpos.ne'] at hct; linarith
        have hQ'Zeq : (Q' : ℝ) = (C.Q : ℝ) * (q : ℝ) - (C.eps : ℝ) := by
          have h1 : (Q' : ℤ) = Q'Z := Int.toNat_of_nonneg (by omega)
          have h2 : (Q' : ℝ) = (Q'Z : ℝ) := by exact_mod_cast h1
          rw [h2]; dsimp [Q'Z]; push_cast; ring
        have hz_raw : realRem t h = t - (q : ℝ) * h := by rw [realRem_eq_sub_floor_mul, hfl]
        have hpoly : (Q' : ℝ) * t = (P' : ℝ) + (eps' : ℝ) * realRem t h := by
          rw [hQ'Zeq, hz_raw]; dsimp [P', eps']; push_cast; nlinarith
        field_simp [hQ'pos.ne']; linarith
      rw [← ht_eq]
      exact ⟨hs'.2.1, hs'.2.2.1, (mem_Jstar_Ioo hs'.1).2⟩
    some (ProperCell.ofWitnessSet P' Q' hQ' eps' heps' S hne (C.α / ((q : ℝ) - C.β + 1)) hB hS).1
  else none

noncomputable def coverB (C : ProperCell) : CellCover :=
  ⟨branchB C⟩

lemma covers_coverB {C : ProperCell} {t h h' : ℝ}
    (hs : SafeModulus t h) (hc : C.contains t h) (hev : evalMove .B t h = some h') :
    (coverB C).covers t h' := by
  have h1t : 1 < t / h := (one_lt_div hs.2.1).2 hs.2.2.1
  set q : ℕ := Nat.floor (t / h)
  have hq1 : 1 ≤ q := (Nat.one_le_floor_iff _).2 h1t.le
  refine ⟨q - 1, ?_⟩
  have hqeq : q - 1 + 1 = q := by omega
  let S : Set ℝ := {z : ℝ | ∃ t0 h0, SafeModulus t0 h0 ∧ C.contains t0 h0 ∧
      Nat.floor (t0 / h0) = q - 1 + 1 ∧ evalMove .B t0 h0 = some z}
  have hmem : h' ∈ S := ⟨t, h, hs, hc, hqeq.symm, hev⟩
  have hne : S.Nonempty := ⟨h', hmem⟩
  unfold coverB branchB
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  refine ⟨_, rfl, ?_⟩
  have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
  have hβ_le : C.β ≤ 1 / 2 := C.props.2.2.2.1
  have hq1R : (1 : ℝ) ≤ ((q - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (q - 1))
  have hd_pos : 0 < ((q - 1 + 1 : ℕ) : ℝ) - C.β := by linarith
  have hQ'Z : (1 : ℤ) ≤ (C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps :=
    cell_Q_mul_sub_eps_pos C (Nat.succ_pos (q - 1))
  have hQ'eq : ((((C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps).toNat : ℕ) : ℝ) =
      (C.Q : ℝ) * (((q - 1 + 1 : ℕ) : ℝ) - C.β) := by
    have h1 : (((C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps).toNat : ℤ) =
        (C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps := Int.toNat_of_nonneg (by omega)
    have h2 : ((((C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps).toNat : ℕ) : ℝ) =
        (((C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps : ℤ) : ℝ) := by exact_mod_cast h1
    rw [h2]; unfold ProperCell.β; push_cast; field_simp [hQpos.ne']
  have hflq : Nat.floor (t / h) = q - 1 + 1 := hqeq.symm
  have hz_eq : h' = C.α - (((q - 1 + 1 : ℕ) : ℝ) - C.β) * h := by
    unfold evalMove at hev
    simp only [not_le.2 hs.2.1, ↓reduceIte] at hev
    split_ifs at hev with hr
    simp only [Option.some.injEq] at hev; subst hev
    rw [realRem_eq_sub_floor_mul, hflq, hc.2.2]; ring
  have ht_eq : t = (((C.P * ((q - 1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) /
      ((((C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps).toNat : ℕ) : ℝ)) +
      (((-C.eps : ℤ) : ℝ) /
      ((((C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps).toNat : ℕ) : ℝ)) * h' := by
    have hQ'pos : (0 : ℝ) < ((((C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps).toNat : ℕ) : ℝ) := by
      rw [hQ'eq]; exact mul_pos hQpos hd_pos
    have hQt : (C.Q : ℝ) * t = (C.P : ℝ) + (C.eps : ℝ) * h := by
      have hct := hc.2.2; unfold ProperCell.α ProperCell.β at hct
      field_simp [hQpos.ne'] at hct; linarith
    have hQ'Zeq : ((((C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps).toNat : ℕ) : ℝ) =
        (C.Q : ℝ) * ((q - 1 + 1 : ℕ) : ℝ) - (C.eps : ℝ) := by
      have h1 : (((C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps).toNat : ℤ) =
          (C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps := Int.toNat_of_nonneg (by omega)
      have h2 : ((((C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps).toNat : ℕ) : ℝ) =
          (((C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps : ℤ) : ℝ) := by exact_mod_cast h1
      rw [h2]; push_cast; ring
    have hz_raw : h' = t - ((q - 1 + 1 : ℕ) : ℝ) * h := by
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      rw [realRem_eq_sub_floor_mul, hflq]
    have hpoly : ((((C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps).toNat : ℕ) : ℝ) * t =
        ((C.P * ((q - 1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) + ((-C.eps : ℤ) : ℝ) * h' := by
      rw [hQ'Zeq, hz_raw]; push_cast; nlinarith
    field_simp [hQ'pos.ne']; linarith
  rw [ht_eq]
  exact (ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _).2.2.2.2.2.2 h' hmem

lemma totalCap_coverB_le (C : ProperCell) :
    (coverB C).totalCap ≤ 12 * ENNReal.ofReal C.cap := by
  unfold CellCover.totalCap coverB
  have hprops := C.props
  have hα_pos : 0 < C.α := hprops.1
  have hβ1 : -1 ≤ C.β := hprops.2.2.1
  have hβ2 : C.β ≤ 1 / 2 := hprops.2.2.2.1
  have hterm : ∀ q0 : ℕ,
      optCap (branchB C q0) ≤
        ENNReal.ofReal |C.β| *
          (if C.α / (((q0 + 1 : ℕ) : ℝ) - C.β + 1) < C.L then
            ENNReal.ofReal ((1 / (((q0 + 1 : ℕ) : ℝ) - C.β)) *
              Real.sqrt (C.α / (((q0 + 1 : ℕ) : ℝ) - C.β + 1)))
          else 0) := by
    intro q0
    unfold branchB
    dsimp only
    split_ifs with hne hcond
    · simp only [optCap]
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      set res := ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _
      have ⟨_, hQeq, _, _, hLle, _⟩ := res.2
      have hcap := ProperCell.cap_le_of_params hLle
      have hQ'Z : (1 : ℤ) ≤ (C.Q : ℤ) * ((q0 + 1 : ℕ) : ℤ) - C.eps :=
        cell_Q_mul_sub_eps_pos C (Nat.succ_pos q0)
      have hQ'eq : (res.1.Q : ℝ) = (C.Q : ℝ) * (((q0 + 1 : ℕ) : ℝ) - C.β) := by
        rw [hQeq]
        have h1 : (((C.Q : ℤ) * ((q0 + 1 : ℕ) : ℤ) - C.eps).toNat : ℤ) =
            (C.Q : ℤ) * ((q0 + 1 : ℕ) : ℤ) - C.eps := Int.toNat_of_nonneg (by omega)
        have h2 : ((((C.Q : ℤ) * ((q0 + 1 : ℕ) : ℤ) - C.eps).toNat : ℕ) : ℝ) =
            (((C.Q : ℤ) * ((q0 + 1 : ℕ) : ℤ) - C.eps : ℤ) : ℝ) := by exact_mod_cast h1
        rw [h2]; unfold ProperCell.β; push_cast; field_simp [C.Q_pos.ne']
      rw [hQ'eq] at hcap
      rw [C.abs_beta]
      calc res.1.cap ≤ (1 / ((C.Q : ℝ) * (((q0 + 1 : ℕ) : ℝ) - C.β))) *
              Real.sqrt (C.α / (((q0 + 1 : ℕ) : ℝ) - C.β + 1)) := hcap
        _ = 1 / (C.Q : ℝ) * (1 / (((q0 + 1 : ℕ) : ℝ) - C.β) *
              Real.sqrt (C.α / (((q0 + 1 : ℕ) : ℝ) - C.β + 1))) := by simp only [one_div, mul_inv]; ring
    · exfalso
      apply hcond
      rcases hne with ⟨z, t, h, hs, hc, hfl, hev⟩
      have hqlt : t / h < ((q0 + 1 : ℕ) : ℝ) + 1 := by
        rw [← hfl]; exact Nat.lt_floor_add_one (t / h)
      have h1 : C.α < (((q0 + 1 : ℕ) : ℝ) - C.β + 1) * h := by
        have htlt : t < (((q0 + 1 : ℕ) : ℝ) + 1) * h := (div_lt_iff₀ hs.2.1).1 hqlt
        linarith [hc.2.2]
      have hden : 0 < ((q0 + 1 : ℕ) : ℝ) - C.β + 1 := by
        have : (1 : ℝ) ≤ ((q0 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos q0)
        linarith
      have h2 : C.α / (((q0 + 1 : ℕ) : ℝ) - C.β + 1) < h := (div_lt_iff₀ hden).2 (by linarith)
      exact lt_of_lt_of_le h2 hc.2.1
    · simp [optCap]
    · simp [optCap]
  refine le_trans (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left]
  have hsum := sum_AB_cap_le hα_pos C.hLpos hβ1 hβ2
  have hmul : ENNReal.ofReal |C.β| *
      (∑' q : ℕ, if C.α / (((q + 1 : ℕ) : ℝ) - C.β + 1) < C.L then
        ENNReal.ofReal ((1 / (((q + 1 : ℕ) : ℝ) - C.β)) * Real.sqrt (C.α / (((q + 1 : ℕ) : ℝ) - C.β + 1)))
      else 0) ≤ ENNReal.ofReal |C.β| * ENNReal.ofReal (12 * Real.sqrt C.L) := by
    gcongr
  refine le_trans hmul ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), show (12 : ℝ≥0∞) = ENNReal.ofReal 12 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  unfold ProperCell.cap; linarith

/-! ### Move C: `h' = realRem h (realRem 1 h)`, multiplier `≤ 48` -/

noncomputable def branchC (C : ProperCell) (pq : ℕ × ℕ) : Option ProperCell :=
  let p : ℕ := pq.1 + 1
  let q : ℕ := pq.2 + 1
  let P' : ℤ := C.P * ((1 + p * q : ℕ) : ℤ) + C.eps * (p : ℤ)
  let Q' : ℕ := C.Q * (1 + p * q)
  let eps' : ℤ := C.eps
  let S : Set ℝ := {z : ℝ | ∃ t h, SafeModulus t h ∧ C.contains t h ∧
      0 < realRem 1 h ∧ Nat.floor (1 / h) = q ∧ Nat.floor (h / realRem 1 h) = p ∧
      evalMove .C t h = some z}
  if hne : S.Nonempty then
    have hQ' : 1 ≤ Q' := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one C.hQ) (Nat.succ_pos _)
    have heps' : eps' = 1 ∨ eps' = -1 := C.heps
    have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.succ_pos pq.1)
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.succ_pos pq.2)
    have hden_pos : (0 : ℝ) < 1 + (p : ℝ) * (q : ℝ) := by positivity
    have hB : ∀ z ∈ S, z ≤ 1 / (1 + ((p : ℝ) + 1) * (q : ℝ)) := by
      rintro z ⟨t, h, hs, _, hu_pos, hflq, hflp, hev⟩
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, not_le.2 hu_pos, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hu_eq : realRem 1 h = 1 - (q : ℝ) * h := by
        rw [realRem_eq_sub_floor_mul, hflq]
      have hz_eq : realRem h (realRem 1 h) = h - (p : ℝ) * realRem 1 h := by
        rw [realRem_eq_sub_floor_mul, hflp]
      have hlt : realRem h (realRem 1 h) < realRem 1 h :=
        (realRem_bounds hs.2.1.le hu_pos).2
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hS : ∀ z ∈ S, 0 < z ∧ z < (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * z ∧
        (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * z < 1 := by
      rintro z ⟨t, h, hs, hc, hu_pos, hflq, hflp, hev⟩
      have ⟨hs', _⟩ := evalMove_safe hs hev
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, not_le.2 hu_pos, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hu_eq : realRem 1 h = 1 - (q : ℝ) * h := by
        rw [realRem_eq_sub_floor_mul, hflq]
      have hz_eq : realRem h (realRem 1 h) = (1 + (p : ℝ) * (q : ℝ)) * h - (p : ℝ) := by
        rw [realRem_eq_sub_floor_mul, hflp, hu_eq]; ring
      have ht_eq : t = (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * realRem h (realRem 1 h) := by
        have hh_eq : h = ((p : ℝ) + realRem h (realRem 1 h)) / (1 + (p : ℝ) * (q : ℝ)) := by
          rw [eq_div_iff hden_pos.ne']; linarith
        have hct : t = (C.P : ℝ) / (C.Q : ℝ) + ((C.eps : ℝ) / (C.Q : ℝ)) * h := hc.2.2
        rw [hh_eq] at hct
        dsimp [P', Q', eps']; push_cast
        rw [hct]; field_simp [hQpos.ne', hden_pos.ne']; ring
      rw [← ht_eq]
      exact ⟨hs'.2.1, hs'.2.2.1, (mem_Jstar_Ioo hs'.1).2⟩
    some (ProperCell.ofWitnessSet P' Q' hQ' eps' heps' S hne (1 / (1 + ((p : ℝ) + 1) * (q : ℝ))) hB hS).1
  else none

noncomputable def coverC (C : ProperCell) : CellCover :=
  CellCover.ofProd (branchC C)

lemma covers_coverC {C : ProperCell} {t h h' : ℝ}
    (hs : SafeModulus t h) (hc : C.contains t h) (hev : evalMove .C t h = some h') :
    (coverC C).covers t h' := by
  have hu_pos : 0 < realRem 1 h := by
    unfold evalMove at hev
    simp only [not_le.2 hs.2.1, ↓reduceIte] at hev
    by_contra hle; push Not at hle; simp [hle] at hev
  have hu_lt : realRem 1 h < h := (realRem_bounds (x := 1) (by norm_num) hs.2.1).2
  have hhlt1 : h < 1 := lt_trans hs.2.2.1 (mem_Jstar_Ioo hs.1).2
  set q : ℕ := Nat.floor (1 / h)
  set p : ℕ := Nat.floor (h / realRem 1 h)
  have hq1 : 1 ≤ q := (Nat.one_le_floor_iff _).2 ((one_lt_div hs.2.1).2 hhlt1).le
  have hp1 : 1 ≤ p := (Nat.one_le_floor_iff _).2 ((one_lt_div hu_pos).2 hu_lt).le
  unfold coverC
  rw [CellCover.covers_ofProd]
  refine ⟨(p - 1, q - 1), ?_⟩
  have hpeq : p - 1 + 1 = p := by omega
  have hqeq : q - 1 + 1 = q := by omega
  let S : Set ℝ := {z : ℝ | ∃ t0 h0, SafeModulus t0 h0 ∧ C.contains t0 h0 ∧
      0 < realRem 1 h0 ∧ Nat.floor (1 / h0) = q - 1 + 1 ∧
      Nat.floor (h0 / realRem 1 h0) = p - 1 + 1 ∧ evalMove .C t0 h0 = some z}
  have hmem : h' ∈ S := ⟨t, h, hs, hc, hu_pos, hqeq.symm, hpeq.symm, hev⟩
  have hne : S.Nonempty := ⟨h', hmem⟩
  unfold branchC
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  refine ⟨_, rfl, ?_⟩
  have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
  have hpR : (0 : ℝ) < ((p - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (p - 1))
  have hqR : (0 : ℝ) < ((q - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (q - 1))
  have hden_pos : (0 : ℝ) < 1 + ((p - 1 + 1 : ℕ) : ℝ) * ((q - 1 + 1 : ℕ) : ℝ) := by positivity
  have hflq : Nat.floor (1 / h) = q - 1 + 1 := hqeq.symm
  have hflp : Nat.floor (h / realRem 1 h) = p - 1 + 1 := hpeq.symm
  have hu_eq : realRem 1 h = 1 - ((q - 1 + 1 : ℕ) : ℝ) * h := by
    rw [realRem_eq_sub_floor_mul, hflq]
  have hz_eq : h' = (1 + ((p - 1 + 1 : ℕ) : ℝ) * ((q - 1 + 1 : ℕ) : ℝ)) * h - ((p - 1 + 1 : ℕ) : ℝ) := by
    unfold evalMove at hev
    simp only [not_le.2 hs.2.1, not_le.2 hu_pos, ↓reduceIte] at hev
    split_ifs at hev with hr
    simp only [Option.some.injEq] at hev; subst hev
    rw [realRem_eq_sub_floor_mul, hflp, hu_eq]; ring
  have ht_eq : t = (((C.P * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) + C.eps * ((p - 1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) /
      ((C.Q * (1 + (p - 1 + 1) * (q - 1 + 1)) : ℕ) : ℝ)) +
      ((C.eps : ℝ) / ((C.Q * (1 + (p - 1 + 1) * (q - 1 + 1)) : ℕ) : ℝ)) * h' := by
    have hh_eq : h = (((p - 1 + 1 : ℕ) : ℝ) + h') / (1 + ((p - 1 + 1 : ℕ) : ℝ) * ((q - 1 + 1 : ℕ) : ℝ)) := by
      rw [eq_div_iff hden_pos.ne']; linarith
    have hct : t = (C.P : ℝ) / (C.Q : ℝ) + ((C.eps : ℝ) / (C.Q : ℝ)) * h := hc.2.2
    rw [hh_eq] at hct
    rw [hct]; push_cast; field_simp [hQpos.ne', hden_pos.ne']; ring
  rw [ht_eq]
  exact (ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _).2.2.2.2.2.2 h' hmem

lemma totalCap_coverC_le (C : ProperCell) :
    (coverC C).totalCap ≤ 48 * ENNReal.ofReal C.cap := by
  unfold coverC
  rw [CellCover.totalCap_ofProd]
  have hterm : ∀ pq : ℕ × ℕ,
      optCap (branchC C pq) ≤
        ENNReal.ofReal |C.β| *
          (let pR : ℝ := ((pq.1 + 1 : ℕ) : ℝ)
           let d : ℝ := ((pq.2 + 1 : ℕ) : ℝ) - 0
           if pR * 1 / (1 + pR * d) < C.L then
             ENNReal.ofReal ((1 / (1 + pR * d)) * Real.sqrt (1 / (1 + (pR + 1) * d)))
           else 0) := by
    intro pq
    unfold branchC
    dsimp only
    split_ifs with hne hcond
    · simp only [optCap]
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      set res := ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _
      have ⟨_, hQeq, _, _, hLle, _⟩ := res.2
      have hcap := ProperCell.cap_le_of_params hLle
      have hQcast : (res.1.Q : ℝ) = (C.Q : ℝ) * (1 + ((pq.1 + 1 : ℕ) : ℝ) * ((pq.2 + 1 : ℕ) : ℝ)) := by
        rw [hQeq, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      rw [hQcast] at hcap
      rw [C.abs_beta]
      calc res.1.cap ≤ (1 / ((C.Q : ℝ) * (1 + ((pq.1 + 1 : ℕ) : ℝ) * ((pq.2 + 1 : ℕ) : ℝ)))) *
              Real.sqrt (1 / (1 + (((pq.1 + 1 : ℕ) : ℝ) + 1) * ((pq.2 + 1 : ℕ) : ℝ))) := hcap
        _ = 1 / (C.Q : ℝ) * ((1 / (1 + ((pq.1 + 1 : ℕ) : ℝ) * (((pq.2 + 1 : ℕ) : ℝ) - 0))) *
              Real.sqrt (1 / (1 + (((pq.1 + 1 : ℕ) : ℝ) + 1) * (((pq.2 + 1 : ℕ) : ℝ) - 0)))) := by
            simp only [one_div, mul_inv, sub_zero]; ring
    · exfalso
      apply hcond
      rcases hne with ⟨z, t, h, hs, hc, hu_pos, hflq, hflp, hev⟩
      have ⟨hs', _⟩ := evalMove_safe hs hev
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, not_le.2 hu_pos, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hu_eq : realRem 1 h = 1 - ((pq.2 + 1 : ℕ) : ℝ) * h := by
        rw [realRem_eq_sub_floor_mul, hflq]
      have hz_eq : realRem h (realRem 1 h) =
          (1 + ((pq.1 + 1 : ℕ) : ℝ) * ((pq.2 + 1 : ℕ) : ℝ)) * h - ((pq.1 + 1 : ℕ) : ℝ) := by
        rw [realRem_eq_sub_floor_mul, hflp, hu_eq]; ring
      have hz_pos : 0 < realRem h (realRem 1 h) := hs'.2.1
      have hden : (0 : ℝ) < 1 + ((pq.1 + 1 : ℕ) : ℝ) * (((pq.2 + 1 : ℕ) : ℝ) - 0) := by
        have hpR : (0 : ℝ) < ((pq.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos pq.1)
        have hqR : (0 : ℝ) < ((pq.2 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos pq.2)
        linarith [mul_pos hpR hqR]
      have hlt : ((pq.1 + 1 : ℕ) : ℝ) * 1 / (1 + ((pq.1 + 1 : ℕ) : ℝ) * (((pq.2 + 1 : ℕ) : ℝ) - 0)) < h := by
        rw [div_lt_iff₀ hden]; linarith
      exact lt_of_lt_of_le hlt hc.2.1
    · simp [optCap]
    · simp [optCap]
  refine le_trans (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left]
  have hsum := sum_CD_cap_le (α := 1) (β := 0) (L := C.L) (by norm_num) C.hLpos (by norm_num) (by norm_num)
  calc ENNReal.ofReal |C.β| *
        (∑' pq : ℕ × ℕ,
          let pR : ℝ := ((pq.1 + 1 : ℕ) : ℝ)
          let d : ℝ := ((pq.2 + 1 : ℕ) : ℝ) - 0
          if pR * 1 / (1 + pR * d) < C.L then
            ENNReal.ofReal ((1 / (1 + pR * d)) * Real.sqrt (1 / (1 + (pR + 1) * d)))
          else 0)
      ≤ ENNReal.ofReal |C.β| * ENNReal.ofReal (48 * Real.sqrt C.L) := by gcongr
    _ = ENNReal.ofReal (|C.β| * (48 * Real.sqrt C.L)) := (ENNReal.ofReal_mul (abs_nonneg _)).symm
    _ ≤ 48 * ENNReal.ofReal C.cap := by
        rw [show (48 : ℝ≥0∞) = ENNReal.ofReal 48 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        unfold ProperCell.cap; linarith

/-! ### Move D: `h' = realRem h (realRem t h)`, multiplier `≤ 48` -/

noncomputable def branchD (C : ProperCell) (pq : ℕ × ℕ) : Option ProperCell :=
  let p : ℕ := pq.1 + 1
  let q : ℕ := pq.2 + 1
  let P' : ℤ := C.P * ((1 + p * q : ℕ) : ℤ)
  let Q'Z : ℤ := (C.Q : ℤ) * ((1 + p * q : ℕ) : ℤ) - C.eps * (p : ℤ)
  let Q' : ℕ := Q'Z.toNat
  let eps' : ℤ := C.eps
  let S : Set ℝ := {z : ℝ | ∃ t h, SafeModulus t h ∧ C.contains t h ∧
      0 < realRem t h ∧ Nat.floor (t / h) = q ∧ Nat.floor (h / realRem t h) = p ∧
      evalMove .D t h = some z}
  if hne : S.Nonempty then
    have hQsub : (1 : ℤ) ≤ (C.Q : ℤ) * (q : ℤ) - C.eps := cell_Q_mul_sub_eps_pos C (Nat.succ_pos pq.2)
    have hQ'Z : (1 : ℤ) ≤ Q'Z := by
      dsimp [Q'Z]
      have hQ1 : (1 : ℤ) ≤ (C.Q : ℤ) := by exact_mod_cast C.hQ
      have hp1 : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Nat.succ_pos pq.1)
      nlinarith
    have hQ' : 1 ≤ Q' := by dsimp [Q']; omega
    have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
    have hβ_le : C.β ≤ 1 / 2 := C.props.2.2.2.1
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.succ_pos pq.1)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_pos pq.2)
    have hd_pos : 0 < (q : ℝ) - C.β := by linarith
    have hden_pos : 0 < 1 + (p : ℝ) * ((q : ℝ) - C.β) := by positivity
    have hQ'eq : (Q' : ℝ) = (C.Q : ℝ) * (1 + (p : ℝ) * ((q : ℝ) - C.β)) := by
      have h1 : (Q' : ℤ) = Q'Z := Int.toNat_of_nonneg (by omega)
      have h2 : (Q' : ℝ) = (Q'Z : ℝ) := by exact_mod_cast h1
      rw [h2]; dsimp [Q'Z]; unfold ProperCell.β
      push_cast; field_simp [hQpos.ne']; ring
    have heps' : eps' = 1 ∨ eps' = -1 := C.heps
    have hB : ∀ z ∈ S, z ≤ C.α / (1 + ((p : ℝ) + 1) * ((q : ℝ) - C.β)) := by
      rintro z ⟨t, h, hs, hc, hv_pos, hflq, hflp, hev⟩
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, not_le.2 hv_pos, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hv_eq : realRem t h = C.α - ((q : ℝ) - C.β) * h := by
        rw [realRem_eq_sub_floor_mul, hflq, hc.2.2]; ring
      have hz_eq : realRem h (realRem t h) = h - (p : ℝ) * realRem t h := by
        rw [realRem_eq_sub_floor_mul, hflp]
      have hlt : realRem h (realRem t h) < realRem t h :=
        (realRem_bounds hs.2.1.le hv_pos).2
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hS : ∀ z ∈ S, 0 < z ∧ z < (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * z ∧
        (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * z < 1 := by
      rintro z ⟨t, h, hs, hc, hv_pos, hflq, hflp, hev⟩
      have ⟨hs', _⟩ := evalMove_safe hs hev
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, not_le.2 hv_pos, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hv_eq : realRem t h = C.α - ((q : ℝ) - C.β) * h := by
        rw [realRem_eq_sub_floor_mul, hflq, hc.2.2]; ring
      have hz_eq : realRem h (realRem t h) =
          (1 + (p : ℝ) * ((q : ℝ) - C.β)) * h - (p : ℝ) * C.α := by
        rw [realRem_eq_sub_floor_mul, hflp, hv_eq]; ring
      have ht_eq : t = (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * realRem h (realRem t h) := by
        have hQ'pos : (0 : ℝ) < (Q' : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hQ')
        have hQt : (C.Q : ℝ) * t = (C.P : ℝ) + (C.eps : ℝ) * h := by
          have hct := hc.2.2; unfold ProperCell.α ProperCell.β at hct
          field_simp [hQpos.ne'] at hct; linarith
        have hQ'Zeq : (Q' : ℝ) = (C.Q : ℝ) * (1 + (p : ℝ) * (q : ℝ)) - (C.eps : ℝ) * (p : ℝ) := by
          have h1 : (Q' : ℤ) = Q'Z := Int.toNat_of_nonneg (by omega)
          have h2 : (Q' : ℝ) = (Q'Z : ℝ) := by exact_mod_cast h1
          rw [h2]; dsimp [Q'Z]; push_cast; ring
        have hv_raw : realRem t h = t - (q : ℝ) * h := by rw [realRem_eq_sub_floor_mul, hflq]
        have hz_raw : realRem h (realRem t h) = h - (p : ℝ) * (t - (q : ℝ) * h) := by
          rw [realRem_eq_sub_floor_mul, hflp, hv_raw]
        have hpoly : (Q' : ℝ) * t = (P' : ℝ) + (eps' : ℝ) * realRem h (realRem t h) := by
          rw [hQ'Zeq, hz_raw]; dsimp [P', eps']; push_cast
          linear_combination (1 + (p : ℝ) * (q : ℝ)) * hQt
        field_simp [hQ'pos.ne']; linarith
      rw [← ht_eq]
      exact ⟨hs'.2.1, hs'.2.2.1, (mem_Jstar_Ioo hs'.1).2⟩
    some (ProperCell.ofWitnessSet P' Q' hQ' eps' heps' S hne
      (C.α / (1 + ((p : ℝ) + 1) * ((q : ℝ) - C.β))) hB hS).1
  else none

noncomputable def coverD (C : ProperCell) : CellCover :=
  CellCover.ofProd (branchD C)

lemma covers_coverD {C : ProperCell} {t h h' : ℝ}
    (hs : SafeModulus t h) (hc : C.contains t h) (hev : evalMove .D t h = some h') :
    (coverD C).covers t h' := by
  have hv_pos : 0 < realRem t h := by
    unfold evalMove at hev
    simp only [not_le.2 hs.2.1, ↓reduceIte] at hev
    by_contra hle; push Not at hle; simp [hle] at hev
  have hv_lt : realRem t h < h := (realRem_bounds (mem_Jstar_Ioo hs.1).1.le hs.2.1).2
  set q : ℕ := Nat.floor (t / h)
  set p : ℕ := Nat.floor (h / realRem t h)
  have hq1 : 1 ≤ q := (Nat.one_le_floor_iff _).2 ((one_lt_div hs.2.1).2 hs.2.2.1).le
  have hp1 : 1 ≤ p := (Nat.one_le_floor_iff _).2 ((one_lt_div hv_pos).2 hv_lt).le
  unfold coverD
  rw [CellCover.covers_ofProd]
  refine ⟨(p - 1, q - 1), ?_⟩
  have hpeq : p - 1 + 1 = p := by omega
  have hqeq : q - 1 + 1 = q := by omega
  let S : Set ℝ := {z : ℝ | ∃ t0 h0, SafeModulus t0 h0 ∧ C.contains t0 h0 ∧
      0 < realRem t0 h0 ∧ Nat.floor (t0 / h0) = q - 1 + 1 ∧
      Nat.floor (h0 / realRem t0 h0) = p - 1 + 1 ∧ evalMove .D t0 h0 = some z}
  have hmem : h' ∈ S := ⟨t, h, hs, hc, hv_pos, hqeq.symm, hpeq.symm, hev⟩
  have hne : S.Nonempty := ⟨h', hmem⟩
  unfold branchD
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  refine ⟨_, rfl, ?_⟩
  have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
  have hβ_le : C.β ≤ 1 / 2 := C.props.2.2.2.1
  have hp1R : (1 : ℝ) ≤ ((p - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (p - 1))
  have hq1R : (1 : ℝ) ≤ ((q - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (q - 1))
  have hd_pos : 0 < ((q - 1 + 1 : ℕ) : ℝ) - C.β := by linarith
  have hden_pos : 0 < 1 + ((p - 1 + 1 : ℕ) : ℝ) * (((q - 1 + 1 : ℕ) : ℝ) - C.β) := by positivity
  have hQsub : (1 : ℤ) ≤ (C.Q : ℤ) * ((q - 1 + 1 : ℕ) : ℤ) - C.eps :=
    cell_Q_mul_sub_eps_pos C (Nat.succ_pos (q - 1))
  have hQ'Z : (1 : ℤ) ≤ (C.Q : ℤ) * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) - C.eps * ((p - 1 + 1 : ℕ) : ℤ) := by
    push_cast at hQsub ⊢
    have hQ1 : (1 : ℤ) ≤ (C.Q : ℤ) := by exact_mod_cast C.hQ
    have hp1Z : (1 : ℤ) ≤ ((p - 1 + 1 : ℕ) : ℤ) := by exact_mod_cast (Nat.succ_pos (p - 1))
    push_cast at hp1Z
    nlinarith
  have hQ'eq : ((((C.Q : ℤ) * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) -
      C.eps * ((p - 1 + 1 : ℕ) : ℤ)).toNat : ℕ) : ℝ) =
      (C.Q : ℝ) * (1 + ((p - 1 + 1 : ℕ) : ℝ) * (((q - 1 + 1 : ℕ) : ℝ) - C.β)) := by
    have h1 : (((C.Q : ℤ) * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) -
        C.eps * ((p - 1 + 1 : ℕ) : ℤ)).toNat : ℤ) =
        (C.Q : ℤ) * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) - C.eps * ((p - 1 + 1 : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    have h2 : ((((C.Q : ℤ) * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) -
        C.eps * ((p - 1 + 1 : ℕ) : ℤ)).toNat : ℕ) : ℝ) =
        (((C.Q : ℤ) * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) - C.eps * ((p - 1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast h1
    rw [h2]; unfold ProperCell.β; push_cast; field_simp [hQpos.ne']; ring
  have hflq : Nat.floor (t / h) = q - 1 + 1 := hqeq.symm
  have hflp : Nat.floor (h / realRem t h) = p - 1 + 1 := hpeq.symm
  have hv_eq : realRem t h = C.α - (((q - 1 + 1 : ℕ) : ℝ) - C.β) * h := by
    rw [realRem_eq_sub_floor_mul, hflq, hc.2.2]; ring
  have hz_eq : h' = (1 + ((p - 1 + 1 : ℕ) : ℝ) * (((q - 1 + 1 : ℕ) : ℝ) - C.β)) * h -
      ((p - 1 + 1 : ℕ) : ℝ) * C.α := by
    unfold evalMove at hev
    simp only [not_le.2 hs.2.1, not_le.2 hv_pos, ↓reduceIte] at hev
    split_ifs at hev with hr
    simp only [Option.some.injEq] at hev; subst hev
    rw [realRem_eq_sub_floor_mul, hflp, hv_eq]; ring
  have ht_eq : t = (((C.P * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) : ℤ) : ℝ) /
      ((((C.Q : ℤ) * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) -
        C.eps * ((p - 1 + 1 : ℕ) : ℤ)).toNat : ℕ) : ℝ)) +
      ((C.eps : ℝ) /
      ((((C.Q : ℤ) * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) -
        C.eps * ((p - 1 + 1 : ℕ) : ℤ)).toNat : ℕ) : ℝ)) * h' := by
    have hQ'pos : (0 : ℝ) < ((((C.Q : ℤ) * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) -
        C.eps * ((p - 1 + 1 : ℕ) : ℤ)).toNat : ℕ) : ℝ) := by
      rw [hQ'eq]; exact mul_pos hQpos hden_pos
    have hQt : (C.Q : ℝ) * t = (C.P : ℝ) + (C.eps : ℝ) * h := by
      have hct := hc.2.2; unfold ProperCell.α ProperCell.β at hct
      field_simp [hQpos.ne'] at hct; linarith
    have hQ'Zeq : ((((C.Q : ℤ) * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) -
        C.eps * ((p - 1 + 1 : ℕ) : ℤ)).toNat : ℕ) : ℝ) =
        (C.Q : ℝ) * (1 + ((p - 1 + 1 : ℕ) : ℝ) * ((q - 1 + 1 : ℕ) : ℝ)) -
        (C.eps : ℝ) * ((p - 1 + 1 : ℕ) : ℝ) := by
      have h1 : (((C.Q : ℤ) * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) -
          C.eps * ((p - 1 + 1 : ℕ) : ℤ)).toNat : ℤ) =
          (C.Q : ℤ) * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) - C.eps * ((p - 1 + 1 : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (by omega)
      have h2 : ((((C.Q : ℤ) * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) -
          C.eps * ((p - 1 + 1 : ℕ) : ℤ)).toNat : ℕ) : ℝ) =
          (((C.Q : ℤ) * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) - C.eps * ((p - 1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast h1
      rw [h2]; push_cast; ring
    have hv_raw : realRem t h = t - ((q - 1 + 1 : ℕ) : ℝ) * h := by
      rw [realRem_eq_sub_floor_mul, hflq]
    have hz_raw : h' = h - ((p - 1 + 1 : ℕ) : ℝ) * (t - ((q - 1 + 1 : ℕ) : ℝ) * h) := by
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, not_le.2 hv_pos, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      rw [realRem_eq_sub_floor_mul, hflp, hv_raw]
    have hpoly : ((((C.Q : ℤ) * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) -
        C.eps * ((p - 1 + 1 : ℕ) : ℤ)).toNat : ℕ) : ℝ) * t =
        ((C.P * ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℤ) : ℤ) : ℝ) + (C.eps : ℝ) * h' := by
      rw [hQ'Zeq, hz_raw]; push_cast
      linear_combination (1 + (((p - 1 : ℕ) : ℝ) + 1) * (((q - 1 : ℕ) : ℝ) + 1)) * hQt
    field_simp [hQ'pos.ne']; linarith
  rw [ht_eq]
  exact (ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _).2.2.2.2.2.2 h' hmem

lemma totalCap_coverD_le (C : ProperCell) :
    (coverD C).totalCap ≤ 48 * ENNReal.ofReal C.cap := by
  unfold coverD
  rw [CellCover.totalCap_ofProd]
  have hprops := C.props
  have hα_pos : 0 < C.α := hprops.1
  have hβ1 : -1 ≤ C.β := hprops.2.2.1
  have hβ2 : C.β ≤ 1 / 2 := hprops.2.2.2.1
  have hterm : ∀ pq : ℕ × ℕ,
      optCap (branchD C pq) ≤
        ENNReal.ofReal |C.β| *
          (let pR : ℝ := ((pq.1 + 1 : ℕ) : ℝ)
           let d : ℝ := ((pq.2 + 1 : ℕ) : ℝ) - C.β
           if pR * C.α / (1 + pR * d) < C.L then
             ENNReal.ofReal ((1 / (1 + pR * d)) * Real.sqrt (C.α / (1 + (pR + 1) * d)))
           else 0) := by
    intro pq
    unfold branchD
    dsimp only
    split_ifs with hne hcond
    · simp only [optCap]
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      set res := ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _
      have ⟨_, hQeq, _, _, hLle, _⟩ := res.2
      have hcap := ProperCell.cap_le_of_params hLle
      have hQsub : (1 : ℤ) ≤ (C.Q : ℤ) * ((pq.2 + 1 : ℕ) : ℤ) - C.eps :=
        cell_Q_mul_sub_eps_pos C (Nat.succ_pos pq.2)
      have hQ'Z : (1 : ℤ) ≤ (C.Q : ℤ) * ((1 + (pq.1 + 1) * (pq.2 + 1) : ℕ) : ℤ) -
          C.eps * ((pq.1 + 1 : ℕ) : ℤ) := by
        push_cast at hQsub ⊢
        have hQ1 : (1 : ℤ) ≤ (C.Q : ℤ) := by exact_mod_cast C.hQ
        have hp1Z : (1 : ℤ) ≤ ((pq.1 + 1 : ℕ) : ℤ) := by exact_mod_cast (Nat.succ_pos pq.1)
        push_cast at hp1Z
        nlinarith
      have hQ'eq : (res.1.Q : ℝ) =
          (C.Q : ℝ) * (1 + ((pq.1 + 1 : ℕ) : ℝ) * (((pq.2 + 1 : ℕ) : ℝ) - C.β)) := by
        rw [hQeq]
        have h1 : (((C.Q : ℤ) * ((1 + (pq.1 + 1) * (pq.2 + 1) : ℕ) : ℤ) -
            C.eps * ((pq.1 + 1 : ℕ) : ℤ)).toNat : ℤ) =
            (C.Q : ℤ) * ((1 + (pq.1 + 1) * (pq.2 + 1) : ℕ) : ℤ) - C.eps * ((pq.1 + 1 : ℕ) : ℤ) :=
          Int.toNat_of_nonneg (by omega)
        have h2 : ((((C.Q : ℤ) * ((1 + (pq.1 + 1) * (pq.2 + 1) : ℕ) : ℤ) -
            C.eps * ((pq.1 + 1 : ℕ) : ℤ)).toNat : ℕ) : ℝ) =
            (((C.Q : ℤ) * ((1 + (pq.1 + 1) * (pq.2 + 1) : ℕ) : ℤ) -
              C.eps * ((pq.1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
        rw [h2]; unfold ProperCell.β; push_cast; field_simp [C.Q_pos.ne']; ring
      rw [hQ'eq] at hcap
      rw [C.abs_beta]
      calc res.1.cap ≤ (1 / ((C.Q : ℝ) * (1 + ((pq.1 + 1 : ℕ) : ℝ) * (((pq.2 + 1 : ℕ) : ℝ) - C.β)))) *
              Real.sqrt (C.α / (1 + (((pq.1 + 1 : ℕ) : ℝ) + 1) * (((pq.2 + 1 : ℕ) : ℝ) - C.β))) := hcap
        _ = 1 / (C.Q : ℝ) * ((1 / (1 + ((pq.1 + 1 : ℕ) : ℝ) * (((pq.2 + 1 : ℕ) : ℝ) - C.β))) *
              Real.sqrt (C.α / (1 + (((pq.1 + 1 : ℕ) : ℝ) + 1) * (((pq.2 + 1 : ℕ) : ℝ) - C.β)))) := by
            simp only [one_div, mul_inv]; ring
    · exfalso
      apply hcond
      rcases hne with ⟨z, t, h, hs, hc, hv_pos, hflq, hflp, hev⟩
      have ⟨hs', _⟩ := evalMove_safe hs hev
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, not_le.2 hv_pos, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hv_eq : realRem t h = C.α - (((pq.2 + 1 : ℕ) : ℝ) - C.β) * h := by
        rw [realRem_eq_sub_floor_mul, hflq, hc.2.2]; ring
      have hz_eq : realRem h (realRem t h) =
          (1 + ((pq.1 + 1 : ℕ) : ℝ) * (((pq.2 + 1 : ℕ) : ℝ) - C.β)) * h -
          ((pq.1 + 1 : ℕ) : ℝ) * C.α := by
        rw [realRem_eq_sub_floor_mul, hflp, hv_eq]; ring
      have hz_pos : 0 < realRem h (realRem t h) := hs'.2.1
      have hd_pos : 0 < ((pq.2 + 1 : ℕ) : ℝ) - C.β := by
        have : (1 : ℝ) ≤ ((pq.2 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos pq.2)
        linarith
      have hden : 0 < 1 + ((pq.1 + 1 : ℕ) : ℝ) * (((pq.2 + 1 : ℕ) : ℝ) - C.β) := by positivity
      have hlt : ((pq.1 + 1 : ℕ) : ℝ) * C.α /
          (1 + ((pq.1 + 1 : ℕ) : ℝ) * (((pq.2 + 1 : ℕ) : ℝ) - C.β)) < h := by
        rw [div_lt_iff₀ hden]; linarith
      exact lt_of_lt_of_le hlt hc.2.1
    · simp [optCap]
    · simp [optCap]
  refine le_trans (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left]
  have hsum := sum_CD_cap_le hα_pos C.hLpos hβ1 hβ2
  calc ENNReal.ofReal |C.β| *
        (∑' pq : ℕ × ℕ,
          let pR : ℝ := ((pq.1 + 1 : ℕ) : ℝ)
          let d : ℝ := ((pq.2 + 1 : ℕ) : ℝ) - C.β
          if pR * C.α / (1 + pR * d) < C.L then
            ENNReal.ofReal ((1 / (1 + pR * d)) * Real.sqrt (C.α / (1 + (pR + 1) * d)))
          else 0)
      ≤ ENNReal.ofReal |C.β| * ENNReal.ofReal (48 * Real.sqrt C.L) := by gcongr
    _ = ENNReal.ofReal (|C.β| * (48 * Real.sqrt C.L)) := (ENNReal.ofReal_mul (abs_nonneg _)).symm
    _ ≤ 48 * ENNReal.ofReal C.cap := by
        rw [show (48 : ℝ≥0∞) = ENNReal.ofReal 48 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        unfold ProperCell.cap; linarith

/-! ### Cross-move helper lemmas -/

/-- On the exceptional row `(P, Q, eps) = (1, 1, -1)` (`h = 1 - t`), `realRem 1 h = realRem t h`,
so neither `E` nor `F` can produce a positive output. -/
lemma evalMove_EF_exceptional_none {t h : ℝ} (hh0 : 0 < h) (hht : h < t) (hsum : t = 1 - h) :
    evalMove .E t h = none ∧ evalMove .F t h = none := by
  have hdiv : 1 / h = t / h + 1 := by
    rw [hsum]; field_simp [hh0.ne']; ring
  have hfl : Nat.floor (1 / h) = Nat.floor (t / h) + 1 := by
    rw [hdiv, Nat.floor_add_one (div_nonneg (by linarith) hh0.le)]
  have hrem_eq : realRem 1 h = realRem t h := by
    rw [realRem_eq_sub_floor_mul, realRem_eq_sub_floor_mul, hfl, hsum]
    push_cast; ring
  constructor
  · unfold evalMove
    simp only [not_le.2 hh0, ↓reduceIte, hrem_eq]
    split_ifs with hu hr
    · rfl
    · rfl
    · exfalso; exact hr (by rw [realRem_self (lt_of_not_ge hu)])
  · unfold evalMove
    simp only [not_le.2 hh0, ↓reduceIte, hrem_eq]
    split_ifs with hv hr
    · rfl
    · rfl
    · exfalso; exact hr (by rw [realRem_self (lt_of_not_ge hv)])

/-- If a `ProperCell` contains a safe `(t, h)` where `E` or `F` succeeds, then `1/3 ≤ C.α ≤ 7/8`. -/
lemma safe_cell_alpha_bounds_of_EF {C : ProperCell} {t h h' : ℝ}
    (hs : SafeModulus t h) (hc : C.contains t h)
    (hEF : evalMove .E t h = some h' ∨ evalMove .F t h = some h') :
    (1 / 3 : ℝ) ≤ C.α ∧ C.α ≤ 7 / 8 := by
  have ⟨hlow, hhigh⟩ := safe_cell_alpha_bounds hs hc
  refine ⟨hlow, ?_⟩
  rcases hhigh with h78 | ⟨hP, hQ, heps⟩
  · exact h78
  · exfalso
    have ht_eq : t = 1 - h := by
      have hct := hc.2.2
      unfold ProperCell.α ProperCell.β at hct
      rw [hP, hQ, heps] at hct
      norm_num at hct; linarith
    have ⟨hE, hF⟩ := evalMove_EF_exceptional_none hs.2.1 hs.2.2.1 ht_eq
    rcases hEF with h1 | h2
    · rw [hE] at h1; cases h1
    · rw [hF] at h2; cases h2

/-- For a cell with `0 < C.α < 1`, fixed `q = ⌊1/h⌋₊`, and `0 < h < t = C.α + C.β * h`,
`⌊t / h⌋₊` equals either `⌊C.α * q + C.β⌋₊` or `⌊C.α * q + C.β⌋₊ + 1`. -/
lemma quot_t_div_h_two_values {C : ProperCell} {t h : ℝ}
    (hα0 : 0 < C.α) (hα1 : C.α < 1) (hh0 : 0 < h) (hht : h < t) (ht_eq : t = C.α + C.β * h) :
    let q := Nat.floor (1 / h)
    let r0 := Nat.floor (C.α * (q : ℝ) + C.β)
    Nat.floor (t / h) = r0 ∨ Nat.floor (t / h) = r0 + 1 := by
  intro q r0
  have hq_le : (q : ℝ) ≤ 1 / h := Nat.floor_le (div_nonneg (by norm_num) hh0.le)
  have hq_lt : 1 / h < (q : ℝ) + 1 := Nat.lt_floor_add_one (1 / h)
  have hth_eq : t / h = C.α * (1 / h) + C.β := by
    rw [ht_eq]; field_simp [hh0.ne']
  have hlow : C.α * (q : ℝ) + C.β ≤ t / h := by
    rw [hth_eq]; nlinarith
  have hhigh : t / h < C.α * (q : ℝ) + C.β + 1 := by
    rw [hth_eq]; nlinarith
  have hth_gt1 : 1 < t / h := (one_lt_div hh0).2 hht
  have hx_pos : 0 < C.α * (q : ℝ) + C.β := by linarith
  have hr_ge : r0 ≤ Nat.floor (t / h) := Nat.floor_mono hlow
  have hr_lt : Nat.floor (t / h) < r0 + 2 := by
    have h1 : C.α * (q : ℝ) + C.β < (r0 : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : t / h < ((r0 + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact (Nat.floor_lt (by linarith)).2 h2
  omega

/-- Lower bound `q = ⌊1/h⌋₊ ≥ max 1 ⌊1/L⌋₊` whenever `0 < h ≤ L` and `h < 1`. -/
lemma cross_q_ge_min {L h : ℝ} (hh0 : 0 < h) (hhL : h ≤ L) (hh1 : h < 1) :
    max 1 (Nat.floor (1 / L)) ≤ Nat.floor (1 / h) := by
  have h1L : 1 / L ≤ 1 / h := one_div_le_one_div_of_le hh0 hhL
  have hle1 : Nat.floor (1 / L) ≤ Nat.floor (1 / h) := Nat.floor_mono h1L
  have h1h : 1 ≤ Nat.floor (1 / h) := (Nat.one_le_floor_iff _).2 ((one_lt_div hh0).2 hh1).le
  exact max_le h1h hle1

lemma cross_q_min_lower {L : ℝ} :
    1 / (2 * L) ≤ ((max 1 (Nat.floor (1 / L)) : ℕ) : ℝ) := by
  set N := max 1 (Nat.floor (1 / L))
  by_cases h2 : 1 / L < 2
  · have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left 1 (Nat.floor (1 / L)))
    have : 1 / (2 * L) < 1 := by
      rw [show 1 / (2 * L) = (1 / L) / 2 by ring]; linarith
    linarith
  · push Not at h2
    have hfl : 1 / L - 1 < (Nat.floor (1 / L) : ℝ) := by
      have := Nat.lt_floor_add_one (1 / L); linarith
    have hleN : (Nat.floor (1 / L) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right 1 _)
    have : 1 / (2 * L) ≤ 1 / L - 1 := by
      rw [show 1 / (2 * L) = (1 / L) / 2 by ring]; linarith
    linarith

/-- Shared productive double-sum capacity bound for one `b : Bool` half of move E (`K = 8`)
or move F (`K = 336`):
`∑_{j ≥ 0, p ≥ 1} (K / (p * (N + j))) * √(1 / ((N + j) * (p + 1))) ≤ (27 / 2) * K * √L`. -/
lemma sum_EF_half_cap_le {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    let N : ℕ := max 1 (Nat.floor (1 / L))
    (∑' jp : ℕ × ℕ,
      let qR : ℝ := ((N + jp.1 : ℕ) : ℝ)
      let pR : ℝ := ((jp.2 + 1 : ℕ) : ℝ)
      ENNReal.ofReal ((K / (pR * qR)) * Real.sqrt (1 / (qR * (pR + 1))))) ≤
    ENNReal.ofReal ((27 / 2 : ℝ) * K * Real.sqrt L) := by
  intro N
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hterm : ∀ jp : ℕ × ℕ,
      (let qR : ℝ := ((N + jp.1 : ℕ) : ℝ)
       let pR : ℝ := ((jp.2 + 1 : ℕ) : ℝ)
       ENNReal.ofReal ((K / (pR * qR)) * Real.sqrt (1 / (qR * (pR + 1))))) ≤
      ENNReal.ofReal K *
        (ENNReal.ofReal (1 / (((N : ℝ) + (jp.1 : ℝ)) * Real.sqrt ((N : ℝ) + (jp.1 : ℝ)))) *
         ENNReal.ofReal (1 / (((jp.2 + 1 : ℕ) : ℝ) * Real.sqrt ((jp.2 + 1 : ℕ) : ℝ)))) := by
    intro jp
    dsimp only
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    set qR : ℝ := (N : ℝ) + (jp.1 : ℝ)
    set pR : ℝ := ((jp.2 + 1 : ℕ) : ℝ)
    have hqcast : ((N + jp.1 : ℕ) : ℝ) = qR := by dsimp [qR]; push_cast; ring
    rw [hqcast]
    have hqpos : 0 < qR := by dsimp [qR]; positivity
    have hppos : 0 < pR := by dsimp [pR]; exact_mod_cast (Nat.succ_pos jp.2)
    have hsq_le : Real.sqrt (1 / (qR * (pR + 1))) ≤ 1 / (Real.sqrt qR * Real.sqrt pR) := by
      have h1 : 1 / (qR * (pR + 1)) ≤ 1 / (qR * pR) :=
        one_div_le_one_div_of_le (mul_pos hqpos hppos) (by nlinarith)
      calc Real.sqrt (1 / (qR * (pR + 1)))
          ≤ Real.sqrt (1 / (qR * pR)) := Real.sqrt_le_sqrt h1
        _ = 1 / Real.sqrt (qR * pR) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
        _ = 1 / (Real.sqrt qR * Real.sqrt pR) := by rw [Real.sqrt_mul hqpos.le]
    calc (K / (pR * qR)) * Real.sqrt (1 / (qR * (pR + 1)))
        ≤ (K / (pR * qR)) * (1 / (Real.sqrt qR * Real.sqrt pR)) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = K * (1 / (qR * Real.sqrt qR) * (1 / (pR * Real.sqrt pR))) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  refine le_trans (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
  have hinner : ∀ j : ℕ,
      (∑' p : ℕ,
        ENNReal.ofReal (1 / (((N : ℝ) + (j : ℝ)) * Real.sqrt ((N : ℝ) + (j : ℝ)))) *
        ENNReal.ofReal (1 / (((p + 1 : ℕ) : ℝ) * Real.sqrt ((p + 1 : ℕ) : ℝ)))) ≤
      ENNReal.ofReal (1 / (((N : ℝ) + (j : ℝ)) * Real.sqrt ((N : ℝ) + (j : ℝ)))) * 3 := by
    intro j
    rw [ENNReal.tsum_mul_left]
    gcongr
    exact tsum_nat_inv_three_halves_le_three
  have houter :
      (∑' j : ℕ, ∑' p : ℕ,
        ENNReal.ofReal (1 / (((N : ℝ) + (j : ℝ)) * Real.sqrt ((N : ℝ) + (j : ℝ)))) *
        ENNReal.ofReal (1 / (((p + 1 : ℕ) : ℝ) * Real.sqrt ((p + 1 : ℕ) : ℝ)))) ≤
      ENNReal.ofReal (1 / ((N : ℝ) * Real.sqrt (N : ℝ)) + 2 / Real.sqrt (N : ℝ)) * 3 := by
    refine le_trans (ENNReal.tsum_le_tsum hinner) ?_
    rw [ENNReal.tsum_mul_right]
    gcongr
    exact tsum_shift_inv_three_halves_le hNpos
  calc ENNReal.ofReal K *
        (∑' j : ℕ, ∑' p : ℕ,
          ENNReal.ofReal (1 / (((N : ℝ) + (j : ℝ)) * Real.sqrt ((N : ℝ) + (j : ℝ)))) *
          ENNReal.ofReal (1 / (((p + 1 : ℕ) : ℝ) * Real.sqrt ((p + 1 : ℕ) : ℝ))))
      ≤ ENNReal.ofReal K * (ENNReal.ofReal (1 / ((N : ℝ) * Real.sqrt (N : ℝ)) + 2 / Real.sqrt (N : ℝ)) * 3) := by
        gcongr
    _ = ENNReal.ofReal (K * ((1 / ((N : ℝ) * Real.sqrt (N : ℝ)) + 2 / Real.sqrt (N : ℝ)) * 3)) := by
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK.le]
    _ ≤ ENNReal.ofReal ((27 / 2 : ℝ) * K * Real.sqrt L) := by
        apply ENNReal.ofReal_le_ofReal
        have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNpos
        have h1 : 1 / ((N : ℝ) * Real.sqrt (N : ℝ)) ≤ 1 / Real.sqrt (N : ℝ) :=
          one_div_le_one_div_of_le hsqN_pos (by nlinarith)
        have hsum3 : 1 / ((N : ℝ) * Real.sqrt (N : ℝ)) + 2 / Real.sqrt (N : ℝ) ≤ 3 / Real.sqrt (N : ℝ) := by
          have : 1 / Real.sqrt (N : ℝ) + 2 / Real.sqrt (N : ℝ) = 3 / Real.sqrt (N : ℝ) := by ring
          linarith
        have hNlow : 1 / (2 * L) ≤ (N : ℝ) := cross_q_min_lower
        have hinv_sqN : 1 / Real.sqrt (N : ℝ) ≤ Real.sqrt (2 * L) := by
          have h1 : Real.sqrt (1 / (2 * L)) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hNlow
          have h2 : 1 / Real.sqrt (N : ℝ) ≤ 1 / Real.sqrt (1 / (2 * L)) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) h1
          have h3 : 1 / Real.sqrt (1 / (2 * L)) = Real.sqrt (2 * L) := by
            rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div_one_div]
          linarith
        have hsq2L : Real.sqrt (2 * L) ≤ (3 / 2 : ℝ) * Real.sqrt L := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
          nlinarith [Real.sqrt_nonneg L]
        have h3N : 3 / Real.sqrt (N : ℝ) ≤ (9 / 2 : ℝ) * Real.sqrt L := by
          have hrew : 3 / Real.sqrt (N : ℝ) = 3 * (1 / Real.sqrt (N : ℝ)) := by ring
          linarith
        nlinarith

/-! ### Move E: `h' = realRem (realRem t h) (realRem 1 h)`, multiplier `≤ 228` -/

noncomputable def branchE_half (C : ProperCell) (b : Bool) (jp : ℕ × ℕ) : Option ProperCell :=
  let Nq : ℕ := max 1 (Nat.floor (1 / C.L))
  let q : ℕ := Nq + jp.1
  let p : ℕ := jp.2 + 1
  let r : ℕ := Nat.floor (C.α * (q : ℝ) + C.β) + if b then 1 else 0
  let M : ℤ := (p : ℤ) * (q : ℤ) - (r : ℤ)
  let Q'Z : ℤ := (C.Q : ℤ) * M + C.eps
  let Q' : ℕ := Q'Z.toNat
  let P' : ℤ := C.P * M + C.eps * (p : ℤ)
  let eps' : ℤ := C.eps
  let S : Set ℝ := {z : ℝ | ∃ t h, SafeModulus t h ∧ C.contains t h ∧
      0 < realRem 1 h ∧ Nat.floor (1 / h) = q ∧ Nat.floor (t / h) = r ∧
      Nat.floor (realRem t h / realRem 1 h) = p ∧ evalMove .E t h = some z}
  if hne : S.Nonempty then
    have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
    have hq1 : 1 ≤ q := le_trans (le_max_left 1 _) (Nat.le_add_right _ _)
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.succ_pos jp.2)
    have hp1R : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.succ_pos jp.2)
    -- Extract slope lower bound c > p * q / 8 from ANY witness in S!
    have hc_gt : (p : ℝ) * (q : ℝ) / 8 < (Q'Z : ℝ) / (C.Q : ℝ) := by
      rcases hne with ⟨z0, t0, h0, hs0, hc0, hu0_pos, hflq0, hflr0, hflp0, hev0⟩
      have hα_bd := safe_cell_alpha_bounds_of_EF hs0 hc0 (Or.inl hev0)
      have ⟨hs0', _⟩ := evalMove_safe hs0 hev0
      unfold evalMove at hev0
      simp only [not_le.2 hs0.2.1, not_le.2 hu0_pos, ↓reduceIte] at hev0
      split_ifs at hev0 with hr0
      simp only [Option.some.injEq] at hev0; subst hev0
      have hu0_eq : realRem 1 h0 = 1 - (q : ℝ) * h0 := by rw [realRem_eq_sub_floor_mul, hflq0]
      have hv0_eq : realRem t0 h0 = t0 - (r : ℝ) * h0 := by rw [realRem_eq_sub_floor_mul, hflr0]
      have hz0_eq : realRem (realRem t0 h0) (realRem 1 h0) =
          (C.α - (p : ℝ)) + ((Q'Z : ℝ) / (C.Q : ℝ)) * h0 := by
        rw [realRem_eq_sub_floor_mul, hflp0, hv0_eq, hu0_eq, hc0.2.2]
        dsimp [Q'Z, M]; unfold ProperCell.β; push_cast; field_simp [hQpos.ne']; ring
      have hpa : (p : ℝ) / 8 ≤ (p : ℝ) - C.α := by linarith
      have hch : (p : ℝ) / 8 < ((Q'Z : ℝ) / (C.Q : ℝ)) * h0 := by linarith [hs0'.2.1]
      have hqh : (q : ℝ) * h0 ≤ 1 := by
        have hqle : (q : ℝ) ≤ 1 / h0 := by rw [← hflq0]; exact Nat.floor_le (div_nonneg (by norm_num) hs0.2.1.le)
        have := (le_div_iff₀ hs0.2.1).1 hqle
        linarith
      have hc_pos : 0 < (Q'Z : ℝ) / (C.Q : ℝ) := by nlinarith [hs0.2.1]
      nlinarith
    have hQ'Z : (1 : ℤ) ≤ Q'Z := by
      have hpos : (0 : ℝ) < (Q'Z : ℝ) := by
        have : 0 < (Q'Z : ℝ) / (C.Q : ℝ) := lt_trans (by positivity) hc_gt
        exact (div_pos_iff_of_pos_right hQpos).1 this
      have hZ : (0 : ℤ) < Q'Z := by exact_mod_cast hpos
      omega
    have hQ' : 1 ≤ Q' := by dsimp [Q']; omega
    have heps' : eps' = 1 ∨ eps' = -1 := C.heps
    have hB : ∀ z ∈ S, z ≤ 1 / ((q : ℝ) * ((p : ℝ) + 1)) := by
      rintro z ⟨t, h, hs, _, hu_pos, hflq, hflr, hflp, hev⟩
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, not_le.2 hu_pos, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hz_eq : realRem (realRem t h) (realRem 1 h) = realRem t h - (p : ℝ) * realRem 1 h := by
        rw [realRem_eq_sub_floor_mul, hflp]
      have hz_lt_u : realRem (realRem t h) (realRem 1 h) < realRem 1 h :=
        (realRem_bounds (realRem_bounds (mem_Jstar_Ioo hs.1).1.le hs.2.1).1 hu_pos).2
      have hv_lt_h : realRem t h < h := (realRem_bounds (mem_Jstar_Ioo hs.1).1.le hs.2.1).2
      have hqh : (q : ℝ) * h ≤ 1 := by
        have hqle : (q : ℝ) ≤ 1 / h := by rw [← hflq]; exact Nat.floor_le (div_nonneg (by norm_num) hs.2.1.le)
        have := (le_div_iff₀ hs.2.1).1 hqle; linarith
      rw [le_div_iff₀ (by positivity)]
      have h1 : ((p : ℝ) + 1) * realRem (realRem t h) (realRem 1 h) < h := by nlinarith
      nlinarith
    have hS : ∀ z ∈ S, 0 < z ∧ z < (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * z ∧
        (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * z < 1 := by
      rintro z ⟨t, h, hs, hc, hu_pos, hflq, hflr, hflp, hev⟩
      have ⟨hs', _⟩ := evalMove_safe hs hev
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, not_le.2 hu_pos, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hQ'pos : (0 : ℝ) < (Q' : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hQ')
      have hQ'eq : (Q' : ℝ) = (Q'Z : ℝ) := by
        have h1 : (Q' : ℤ) = Q'Z := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      have hQt : (C.Q : ℝ) * t = (C.P : ℝ) + (C.eps : ℝ) * h := by
        have hct := hc.2.2; unfold ProperCell.α ProperCell.β at hct
        field_simp [hQpos.ne'] at hct; linarith
      have hu_raw : realRem 1 h = 1 - (q : ℝ) * h := by rw [realRem_eq_sub_floor_mul, hflq]
      have hv_raw : realRem t h = t - (r : ℝ) * h := by rw [realRem_eq_sub_floor_mul, hflr]
      have hz_raw : realRem (realRem t h) (realRem 1 h) = t - (r : ℝ) * h - (p : ℝ) * (1 - (q : ℝ) * h) := by
        rw [realRem_eq_sub_floor_mul, hflp, hv_raw, hu_raw]
      have hpoly : (Q' : ℝ) * t = (P' : ℝ) + (eps' : ℝ) * realRem (realRem t h) (realRem 1 h) := by
        rw [hQ'eq, hz_raw]; dsimp [Q'Z, P', eps', M]; push_cast
        linear_combination ((p : ℝ) * (q : ℝ) - (r : ℝ)) * hQt
      have ht_eq : t = (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * realRem (realRem t h) (realRem 1 h) := by
        field_simp [hQ'pos.ne']; linarith
      rw [← ht_eq]
      exact ⟨hs'.2.1, hs'.2.2.1, (mem_Jstar_Ioo hs'.1).2⟩
    some (ProperCell.ofWitnessSet P' Q' hQ' eps' heps' S hne (1 / ((q : ℝ) * ((p : ℝ) + 1))) hB hS).1
  else none

noncomputable def coverE (C : ProperCell) : CellCover :=
  (coverB C).union ((CellCover.ofProd (branchE_half C false)).union (CellCover.ofProd (branchE_half C true)))

lemma covers_coverE {C : ProperCell} {t h h' : ℝ}
    (hs : SafeModulus t h) (hc : C.contains t h) (hev : evalMove .E t h = some h') :
    (coverE C).covers t h' := by
  have hu_pos : 0 < realRem 1 h := by
    unfold evalMove at hev
    simp only [not_le.2 hs.2.1, ↓reduceIte] at hev
    by_contra hle; push Not at hle; simp [hle] at hev
  have hv_nn : 0 ≤ realRem t h := (realRem_bounds (mem_Jstar_Ioo hs.1).1.le hs.2.1).1
  set p : ℕ := Nat.floor (realRem t h / realRem 1 h)
  unfold coverE
  rw [CellCover.covers_union]
  by_cases hp0 : p = 0
  · -- p = 0: realRem (realRem t h) (realRem 1 h) = realRem t h = evalMove .B t h.
    left
    have hB_eq : evalMove .B t h = some h' := by
      unfold evalMove at hev ⊢
      simp only [not_le.2 hs.2.1, not_le.2 hu_pos, ↓reduceIte] at hev ⊢
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev
      have hrem_eq : realRem (realRem t h) (realRem 1 h) = realRem t h := by
        rw [realRem_eq_sub_floor_mul, show Nat.floor (realRem t h / realRem 1 h) = 0 from hp0]
        simp
      rw [hrem_eq] at hr hev
      rw [← hev]; simp [hr]
    exact covers_coverB hs hc hB_eq
  · right
    have hp1 : 1 ≤ p := by omega
    have hα_bd := safe_cell_alpha_bounds_of_EF hs hc (Or.inl hev)
    have hh1 : h < 1 := lt_trans hs.2.2.1 (mem_Jstar_Ioo hs.1).2
    set Nq : ℕ := max 1 (Nat.floor (1 / C.L))
    set q : ℕ := Nat.floor (1 / h)
    have hq_ge : Nq ≤ q := cross_q_ge_min hs.2.1 hc.2.1 hh1
    have htwoval := quot_t_div_h_two_values (by linarith) (by linarith) hs.2.1 hs.2.2.1 hc.2.2
    have hq_eq : Nq + (q - Nq) = q := by omega
    have hp_eq : (p - 1) + 1 = p := by omega
    -- Helper to close either `b = false` or `b = true`
    have hfinish : ∀ b : Bool,
        Nat.floor (t / h) = Nat.floor (C.α * ((Nq + (q - Nq) : ℕ) : ℝ) + C.β) + (if b then 1 else 0) →
        (CellCover.ofProd (branchE_half C b)).covers t h' := by
      intro b hr_eq
      rw [CellCover.covers_ofProd]
      refine ⟨(q - Nq, p - 1), ?_⟩
      let r : ℕ := Nat.floor (C.α * ((Nq + (q - Nq) : ℕ) : ℝ) + C.β) + if b then 1 else 0
      let M : ℤ := ((p - 1 + 1 : ℕ) : ℤ) * ((Nq + (q - Nq) : ℕ) : ℤ) - (r : ℤ)
      let Q'Z : ℤ := (C.Q : ℤ) * M + C.eps
      let S : Set ℝ := {z : ℝ | ∃ t0 h0, SafeModulus t0 h0 ∧ C.contains t0 h0 ∧
          0 < realRem 1 h0 ∧ Nat.floor (1 / h0) = Nq + (q - Nq) ∧ Nat.floor (t0 / h0) = r ∧
          Nat.floor (realRem t0 h0 / realRem 1 h0) = p - 1 + 1 ∧ evalMove .E t0 h0 = some z}
      have hmem : h' ∈ S := ⟨t, h, hs, hc, hu_pos, hq_eq.symm, hr_eq, hp_eq.symm, hev⟩
      have hne : S.Nonempty := ⟨h', hmem⟩
      unfold branchE_half
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      refine ⟨_, rfl, ?_⟩
      have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
      have hq1 : 1 ≤ Nq + (q - Nq) := le_trans (le_max_left 1 _) (Nat.le_add_right _ _)
      have hqpos : (0 : ℝ) < ((Nq + (q - Nq) : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)
      have hppos : (0 : ℝ) < ((p - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (p - 1))
      have hp1R : (1 : ℝ) ≤ ((p - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (p - 1))
      have ⟨hs', _⟩ := evalMove_safe hs hev
      have hflq : Nat.floor (1 / h) = Nq + (q - Nq) := hq_eq.symm
      have hflp : Nat.floor (realRem t h / realRem 1 h) = p - 1 + 1 := hp_eq.symm
      have hu_raw : realRem 1 h = 1 - ((Nq + (q - Nq) : ℕ) : ℝ) * h := by rw [realRem_eq_sub_floor_mul, hflq]
      have hv_raw : realRem t h = t - (r : ℝ) * h := by rw [realRem_eq_sub_floor_mul, hr_eq]
      have hz_raw : h' = t - (r : ℝ) * h - ((p - 1 + 1 : ℕ) : ℝ) * (1 - ((Nq + (q - Nq) : ℕ) : ℝ) * h) := by
        unfold evalMove at hev
        simp only [not_le.2 hs.2.1, not_le.2 hu_pos, ↓reduceIte] at hev
        split_ifs at hev with hr0
        simp only [Option.some.injEq] at hev; subst hev
        rw [realRem_eq_sub_floor_mul, hflp, hv_raw, hu_raw]
      have hQ'Z_pos : (1 : ℤ) ≤ Q'Z := by
        have hz_eq : h' = (C.α - ((p - 1 + 1 : ℕ) : ℝ)) + ((Q'Z : ℝ) / (C.Q : ℝ)) * h := by
          rw [hz_raw, hc.2.2]; dsimp [Q'Z, M]; unfold ProperCell.β; push_cast; field_simp [hQpos.ne']; ring
        have hch : 0 < ((Q'Z : ℝ) / (C.Q : ℝ)) * h := by linarith [hs'.2.1]
        have hdiv : 0 < (Q'Z : ℝ) / (C.Q : ℝ) := by nlinarith [hs.2.1]
        have hR : (0 : ℝ) < (Q'Z : ℝ) := (div_pos_iff_of_pos_right hQpos).1 hdiv
        have hZ : (0 : ℤ) < Q'Z := by exact_mod_cast hR
        omega
      have hQ'pos : (0 : ℝ) < (Q'Z.toNat : ℝ) := by exact_mod_cast (show 0 < Q'Z.toNat by omega)
      have hQ'eq : (Q'Z.toNat : ℝ) = (Q'Z : ℝ) := by
        have h1 : (Q'Z.toNat : ℤ) = Q'Z := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      have hQt : (C.Q : ℝ) * t = (C.P : ℝ) + (C.eps : ℝ) * h := by
        have hct := hc.2.2; unfold ProperCell.α ProperCell.β at hct
        field_simp [hQpos.ne'] at hct; linarith
      have hpoly : (Q'Z.toNat : ℝ) * t = ((C.P * M + C.eps * ((p - 1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) + (C.eps : ℝ) * h' := by
        rw [hQ'eq, hz_raw]; dsimp [Q'Z, M]; push_cast
        linear_combination ((((p - 1 : ℕ) : ℝ) + 1) * ((Nq : ℝ) + ((q - Nq : ℕ) : ℝ)) - (r : ℝ)) * hQt
      have ht_eq : t = ((C.P * M + C.eps * ((p - 1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (Q'Z.toNat : ℝ) +
          ((C.eps : ℝ) / (Q'Z.toNat : ℝ)) * h' := by
        field_simp [hQ'pos.ne']; linarith
      rw [ht_eq]
      exact (ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _).2.2.2.2.2.2 h' hmem
    rw [CellCover.covers_union]
    rcases htwoval with hr0 | hr1
    · left; apply hfinish false; rw [hq_eq, hr0]; simp [q]
    · right; apply hfinish true; rw [hq_eq, hr1]; simp [q]

lemma totalCap_coverE_half_le (C : ProperCell) (b : Bool) :
    (CellCover.ofProd (branchE_half C b)).totalCap ≤ 108 * ENNReal.ofReal C.cap := by
  rw [CellCover.totalCap_ofProd]
  set Nq : ℕ := max 1 (Nat.floor (1 / C.L))
  have hterm : ∀ jp : ℕ × ℕ,
      optCap (branchE_half C b jp) ≤
        ENNReal.ofReal |C.β| *
          (let qR : ℝ := ((Nq + jp.1 : ℕ) : ℝ)
           let pR : ℝ := ((jp.2 + 1 : ℕ) : ℝ)
           ENNReal.ofReal ((8 / (pR * qR)) * Real.sqrt (1 / (qR * (pR + 1))))) := by
    intro jp
    unfold branchE_half
    dsimp only
    set q : ℕ := Nq + jp.1
    set p : ℕ := jp.2 + 1
    set r : ℕ := Nat.floor (C.α * (q : ℝ) + C.β) + if b then 1 else 0
    set M : ℤ := (p : ℤ) * (q : ℤ) - (r : ℤ)
    set Q'Z : ℤ := (C.Q : ℤ) * M + C.eps
    let S : Set ℝ := {z : ℝ | ∃ t h, SafeModulus t h ∧ C.contains t h ∧
        0 < realRem 1 h ∧ Nat.floor (1 / h) = q ∧ Nat.floor (t / h) = r ∧
        Nat.floor (realRem t h / realRem 1 h) = p ∧ evalMove .E t h = some z}
    by_cases hne : S.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)]
      simp only [optCap]
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      set res := ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _
      have ⟨_, hQeq, _, _, hLle, _⟩ := res.2
      have hcap := ProperCell.cap_le_of_params hLle
      have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
      have hq1 : 1 ≤ q := le_trans (le_max_left 1 _) (Nat.le_add_right _ _)
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.succ_pos jp.2)
      have hp1R : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.succ_pos jp.2)
      have hc_gt : (p : ℝ) * (q : ℝ) / 8 < (Q'Z : ℝ) / (C.Q : ℝ) := by
        rcases hne with ⟨z0, t0, h0, hs0, hc0, hu0_pos, hflq0, hflr0, hflp0, hev0⟩
        have hα_bd := safe_cell_alpha_bounds_of_EF hs0 hc0 (Or.inl hev0)
        have ⟨hs0', _⟩ := evalMove_safe hs0 hev0
        unfold evalMove at hev0
        simp only [not_le.2 hs0.2.1, not_le.2 hu0_pos, ↓reduceIte] at hev0
        split_ifs at hev0 with hr0
        simp only [Option.some.injEq] at hev0; subst hev0
        have hu0_eq : realRem 1 h0 = 1 - (q : ℝ) * h0 := by rw [realRem_eq_sub_floor_mul, hflq0]
        have hv0_eq : realRem t0 h0 = t0 - (r : ℝ) * h0 := by rw [realRem_eq_sub_floor_mul, hflr0]
        have hz0_eq : realRem (realRem t0 h0) (realRem 1 h0) =
            (C.α - (p : ℝ)) + ((Q'Z : ℝ) / (C.Q : ℝ)) * h0 := by
          rw [realRem_eq_sub_floor_mul, hflp0, hv0_eq, hu0_eq, hc0.2.2]
          dsimp [Q'Z, M]; unfold ProperCell.β; push_cast; field_simp [hQpos.ne']; ring
        have hpa : (p : ℝ) / 8 ≤ (p : ℝ) - C.α := by linarith
        have hch : (p : ℝ) / 8 < ((Q'Z : ℝ) / (C.Q : ℝ)) * h0 := by linarith [hs0'.2.1]
        have hqh : (q : ℝ) * h0 ≤ 1 := by
          have hqle : (q : ℝ) ≤ 1 / h0 := by rw [← hflq0]; exact Nat.floor_le (div_nonneg (by norm_num) hs0.2.1.le)
          have := (le_div_iff₀ hs0.2.1).1 hqle; linarith
        have hc_pos : 0 < (Q'Z : ℝ) / (C.Q : ℝ) := by nlinarith [hs0.2.1]
        nlinarith
      have hQ'Z : (1 : ℤ) ≤ Q'Z := by
        have hpos : (0 : ℝ) < (Q'Z : ℝ) := (div_pos_iff_of_pos_right hQpos).1 (lt_trans (by positivity) hc_gt)
        have hZ : (0 : ℤ) < Q'Z := by exact_mod_cast hpos
        omega
      have hQ'eq : (res.1.Q : ℝ) = (Q'Z : ℝ) := by
        have hQeq' : res.1.Q = Q'Z.toNat := hQeq
        rw [hQeq']
        have h1 : (Q'Z.toNat : ℤ) = Q'Z := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h1
      have hQ'ge : (C.Q : ℝ) * ((p : ℝ) * (q : ℝ) / 8) ≤ (res.1.Q : ℝ) := by
        rw [hQ'eq]; have := (lt_div_iff₀ hQpos).1 hc_gt; linarith
      have hinv : 1 / (res.1.Q : ℝ) ≤ (1 / (C.Q : ℝ)) * (8 / ((p : ℝ) * (q : ℝ))) := by
        have h1 : 1 / (res.1.Q : ℝ) ≤ 1 / ((C.Q : ℝ) * ((p : ℝ) * (q : ℝ) / 8)) :=
          one_div_le_one_div_of_le (by positivity) hQ'ge
        have h2 : 1 / ((C.Q : ℝ) * ((p : ℝ) * (q : ℝ) / 8)) = (1 / (C.Q : ℝ)) * (8 / ((p : ℝ) * (q : ℝ))) := by
          field_simp [hQpos.ne', hppos.ne', hqpos.ne']
        linarith
      rw [C.abs_beta]
      calc res.1.cap ≤ (1 / (res.1.Q : ℝ)) * Real.sqrt (1 / ((q : ℝ) * ((p : ℝ) + 1))) := hcap
        _ ≤ ((1 / (C.Q : ℝ)) * (8 / ((p : ℝ) * (q : ℝ)))) * Real.sqrt (1 / ((q : ℝ) * ((p : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _)
        _ = 1 / (C.Q : ℝ) * (8 / ((p : ℝ) * (q : ℝ)) * Real.sqrt (1 / ((q : ℝ) * ((p : ℝ) + 1)))) := by ring
    · rw [dite_eq_right_of_eq_false (eq_false hne)]; simp [optCap]
  refine le_trans (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left]
  have hsum := sum_EF_half_cap_le (K := 8) (L := C.L) (by norm_num) C.hLpos
  calc ENNReal.ofReal |C.β| *
        (∑' jp : ℕ × ℕ,
          let qR : ℝ := ((Nq + jp.1 : ℕ) : ℝ)
          let pR : ℝ := ((jp.2 + 1 : ℕ) : ℝ)
          ENNReal.ofReal ((8 / (pR * qR)) * Real.sqrt (1 / (qR * (pR + 1)))))
      ≤ ENNReal.ofReal |C.β| * ENNReal.ofReal ((27 / 2 : ℝ) * 8 * Real.sqrt C.L) := by gcongr
    _ = ENNReal.ofReal (|C.β| * ((27 / 2 : ℝ) * 8 * Real.sqrt C.L)) := (ENNReal.ofReal_mul (abs_nonneg _)).symm
    _ ≤ 108 * ENNReal.ofReal C.cap := by
        rw [show (108 : ℝ≥0∞) = ENNReal.ofReal 108 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        unfold ProperCell.cap; linarith

lemma totalCap_coverE_le (C : ProperCell) :
    (coverE C).totalCap ≤ 228 * ENNReal.ofReal C.cap := by
  unfold coverE
  rw [CellCover.totalCap_union, CellCover.totalCap_union]
  have hB := totalCap_coverB_le C
  have hEf := totalCap_coverE_half_le C false
  have hEt := totalCap_coverE_half_le C true
  calc (coverB C).totalCap + ((CellCover.ofProd (branchE_half C false)).totalCap +
        (CellCover.ofProd (branchE_half C true)).totalCap)
      ≤ 12 * ENNReal.ofReal C.cap + (108 * ENNReal.ofReal C.cap + 108 * ENNReal.ofReal C.cap) := by gcongr
    _ = (12 + (108 + 108)) * ENNReal.ofReal C.cap := by ring
    _ = 228 * ENNReal.ofReal C.cap := by norm_num

/-! ### Move F: `h' = realRem (realRem 1 h) (realRem t h)`, multiplier `≤ 9084` -/

/-- Exact cancellation exclusion for Move F:
On a safe positive F branch with `p ≥ 1`, `1 - p * C.α ≠ 0`. -/
lemma F_no_exact_cancel {C : ProperCell} {t h z : ℝ} {p q r : ℕ}
    (hs : SafeModulus t h) (hc : C.contains t h)
    (hv_pos : 0 < realRem t h) (hp : 1 ≤ p)
    (hflq : Nat.floor (1 / h) = q) (hflr : Nat.floor (t / h) = r)
    (hflp : Nat.floor (realRem 1 h / realRem t h) = p)
    (hev : evalMove .F t h = some z) :
    1 - (p : ℝ) * C.α ≠ 0 := by
  intro heq0
  have ⟨hs', hz_lt_h⟩ := evalMove_safe hs hev
  have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
  have hα_pos : 0 < C.α := C.props.1
  have hPpos : (0 : ℝ) < (C.P : ℝ) := by
    unfold ProperCell.α at hα_pos
    exact (div_pos_iff_of_pos_right hQpos).1 hα_pos
  have hPZ_ge1 : (1 : ℤ) ≤ C.P := by
    have : (0 : ℤ) < C.P := by exact_mod_cast hPpos
    omega
  -- Q = p * P
  have hQ_eq : (C.Q : ℝ) = (p : ℝ) * (C.P : ℝ) := by
    unfold ProperCell.α at heq0
    have h1 : (p : ℝ) * (C.P : ℝ) / (C.Q : ℝ) = 1 := by rw [mul_div_assoc]; linarith
    exact ((div_eq_one_iff_eq hQpos.ne').1 h1).symm
  -- Write u = 1 - q*h, v = t - r*h, z = u - p*v = (N - eps / P) * h
  unfold evalMove at hev
  simp only [not_le.2 hs.2.1, not_le.2 hv_pos, ↓reduceIte] at hev
  split_ifs at hev with hr0
  simp only [Option.some.injEq] at hev; subst hev
  set u := realRem 1 h
  set v := realRem t h
  have hu_eq : u = 1 - (q : ℝ) * h := by dsimp [u]; rw [realRem_eq_sub_floor_mul, hflq]
  have hv_eq : v = t - (r : ℝ) * h := by dsimp [v]; rw [realRem_eq_sub_floor_mul, hflr]
  have hz_eq : realRem u v = u - (p : ℝ) * v := by rw [realRem_eq_sub_floor_mul, hflp]
  set N : ℤ := (p : ℤ) * (r : ℤ) - (q : ℤ)
  have hz_fac : realRem u v = ((N : ℝ) - (C.eps : ℝ) / (C.P : ℝ)) * h := by
    have hct := hc.2.2
    unfold ProperCell.α ProperCell.β at hct
    rw [hz_eq, hu_eq, hv_eq, hct]
    dsimp [N]; push_cast
    have h1 : (p : ℝ) * ((C.P : ℝ) / (C.Q : ℝ)) = 1 := by unfold ProperCell.α at heq0; linarith
    have h2 : (p : ℝ) * ((C.eps : ℝ) / (C.Q : ℝ)) = (C.eps : ℝ) / (C.P : ℝ) := by
      rw [hQ_eq]; field_simp [hppos.ne', hPpos.ne']
    linear_combination -h1 - h * h2
  have hfac_pos : 0 < (N : ℝ) - (C.eps : ℝ) / (C.P : ℝ) := by nlinarith [hs.2.1, hs'.2.1]
  have hfac_lt1 : (N : ℝ) - (C.eps : ℝ) / (C.P : ℝ) < 1 := by nlinarith [hs.2.1, hz_lt_h]
  by_cases hP1 : C.P = 1
  · -- Integer factor N - eps strictly between 0 and 1: impossible.
    rw [hP1] at hfac_pos hfac_lt1
    have hZ : (0 : ℤ) < N - C.eps ∧ N - C.eps < 1 := by
      constructor
      · have h0 : (0 : ℝ) < ((N - C.eps : ℤ) : ℝ) := by push_cast at hfac_pos ⊢; linarith
        exact_mod_cast h0
      · have h1 : ((N - C.eps : ℤ) : ℝ) < 1 := by push_cast at hfac_lt1 ⊢; linarith
        exact_mod_cast h1
    omega
  · have hP2 : (2 : ℤ) ≤ C.P := by omega
    have hP2R : (2 : ℝ) ≤ (C.P : ℝ) := by exact_mod_cast hP2
    rcases C.heps with he1 | heneg
    · -- eps = +1: 0 < N - 1/P < 1 forces N = 1, z = (1 - 1/P)*h; u = p*v + z < h gives v < h/(p*P) ≤ z.
      rw [he1] at hfac_pos hfac_lt1 hz_fac
      have hN_eq1 : N = 1 := by
        have hinv1 : (0 : ℝ) < 1 / (C.P : ℝ) := by positivity
        have hinv2 : 1 / (C.P : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hP2R
        have hN_gt0 : (0 : ℤ) < N := by
          exact_mod_cast (show (0 : ℝ) < (N : ℝ) by push_cast at hfac_pos; linarith)
        have hN_lt2 : N < 2 := by
          exact_mod_cast (show (N : ℝ) < (2 : ℝ) by push_cast at hfac_lt1; linarith)
        omega
      rw [hN_eq1] at hz_fac
      have hz_lt_v : realRem u v < v := (realRem_bounds (realRem_bounds (x := 1) (by norm_num) hs.2.1).1 hv_pos).2
      have hu_lt_h : u < h := (realRem_bounds (x := 1) (by norm_num) hs.2.1).2
      have hpv : (p : ℝ) * v < h / (C.P : ℝ) := by
        have : (p : ℝ) * v = u - realRem u v := by linarith
        rw [this, hz_fac]
        have : h - (1 - 1 / (C.P : ℝ)) * h = h / (C.P : ℝ) := by ring
        push_cast; linarith
      have hp1R : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have hbad : (p : ℝ) * ((1 - 1 / (C.P : ℝ)) * h) < h / (C.P : ℝ) := by
        have : (1 - 1 / (C.P : ℝ)) * h < v := by push_cast at hz_fac; linarith
        nlinarith
      have hmulP : (p : ℝ) * ((C.P : ℝ) - 1) * h < h := by
        have h1 : (p : ℝ) * ((C.P : ℝ) - 1) * h = (C.P : ℝ) * ((p : ℝ) * ((1 - 1 / (C.P : ℝ)) * h)) := by
          field_simp [hPpos.ne']
        have h2 : (C.P : ℝ) * (h / (C.P : ℝ)) = h := by field_simp [hPpos.ne']
        nlinarith
      have hge1 : (1 : ℝ) ≤ (p : ℝ) * ((C.P : ℝ) - 1) := by nlinarith
      nlinarith [hs.2.1]
    · -- eps = -1: 0 < N + 1/P < 1 forces N = 0, so h = P*(1 - p*t), floor(1/t) = p, realRem 1 t = h/P < h.
      rw [heneg] at hfac_pos hfac_lt1 hz_fac
      have hN_eq0 : N = 0 := by
        have hinv1 : (0 : ℝ) < 1 / (C.P : ℝ) := by positivity
        have hinv2 : 1 / (C.P : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hP2R
        have hrew : ((-1 : ℤ) : ℝ) / (C.P : ℝ) = -(1 / (C.P : ℝ)) := by push_cast; ring
        rw [hrew] at hfac_pos hfac_lt1
        have hN_gt : (-1 : ℤ) < N := by
          exact_mod_cast (show (-1 : ℝ) < (N : ℝ) by linarith)
        have hN_lt1 : N < 1 := by
          exact_mod_cast (show (N : ℝ) < (1 : ℝ) by linarith)
        omega
      have hpt : 1 - (p : ℝ) * t = h / (C.P : ℝ) := by
        have hct := hc.2.2
        unfold ProperCell.α ProperCell.β at hct
        rw [heneg, hQ_eq] at hct
        have h1 : (p : ℝ) * t = 1 - h / (C.P : ℝ) := by
          rw [hct]; push_cast; field_simp [hppos.ne', hPpos.ne']; ring
        linarith
      have ht_pos : 0 < t := (mem_Jstar_Ioo hs.1).1
      have hlt_invp : (p : ℝ) * t < 1 := by linarith [div_pos hs.2.1 hPpos]
      have hgt_invp1 : 1 < (((p + 1 : ℕ) : ℝ)) * t := by
        have hht : h < t := hs.2.2.1
        have h1 : (C.P : ℝ) * (1 - (p : ℝ) * t) = h := by
          rw [hpt]; field_simp [hPpos.ne']
        push_cast; nlinarith
      have hrem1t : realRem 1 t = 1 - (p : ℝ) * t :=
        realRem_eq_of_quot ht_pos hlt_invp.le hgt_invp1
      have hsafe_rem : h ≤ realRem 1 t := hs.2.2.2
      rw [hrem1t, hpt] at hsafe_rem
      have h1 : (C.P : ℝ) * h ≤ h := by
        have := (le_div_iff₀ hPpos).1 hsafe_rem; linarith
      nlinarith [hs.2.1]

/-- Uniform inverse-slope lower bound for Move F:
On a safe positive F branch with `p ≥ 1`, `D = Q * (p*r - q) - p * eps ≠ 0` and
`|(D : ℝ)| ≥ C.Q * (p * q / 336)`. -/
lemma F_inv_slope_ge {C : ProperCell} {t h z : ℝ} {p q r : ℕ}
    (hs : SafeModulus t h) (hc : C.contains t h)
    (hv_pos : 0 < realRem t h) (hp : 1 ≤ p)
    (hflq : Nat.floor (1 / h) = q) (hflr : Nat.floor (t / h) = r)
    (hflp : Nat.floor (realRem 1 h / realRem t h) = p)
    (hev : evalMove .F t h = some z) :
    let N : ℤ := (p : ℤ) * (r : ℤ) - (q : ℤ)
    let D : ℤ := (C.Q : ℤ) * N - (p : ℤ) * C.eps
    D ≠ 0 ∧ (C.Q : ℝ) * ((p : ℝ) * (q : ℝ) / 336) ≤ |(D : ℝ)| := by
  intro N D
  have ⟨hs', hz_lt_h⟩ := evalMove_safe hs hev
  have hα_bd := safe_cell_alpha_bounds_of_EF hs hc (Or.inr hev)
  have hne_e := F_no_exact_cancel hs hc hv_pos hp hflq hflr hflp hev
  have hgap := safe_cell_gap_F hs hc hp hne_e
  have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
  have hp1R : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hhlt1 : h < 1 := lt_trans hs.2.2.1 (mem_Jstar_Ioo hs.1).2
  have hq1 : 1 ≤ q := by rw [← hflq]; exact (Nat.one_le_floor_iff _).2 ((one_lt_div hs.2.1).2 hhlt1).le
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)
  have hqh : (q : ℝ) * h ≤ 1 := by
    have hqle : (q : ℝ) ≤ 1 / h := by rw [← hflq]; exact Nat.floor_le (div_nonneg (by norm_num) hs.2.1.le)
    have := (le_div_iff₀ hs.2.1).1 hqle; linarith
  -- Express z = e + c * h with e = 1 - p * α, c = D / Q = N - p * β
  set e : ℝ := 1 - (p : ℝ) * C.α
  set c : ℝ := (D : ℝ) / (C.Q : ℝ)
  have hc_eq : c = (N : ℝ) - (p : ℝ) * C.β := by
    dsimp [c, D]; unfold ProperCell.β; push_cast; field_simp [hQpos.ne']
  have hz_eq_ec : z = e + c * h := by
    unfold evalMove at hev
    simp only [not_le.2 hs.2.1, not_le.2 hv_pos, ↓reduceIte] at hev
    split_ifs at hev with hr0
    simp only [Option.some.injEq] at hev; subst hev
    have hu_eq : realRem 1 h = 1 - (q : ℝ) * h := by rw [realRem_eq_sub_floor_mul, hflq]
    have hv_eq : realRem t h = t - (r : ℝ) * h := by rw [realRem_eq_sub_floor_mul, hflr]
    rw [realRem_eq_sub_floor_mul, hflp, hu_eq, hv_eq, hc.2.2, hc_eq]
    dsimp [e, N]; push_cast; ring
  -- First prove D ≠ 0 (if D = 0, c = 0 ⇒ z = 1 - p*P/Q is an integer since Q | p, contradicting 0 < z < 1!)
  have hD_ne : D ≠ 0 := by
    intro hD0
    have hc0 : c = 0 := by dsimp [c]; rw [hD0]; simp
    have hQN : (C.Q : ℤ) * N = (p : ℤ) * C.eps := by dsimp [D] at hD0; omega
    have hz_int : ∃ k : ℤ, z = (k : ℝ) := by
      refine ⟨1 - N * C.eps * C.P, ?_⟩
      rw [hz_eq_ec, hc0, zero_mul, add_zero]
      dsimp [e]; unfold ProperCell.α
      have heps2 : C.eps * C.eps = 1 := by rcases C.heps with h | h <;> simp [h]
      have hp_eq : (p : ℤ) = (C.Q : ℤ) * (N * C.eps) := by
        calc (p : ℤ) = ((p : ℤ) * C.eps) * C.eps := by rw [mul_assoc, heps2, mul_one]
          _ = ((C.Q : ℤ) * N) * C.eps := by rw [← hQN]
          _ = (C.Q : ℤ) * (N * C.eps) := by ring
      have hpR : (p : ℝ) = (C.Q : ℝ) * ((N : ℝ) * (C.eps : ℝ)) := by exact_mod_cast hp_eq
      rw [hpR]; push_cast; field_simp [hQpos.ne']
    rcases hz_int with ⟨k, hk⟩
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (by rw [← hk]; exact hs'.2.1 : (0 : ℝ) < (k : ℝ))
    have hk1 : k < 1 := by exact_mod_cast (by rw [← hk]; exact lt_trans hz_lt_h hhlt1 : (k : ℝ) < 1)
    omega
  -- Second prove N ≠ 0 (if N = 0, z = 1 - p*t ≥ realRem 1 t ≥ h, contradicting z < h!)
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hpr_q : (p : ℝ) * (r : ℝ) = (q : ℝ) := by
      have : (p : ℤ) * (r : ℤ) = (q : ℤ) := by dsimp [N] at hN0; omega
      exact_mod_cast this
    have hz_1pt : z = 1 - (p : ℝ) * t := by
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, not_le.2 hv_pos, ↓reduceIte] at hev
      split_ifs at hev with hr0
      simp only [Option.some.injEq] at hev; subst hev
      have hu_eq : realRem 1 h = 1 - (q : ℝ) * h := by rw [realRem_eq_sub_floor_mul, hflq]
      have hv_eq : realRem t h = t - (r : ℝ) * h := by rw [realRem_eq_sub_floor_mul, hflr]
      rw [realRem_eq_sub_floor_mul, hflp, hu_eq, hv_eq]
      linear_combination h * hpr_q
    have ht_pos : 0 < t := (mem_Jstar_Ioo hs.1).1
    have hp_lt_invt : (p : ℝ) < 1 / t := (lt_div_iff₀ ht_pos).2 (by linarith [hs'.2.1])
    have hp_le_fl : p ≤ Nat.floor (1 / t) := (Nat.le_floor_iff (by positivity)).2 hp_lt_invt.le
    have hp_le_flR : (p : ℝ) ≤ (Nat.floor (1 / t) : ℝ) := by exact_mod_cast hp_le_fl
    have hrem1t : realRem 1 t ≤ z := by
      rw [realRem_eq_sub_floor_mul, hz_1pt]; nlinarith
    linarith [hs.2.2.2, hz_lt_h]
  refine ⟨hD_ne, ?_⟩
  -- Suffices to show |c| ≥ p * q / 336
  suffices habsc : (p : ℝ) * (q : ℝ) / 336 ≤ |c| by
    have h1 : |c| = |(D : ℝ)| / (C.Q : ℝ) := by
      dsimp [c]; rw [abs_div, abs_of_pos hQpos]
    rw [h1, le_div_iff₀ hQpos] at habsc
    linarith
  -- Split by sign of e = 1 - p * α
  rcases lt_or_gt_of_ne hne_e with he_neg | he_pos
  · -- e < 0: c * h = z - e = z + |e| > |e| ≥ p / 84 ⇒ c > p * q / 84 ≥ p * q / 336
    have habse : |e| = -e := abs_of_neg he_neg
    have hch : (p : ℝ) / 84 < c * h := by linarith [hs'.2.1, hgap]
    have hc_pos : 0 < c := by nlinarith [hs.2.1]
    have hc_ge : (p : ℝ) * (q : ℝ) / 84 < c := by nlinarith
    rw [abs_of_pos hc_pos]; linarith
  · -- e > 0: (p + 1) * z < h, so |c| ≥ e/h - z/h > p*q/84 - 1/(p+1)
    have hzp1 : ((p : ℝ) + 1) * z < h := by
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, not_le.2 hv_pos, ↓reduceIte] at hev
      split_ifs at hev with hr0
      simp only [Option.some.injEq] at hev; subst hev
      have hz_eq : realRem (realRem 1 h) (realRem t h) = realRem 1 h - (p : ℝ) * realRem t h := by
        rw [realRem_eq_sub_floor_mul, hflp]
      have hz_lt_v : realRem (realRem 1 h) (realRem t h) < realRem t h :=
        (realRem_bounds (realRem_bounds (x := 1) (by norm_num) hs.2.1).1 hv_pos).2
      have hu_lt_h : realRem 1 h < h := (realRem_bounds (x := 1) (by norm_num) hs.2.1).2
      nlinarith
    have habse : |e| = e := abs_of_pos he_pos
    have he_ge : (p : ℝ) / 84 ≤ e := by linarith
    by_cases hbig : (168 : ℝ) ≤ (p : ℝ) * ((p : ℝ) + 1) * (q : ℝ)
    · -- Large branch: |c| * h ≥ e - z > p/84 - h/(p+1), so |c| ≥ p*q/84 - 1/(p+1) ≥ p*q/168
      have hneg_ch : e - z ≤ |c| * h := by
        have : -c * h = e - z := by linarith
        calc e - z = (-c) * h := this.symm
          _ ≤ |-c| * h := mul_le_mul_of_nonneg_right (le_abs_self _) hs.2.1.le
          _ = |c| * h := by rw [abs_neg]
      have h1 : 1 / ((p : ℝ) + 1) ≤ (p : ℝ) * (q : ℝ) / 168 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : z / h < 1 / ((p : ℝ) + 1) := by
        rw [div_lt_div_iff₀ hs.2.1 (by positivity)]; linarith
      have h3 : (p : ℝ) * (q : ℝ) / 84 ≤ e / h := by
        rw [le_div_iff₀ hs.2.1]; nlinarith
      have h4 : e / h - z / h ≤ |c| := by
        rw [← sub_div, div_le_iff₀ hs.2.1]; exact hneg_ch
      have hpq_pos : 0 < (p : ℝ) * (q : ℝ) := mul_pos hppos hqpos
      linarith
    · -- Small branch: p * (p + 1) * q < 168 and e > 0 with α ≥ 1/3 gives p ≤ 2, |c| ≥ 1/4 > pq/336.
      push Not at hbig
      have hp_lt3 : (p : ℝ) < 3 := by nlinarith [hα_bd.1]
      have hp_le2 : (p : ℝ) ≤ 2 := by
        have : p < 3 := by exact_mod_cast hp_lt3
        exact_mod_cast (by omega : p ≤ 2)
      have hpq_lt84 : (p : ℝ) * (q : ℝ) < 84 := by nlinarith
      have habsc_quarter : (1 / 4 : ℝ) ≤ |c| := by
        by_cases hQbig : (2 : ℝ) * (p : ℝ) ≤ (C.Q : ℝ)
        · -- |N| ≥ 1 and |p * β| = p / Q ≤ 1/2 ⇒ |c| ≥ 1/2 ≥ 1/4
          have hN_abs : (1 : ℝ) ≤ |(N : ℝ)| := by
            have h1 : 1 ≤ N.natAbs := Int.natAbs_pos.2 hN_ne
            have h2 : (1 : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast h1
            simpa [Int.cast_abs] using h2
          have hpβ : |(p : ℝ) * C.β| ≤ 1 / 2 := by
            rw [abs_mul, abs_of_pos hppos, C.abs_beta]
            have : (p : ℝ) * (1 / (C.Q : ℝ)) = (p : ℝ) / (C.Q : ℝ) := by ring
            rw [this, div_le_iff₀ hQpos]; linarith
          have htri : |(N : ℝ)| - |(p : ℝ) * C.β| ≤ |c| := by
            rw [hc_eq]; exact abs_sub_abs_le_abs_sub _ _
          linarith
        · -- Q < 2*p ≤ 4, and D ≠ 0 ⇒ |c| = |D|/Q ≥ 1/Q ≥ 1/(2*p) ≥ 1/4
          push Not at hQbig
          have hD_abs : (1 : ℝ) ≤ |(D : ℝ)| := by
            have h1 : 1 ≤ D.natAbs := Int.natAbs_pos.2 hD_ne
            have h2 : (1 : ℝ) ≤ (D.natAbs : ℝ) := by exact_mod_cast h1
            simpa [Int.cast_abs] using h2
          have h1 : |c| = |(D : ℝ)| / (C.Q : ℝ) := by
            dsimp [c]; rw [abs_div, abs_of_pos hQpos]
          rw [h1, le_div_iff₀ hQpos]
          linarith
      linarith

noncomputable def branchF_half (C : ProperCell) (b : Bool) (jp : ℕ × ℕ) : Option ProperCell :=
  let Nq : ℕ := max 1 (Nat.floor (1 / C.L))
  let q : ℕ := Nq + jp.1
  let p : ℕ := jp.2 + 1
  let r : ℕ := Nat.floor (C.α * (q : ℝ) + C.β) + if b then 1 else 0
  let N : ℤ := (p : ℤ) * (r : ℤ) - (q : ℤ)
  let D : ℤ := (C.Q : ℤ) * N - (p : ℤ) * C.eps
  let Q' : ℕ := D.natAbs
  let P' : ℤ := if 0 < D then C.P * N - C.eps else -(C.P * N - C.eps)
  let eps' : ℤ := if 0 < D then C.eps else -C.eps
  let S : Set ℝ := {z : ℝ | ∃ t h, SafeModulus t h ∧ C.contains t h ∧
      0 < realRem t h ∧ Nat.floor (1 / h) = q ∧ Nat.floor (t / h) = r ∧
      Nat.floor (realRem 1 h / realRem t h) = p ∧ evalMove .F t h = some z}
  if hne : S.Nonempty then
    have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
    have hq1 : 1 ≤ q := le_trans (le_max_left 1 _) (Nat.le_add_right _ _)
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.succ_pos jp.2)
    have hD_props : D ≠ 0 ∧ (C.Q : ℝ) * ((p : ℝ) * (q : ℝ) / 336) ≤ |(D : ℝ)| := by
      rcases hne with ⟨z0, t0, h0, hs0, hc0, hv0_pos, hflq0, hflr0, hflp0, hev0⟩
      exact F_inv_slope_ge hs0 hc0 hv0_pos (Nat.succ_pos jp.2) hflq0 hflr0 hflp0 hev0
    have hQ' : 1 ≤ Q' := Int.natAbs_pos.2 hD_props.1
    have heps' : eps' = 1 ∨ eps' = -1 := by
      dsimp [eps']; split_ifs <;> rcases C.heps with h | h <;> simp [h]
    have hB : ∀ z ∈ S, z ≤ 1 / ((q : ℝ) * ((p : ℝ) + 1)) := by
      rintro z ⟨t, h, hs, _, hv_pos, hflq, hflr, hflp, hev⟩
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, not_le.2 hv_pos, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hz_eq : realRem (realRem 1 h) (realRem t h) = realRem 1 h - (p : ℝ) * realRem t h := by
        rw [realRem_eq_sub_floor_mul, hflp]
      have hz_lt_v : realRem (realRem 1 h) (realRem t h) < realRem t h :=
        (realRem_bounds (realRem_bounds (x := 1) (by norm_num) hs.2.1).1 hv_pos).2
      have hu_lt_h : realRem 1 h < h := (realRem_bounds (x := 1) (by norm_num) hs.2.1).2
      have hqh : (q : ℝ) * h ≤ 1 := by
        have hqle : (q : ℝ) ≤ 1 / h := by rw [← hflq]; exact Nat.floor_le (div_nonneg (by norm_num) hs.2.1.le)
        have := (le_div_iff₀ hs.2.1).1 hqle; linarith
      rw [le_div_iff₀ (by positivity)]
      have h1 : ((p : ℝ) + 1) * realRem (realRem 1 h) (realRem t h) < h := by nlinarith
      nlinarith
    have hS : ∀ z ∈ S, 0 < z ∧ z < (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * z ∧
        (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * z < 1 := by
      rintro z ⟨t, h, hs, hc, hv_pos, hflq, hflr, hflp, hev⟩
      have ⟨hs', _⟩ := evalMove_safe hs hev
      unfold evalMove at hev
      simp only [not_le.2 hs.2.1, not_le.2 hv_pos, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hQ'pos : (0 : ℝ) < (Q' : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hQ')
      have hQt : (C.Q : ℝ) * t = (C.P : ℝ) + (C.eps : ℝ) * h := by
        have hct := hc.2.2; unfold ProperCell.α ProperCell.β at hct
        field_simp [hQpos.ne'] at hct; linarith
      have hu_raw : realRem 1 h = 1 - (q : ℝ) * h := by rw [realRem_eq_sub_floor_mul, hflq]
      have hv_raw : realRem t h = t - (r : ℝ) * h := by rw [realRem_eq_sub_floor_mul, hflr]
      have hz_raw : realRem (realRem 1 h) (realRem t h) = 1 - (q : ℝ) * h - (p : ℝ) * (t - (r : ℝ) * h) := by
        rw [realRem_eq_sub_floor_mul, hflp, hu_raw, hv_raw]
      have hD_poly : (D : ℝ) * t = ((C.P * N - C.eps : ℤ) : ℝ) + (C.eps : ℝ) * realRem (realRem 1 h) (realRem t h) := by
        rw [hz_raw]; dsimp [D, N]; push_cast
        linear_combination ((p : ℝ) * (r : ℝ) - (q : ℝ)) * hQt
      have hpoly : (Q' : ℝ) * t = (P' : ℝ) + (eps' : ℝ) * realRem (realRem 1 h) (realRem t h) := by
        have hQabs : (Q' : ℝ) = |(D : ℝ)| := by dsimp [Q']; simp [Int.cast_abs]
        rw [hQabs]; dsimp [P', eps']
        split_ifs with hDpos
        · have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
          rw [abs_of_pos hDR]; exact hD_poly
        · have hDneg : D < 0 := lt_of_le_of_ne (not_lt.1 hDpos) hD_props.1
          have hDR : (D : ℝ) < 0 := by exact_mod_cast hDneg
          rw [abs_of_neg hDR]; push_cast at hD_poly ⊢; linarith
      have ht_eq : t = (P' : ℝ) / (Q' : ℝ) + ((eps' : ℝ) / (Q' : ℝ)) * realRem (realRem 1 h) (realRem t h) := by
        field_simp [hQ'pos.ne']; linarith
      rw [← ht_eq]
      exact ⟨hs'.2.1, hs'.2.2.1, (mem_Jstar_Ioo hs'.1).2⟩
    some (ProperCell.ofWitnessSet P' Q' hQ' eps' heps' S hne (1 / ((q : ℝ) * ((p : ℝ) + 1))) hB hS).1
  else none

noncomputable def coverF (C : ProperCell) : CellCover :=
  (coverA C).union ((CellCover.ofProd (branchF_half C false)).union (CellCover.ofProd (branchF_half C true)))

lemma covers_coverF {C : ProperCell} {t h h' : ℝ}
    (hs : SafeModulus t h) (hc : C.contains t h) (hev : evalMove .F t h = some h') :
    (coverF C).covers t h' := by
  have hv_pos : 0 < realRem t h := by
    unfold evalMove at hev
    simp only [not_le.2 hs.2.1, ↓reduceIte] at hev
    by_contra hle; push Not at hle; simp [hle] at hev
  set p : ℕ := Nat.floor (realRem 1 h / realRem t h)
  unfold coverF
  rw [CellCover.covers_union]
  by_cases hp0 : p = 0
  · left
    have hA_eq : evalMove .A t h = some h' := by
      unfold evalMove at hev ⊢
      simp only [not_le.2 hs.2.1, not_le.2 hv_pos, ↓reduceIte] at hev ⊢
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev
      have hrem_eq : realRem (realRem 1 h) (realRem t h) = realRem 1 h := by
        rw [realRem_eq_sub_floor_mul, show Nat.floor (realRem 1 h / realRem t h) = 0 from hp0]
        simp
      rw [hrem_eq] at hr hev
      rw [← hev]; simp [hr]
    exact covers_coverA hs hc hA_eq
  · right
    have hp1 : 1 ≤ p := by omega
    have hα_bd := safe_cell_alpha_bounds_of_EF hs hc (Or.inr hev)
    have hh1 : h < 1 := lt_trans hs.2.2.1 (mem_Jstar_Ioo hs.1).2
    set Nq : ℕ := max 1 (Nat.floor (1 / C.L))
    set q : ℕ := Nat.floor (1 / h)
    have hq_ge : Nq ≤ q := cross_q_ge_min hs.2.1 hc.2.1 hh1
    have htwoval := quot_t_div_h_two_values (by linarith) (by linarith) hs.2.1 hs.2.2.1 hc.2.2
    have hq_eq : Nq + (q - Nq) = q := by omega
    have hp_eq : (p - 1) + 1 = p := by omega
    have hfinish : ∀ b : Bool,
        Nat.floor (t / h) = Nat.floor (C.α * ((Nq + (q - Nq) : ℕ) : ℝ) + C.β) + (if b then 1 else 0) →
        (CellCover.ofProd (branchF_half C b)).covers t h' := by
      intro b hr_eq
      rw [CellCover.covers_ofProd]
      refine ⟨(q - Nq, p - 1), ?_⟩
      let r : ℕ := Nat.floor (C.α * ((Nq + (q - Nq) : ℕ) : ℝ) + C.β) + if b then 1 else 0
      let N : ℤ := ((p - 1 + 1 : ℕ) : ℤ) * (r : ℤ) - ((Nq + (q - Nq) : ℕ) : ℤ)
      let D : ℤ := (C.Q : ℤ) * N - ((p - 1 + 1 : ℕ) : ℤ) * C.eps
      let P' : ℤ := if 0 < D then C.P * N - C.eps else -(C.P * N - C.eps)
      let eps' : ℤ := if 0 < D then C.eps else -C.eps
      let S : Set ℝ := {z : ℝ | ∃ t0 h0, SafeModulus t0 h0 ∧ C.contains t0 h0 ∧
          0 < realRem t0 h0 ∧ Nat.floor (1 / h0) = Nq + (q - Nq) ∧ Nat.floor (t0 / h0) = r ∧
          Nat.floor (realRem 1 h0 / realRem t0 h0) = p - 1 + 1 ∧ evalMove .F t0 h0 = some z}
      have hmem : h' ∈ S := ⟨t, h, hs, hc, hv_pos, hq_eq.symm, hr_eq, hp_eq.symm, hev⟩
      have hne : S.Nonempty := ⟨h', hmem⟩
      unfold branchF_half
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      refine ⟨_, rfl, ?_⟩
      have hD_props := F_inv_slope_ge hs hc hv_pos (Nat.succ_pos (p - 1)) hq_eq.symm hr_eq hp_eq.symm hev
      have hD_ne : D ≠ 0 := hD_props.1
      have hQ'pos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast (Int.natAbs_pos.2 hD_ne)
      have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
      have hQt : (C.Q : ℝ) * t = (C.P : ℝ) + (C.eps : ℝ) * h := by
        have hct := hc.2.2; unfold ProperCell.α ProperCell.β at hct
        field_simp [hQpos.ne'] at hct; linarith
      have hflq : Nat.floor (1 / h) = Nq + (q - Nq) := hq_eq.symm
      have hflp : Nat.floor (realRem 1 h / realRem t h) = p - 1 + 1 := hp_eq.symm
      have hu_raw : realRem 1 h = 1 - ((Nq + (q - Nq) : ℕ) : ℝ) * h := by rw [realRem_eq_sub_floor_mul, hflq]
      have hv_raw : realRem t h = t - (r : ℝ) * h := by rw [realRem_eq_sub_floor_mul, hr_eq]
      have hz_raw : h' = 1 - ((Nq + (q - Nq) : ℕ) : ℝ) * h - ((p - 1 + 1 : ℕ) : ℝ) * (t - (r : ℝ) * h) := by
        unfold evalMove at hev
        simp only [not_le.2 hs.2.1, not_le.2 hv_pos, ↓reduceIte] at hev
        split_ifs at hev with hr0
        simp only [Option.some.injEq] at hev; subst hev
        rw [realRem_eq_sub_floor_mul, hflp, hu_raw, hv_raw]
      have hD_poly : (D : ℝ) * t = ((C.P * N - C.eps : ℤ) : ℝ) + (C.eps : ℝ) * h' := by
        rw [hz_raw]; dsimp [D, N]; push_cast
        linear_combination ((((p - 1 : ℕ) : ℝ) + 1) * (r : ℝ) - ((Nq : ℝ) + ((q - Nq : ℕ) : ℝ))) * hQt
      have hpoly : (D.natAbs : ℝ) * t = (P' : ℝ) + (eps' : ℝ) * h' := by
        have hQabs : (D.natAbs : ℝ) = |(D : ℝ)| := by simp [Int.cast_abs]
        rw [hQabs]; dsimp [P', eps']
        split_ifs with hDpos
        · have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
          rw [abs_of_pos hDR]; exact hD_poly
        · have hDneg : D < 0 := lt_of_le_of_ne (not_lt.1 hDpos) hD_ne
          have hDR : (D : ℝ) < 0 := by exact_mod_cast hDneg
          rw [abs_of_neg hDR]; push_cast at hD_poly ⊢; linarith
      have ht_eq : t = (P' : ℝ) / (D.natAbs : ℝ) + ((eps' : ℝ) / (D.natAbs : ℝ)) * h' := by
        field_simp [hQ'pos.ne']; linarith
      rw [ht_eq]
      exact (ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _).2.2.2.2.2.2 h' hmem
    rw [CellCover.covers_union]
    rcases htwoval with hr0 | hr1
    · left; apply hfinish false; rw [hq_eq, hr0]; simp [q]
    · right; apply hfinish true; rw [hq_eq, hr1]; simp [q]

lemma totalCap_coverF_half_le (C : ProperCell) (b : Bool) :
    (CellCover.ofProd (branchF_half C b)).totalCap ≤ 4536 * ENNReal.ofReal C.cap := by
  rw [CellCover.totalCap_ofProd]
  set Nq : ℕ := max 1 (Nat.floor (1 / C.L))
  have hterm : ∀ jp : ℕ × ℕ,
      optCap (branchF_half C b jp) ≤
        ENNReal.ofReal |C.β| *
          (let qR : ℝ := ((Nq + jp.1 : ℕ) : ℝ)
           let pR : ℝ := ((jp.2 + 1 : ℕ) : ℝ)
           ENNReal.ofReal ((336 / (pR * qR)) * Real.sqrt (1 / (qR * (pR + 1))))) := by
    intro jp
    unfold branchF_half
    dsimp only
    set q : ℕ := Nq + jp.1
    set p : ℕ := jp.2 + 1
    set r : ℕ := Nat.floor (C.α * (q : ℝ) + C.β) + if b then 1 else 0
    set N : ℤ := (p : ℤ) * (r : ℤ) - (q : ℤ)
    set D : ℤ := (C.Q : ℤ) * N - (p : ℤ) * C.eps
    let S : Set ℝ := {z : ℝ | ∃ t h, SafeModulus t h ∧ C.contains t h ∧
        0 < realRem t h ∧ Nat.floor (1 / h) = q ∧ Nat.floor (t / h) = r ∧
        Nat.floor (realRem 1 h / realRem t h) = p ∧ evalMove .F t h = some z}
    by_cases hne : S.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)]
      simp only [optCap]
      rw [← ENNReal.ofReal_mul (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      set res := ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _
      have ⟨_, hQeq, _, _, hLle, _⟩ := res.2
      have hcap := ProperCell.cap_le_of_params hLle
      have hQpos : (0 : ℝ) < (C.Q : ℝ) := C.Q_pos
      have hq1 : 1 ≤ q := le_trans (le_max_left 1 _) (Nat.le_add_right _ _)
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq1)
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.succ_pos jp.2)
      have hD_props : D ≠ 0 ∧ (C.Q : ℝ) * ((p : ℝ) * (q : ℝ) / 336) ≤ |(D : ℝ)| := by
        rcases hne with ⟨z0, t0, h0, hs0, hc0, hv0_pos, hflq0, hflr0, hflp0, hev0⟩
        exact F_inv_slope_ge hs0 hc0 hv0_pos (Nat.succ_pos jp.2) hflq0 hflr0 hflp0 hev0
      have hQ'eq : (res.1.Q : ℝ) = |(D : ℝ)| := by
        have hQeq' : res.1.Q = D.natAbs := hQeq
        rw [hQeq']; simp [Int.cast_abs]
      have hQ'ge : (C.Q : ℝ) * ((p : ℝ) * (q : ℝ) / 336) ≤ (res.1.Q : ℝ) := by
        rw [hQ'eq]; exact hD_props.2
      have hinv : 1 / (res.1.Q : ℝ) ≤ (1 / (C.Q : ℝ)) * (336 / ((p : ℝ) * (q : ℝ))) := by
        have h1 : 1 / (res.1.Q : ℝ) ≤ 1 / ((C.Q : ℝ) * ((p : ℝ) * (q : ℝ) / 336)) :=
          one_div_le_one_div_of_le (by positivity) hQ'ge
        have h2 : 1 / ((C.Q : ℝ) * ((p : ℝ) * (q : ℝ) / 336)) = (1 / (C.Q : ℝ)) * (336 / ((p : ℝ) * (q : ℝ))) := by
          field_simp [hQpos.ne', hppos.ne', hqpos.ne']
        linarith
      rw [C.abs_beta]
      calc res.1.cap ≤ (1 / (res.1.Q : ℝ)) * Real.sqrt (1 / ((q : ℝ) * ((p : ℝ) + 1))) := hcap
        _ ≤ ((1 / (C.Q : ℝ)) * (336 / ((p : ℝ) * (q : ℝ)))) * Real.sqrt (1 / ((q : ℝ) * ((p : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hinv (Real.sqrt_nonneg _)
        _ = 1 / (C.Q : ℝ) * (336 / ((p : ℝ) * (q : ℝ)) * Real.sqrt (1 / ((q : ℝ) * ((p : ℝ) + 1)))) := by ring
    · rw [dite_eq_right_of_eq_false (eq_false hne)]; simp [optCap]
  refine le_trans (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left]
  have hsum := sum_EF_half_cap_le (K := 336) (L := C.L) (by norm_num) C.hLpos
  calc ENNReal.ofReal |C.β| *
        (∑' jp : ℕ × ℕ,
          let qR : ℝ := ((Nq + jp.1 : ℕ) : ℝ)
          let pR : ℝ := ((jp.2 + 1 : ℕ) : ℝ)
          ENNReal.ofReal ((336 / (pR * qR)) * Real.sqrt (1 / (qR * (pR + 1)))))
      ≤ ENNReal.ofReal |C.β| * ENNReal.ofReal ((27 / 2 : ℝ) * 336 * Real.sqrt C.L) := by gcongr
    _ = ENNReal.ofReal (|C.β| * ((27 / 2 : ℝ) * 336 * Real.sqrt C.L)) := (ENNReal.ofReal_mul (abs_nonneg _)).symm
    _ ≤ 4536 * ENNReal.ofReal C.cap := by
        rw [show (4536 : ℝ≥0∞) = ENNReal.ofReal 4536 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        unfold ProperCell.cap; linarith

lemma totalCap_coverF_le (C : ProperCell) :
    (coverF C).totalCap ≤ 9084 * ENNReal.ofReal C.cap := by
  unfold coverF
  rw [CellCover.totalCap_union, CellCover.totalCap_union]
  have hA := totalCap_coverA_le C
  have hFf := totalCap_coverF_half_le C false
  have hFt := totalCap_coverF_half_le C true
  calc (coverA C).totalCap + ((CellCover.ofProd (branchF_half C false)).totalCap +
        (CellCover.ofProd (branchF_half C true)).totalCap)
      ≤ 12 * ENNReal.ofReal C.cap + (4536 * ENNReal.ofReal C.cap + 4536 * ENNReal.ofReal C.cap) := by gcongr
    _ = (12 + (4536 + 4536)) * ENNReal.ofReal C.cap := by ring
    _ = 9084 * ENNReal.ofReal C.cap := by norm_num

/-! ### Unified Move Cover and Initial Covers from `h = t` -/

noncomputable def coverMove : Move → ProperCell → CellCover
  | .A => coverA
  | .B => coverB
  | .C => coverC
  | .D => coverD
  | .E => coverE
  | .F => coverF

def moveMultiplier : Move → ℝ≥0∞
  | .A => 12
  | .B => 12
  | .C => 48
  | .D => 48
  | .E => 228
  | .F => 9084

lemma covers_coverMove {m : Move} {C : ProperCell} {t h h' : ℝ}
    (hs : SafeModulus t h) (hc : C.contains t h) (hev : evalMove m t h = some h') :
    (coverMove m C).covers t h' := by
  cases m with
  | A => exact covers_coverA hs hc hev
  | B => exact covers_coverB hs hc hev
  | C => exact covers_coverC hs hc hev
  | D => exact covers_coverD hs hc hev
  | E => exact covers_coverE hs hc hev
  | F => exact covers_coverF hs hc hev

lemma totalCap_coverMove_le (m : Move) (C : ProperCell) :
    (coverMove m C).totalCap ≤ moveMultiplier m * ENNReal.ofReal C.cap := by
  cases m with
  | A => exact totalCap_coverA_le C
  | B => exact totalCap_coverB_le C
  | C => exact totalCap_coverC_le C
  | D => exact totalCap_coverD_le C
  | E => exact totalCap_coverE_le C
  | F => exact totalCap_coverF_le C

/-- Initial cover for first move `A` from `h = t` (`t ∈ J*`), capacity `≤ 3`. -/
noncomputable def initBranchA (q0 : ℕ) : Option ProperCell :=
  let q : ℕ := q0 + 1
  let S : Set ℝ := {z : ℝ | ∃ t, t ∈ Jstar ∧ Nat.floor (1 / t) = q ∧ evalMove .A t t = some z}
  if hne : S.Nonempty then
    have hq1 : 1 ≤ q := Nat.succ_pos q0
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hB : ∀ z ∈ S, z ≤ 1 / ((q : ℝ) + 1) := by
      rintro z ⟨t, ht, hfl, hev⟩
      have htpos := (mem_Jstar_Ioo ht).1
      unfold evalMove at hev
      simp only [not_le.2 htpos, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hz_eq : realRem 1 t = 1 - (q : ℝ) * t := by rw [realRem_eq_sub_floor_mul, hfl]
      have hlt : realRem 1 t < t := (realRem_bounds (x := 1) (by norm_num) htpos).2
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have hS : ∀ z ∈ S, 0 < z ∧ z < ((1 : ℤ) : ℝ) / (q : ℝ) + ((-1 : ℤ) : ℝ) / (q : ℝ) * z ∧
        ((1 : ℤ) : ℝ) / (q : ℝ) + ((-1 : ℤ) : ℝ) / (q : ℝ) * z < 1 := by
      rintro z ⟨t, ht, hfl, hev⟩
      have ⟨_, hs'⟩ := evalMove_from_t_only_AC ht hev
      have htpos := (mem_Jstar_Ioo ht).1
      unfold evalMove at hev
      simp only [not_le.2 htpos, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hz_eq : realRem 1 t = 1 - (q : ℝ) * t := by rw [realRem_eq_sub_floor_mul, hfl]
      have ht_eq : t = ((1 : ℤ) : ℝ) / (q : ℝ) + ((-1 : ℤ) : ℝ) / (q : ℝ) * realRem 1 t := by
        push_cast; field_simp [hqpos.ne']; linarith
      rw [← ht_eq]
      exact ⟨hs'.2.1, hs'.2.2.1, (mem_Jstar_Ioo hs'.1).2⟩
    some (ProperCell.ofWitnessSet 1 q hq1 (-1) (Or.inr rfl) S hne (1 / ((q : ℝ) + 1)) hB hS).1
  else none

noncomputable def initCoverA : CellCover := ⟨initBranchA⟩

lemma covers_initCoverA {t h' : ℝ} (ht : t ∈ Jstar) (hev : evalMove .A t t = some h') :
    initCoverA.covers t h' := by
  have ⟨htpos, ht1⟩ := mem_Jstar_Ioo ht
  set q : ℕ := Nat.floor (1 / t)
  have hq1 : 1 ≤ q := (Nat.one_le_floor_iff _).2 ((one_lt_div htpos).2 ht1).le
  refine ⟨q - 1, ?_⟩
  have hqeq : q - 1 + 1 = q := by omega
  let S : Set ℝ := {z : ℝ | ∃ t0, t0 ∈ Jstar ∧ Nat.floor (1 / t0) = q - 1 + 1 ∧ evalMove .A t0 t0 = some z}
  have hmem : h' ∈ S := ⟨t, ht, hqeq.symm, hev⟩
  have hne : S.Nonempty := ⟨h', hmem⟩
  unfold initCoverA initBranchA
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  refine ⟨_, rfl, ?_⟩
  have hqpos : (0 : ℝ) < ((q - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (q - 1))
  have hflq : Nat.floor (1 / t) = q - 1 + 1 := hqeq.symm
  have hz_eq : h' = 1 - ((q - 1 + 1 : ℕ) : ℝ) * t := by
    unfold evalMove at hev
    simp only [not_le.2 htpos, ↓reduceIte] at hev
    split_ifs at hev with hr
    simp only [Option.some.injEq] at hev; subst hev
    rw [realRem_eq_sub_floor_mul, hflq]
  have ht_eq : t = ((1 : ℤ) : ℝ) / ((q - 1 + 1 : ℕ) : ℝ) + ((-1 : ℤ) : ℝ) / ((q - 1 + 1 : ℕ) : ℝ) * h' := by
    push_cast at hz_eq ⊢; field_simp [hqpos.ne']; linarith
  rw [ht_eq]
  exact (ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _).2.2.2.2.2.2 h' hmem

lemma totalCap_initCoverA_le : initCoverA.totalCap ≤ 3 := by
  unfold CellCover.totalCap initCoverA
  refine le_trans (ENNReal.tsum_le_tsum fun q0 => ?_) tsum_nat_inv_three_halves_le_three
  unfold initBranchA
  dsimp only
  split_ifs with hne
  · simp only [optCap]
    apply ENNReal.ofReal_le_ofReal
    set res := ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _
    have ⟨_, hQeq, _, _, hLle, _⟩ := res.2
    have hcap := ProperCell.cap_le_of_params hLle
    have hQcast : (res.1.Q : ℝ) = ((q0 + 1 : ℕ) : ℝ) := by rw [hQeq]
    rw [hQcast] at hcap
    have hqpos : (0 : ℝ) < ((q0 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos q0)
    have hsq : Real.sqrt (1 / (((q0 + 1 : ℕ) : ℝ) + 1)) ≤ 1 / Real.sqrt ((q0 + 1 : ℕ) : ℝ) := by
      calc Real.sqrt (1 / (((q0 + 1 : ℕ) : ℝ) + 1))
          ≤ Real.sqrt (1 / ((q0 + 1 : ℕ) : ℝ)) :=
            Real.sqrt_le_sqrt (one_div_le_one_div_of_le hqpos (by linarith))
        _ = 1 / Real.sqrt ((q0 + 1 : ℕ) : ℝ) := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    calc res.1.cap ≤ (1 / ((q0 + 1 : ℕ) : ℝ)) * Real.sqrt (1 / (((q0 + 1 : ℕ) : ℝ) + 1)) := hcap
      _ ≤ (1 / ((q0 + 1 : ℕ) : ℝ)) * (1 / Real.sqrt ((q0 + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 / (((q0 + 1 : ℕ) : ℝ) * Real.sqrt ((q0 + 1 : ℕ) : ℝ)) := by simp only [one_div, mul_inv]
  · simp [optCap]

/-- Initial cover for first move `C` from `h = t` (`t ∈ J*`), capacity `≤ 9`. -/
noncomputable def initBranchC (pq : ℕ × ℕ) : Option ProperCell :=
  let p : ℕ := pq.1 + 1
  let q : ℕ := pq.2 + 1
  let Q' : ℕ := 1 + p * q
  let S : Set ℝ := {z : ℝ | ∃ t, t ∈ Jstar ∧ 0 < realRem 1 t ∧
      Nat.floor (1 / t) = q ∧ Nat.floor (t / realRem 1 t) = p ∧ evalMove .C t t = some z}
  if hne : S.Nonempty then
    have hQ' : 1 ≤ Q' := Nat.succ_pos _
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.succ_pos pq.1)
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.succ_pos pq.2)
    have hQ'pos : (0 : ℝ) < (Q' : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hQ')
    have hB : ∀ z ∈ S, z ≤ 1 / (1 + ((p : ℝ) + 1) * (q : ℝ)) := by
      rintro z ⟨t, ht, hu_pos, hflq, hflp, hev⟩
      have htpos := (mem_Jstar_Ioo ht).1
      unfold evalMove at hev
      simp only [not_le.2 htpos, not_le.2 hu_pos, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hu_eq : realRem 1 t = 1 - (q : ℝ) * t := by rw [realRem_eq_sub_floor_mul, hflq]
      have hz_eq : realRem t (realRem 1 t) = t - (p : ℝ) * realRem 1 t := by rw [realRem_eq_sub_floor_mul, hflp]
      have hlt : realRem t (realRem 1 t) < realRem 1 t := (realRem_bounds htpos.le hu_pos).2
      have h1 : (1 + (p : ℝ) * (q : ℝ)) * realRem 1 t = 1 - (q : ℝ) * realRem t (realRem 1 t) := by nlinarith
      have h2 : (1 + (p : ℝ) * (q : ℝ)) * realRem t (realRem 1 t) < (1 + (p : ℝ) * (q : ℝ)) * realRem 1 t :=
        mul_lt_mul_of_pos_left hlt (by positivity)
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hS : ∀ z ∈ S, 0 < z ∧ z < ((p : ℤ) : ℝ) / (Q' : ℝ) + ((1 : ℤ) : ℝ) / (Q' : ℝ) * z ∧
        ((p : ℤ) : ℝ) / (Q' : ℝ) + ((1 : ℤ) : ℝ) / (Q' : ℝ) * z < 1 := by
      rintro z ⟨t, ht, hu_pos, hflq, hflp, hev⟩
      have ⟨_, hs'⟩ := evalMove_from_t_only_AC ht hev
      have htpos := (mem_Jstar_Ioo ht).1
      unfold evalMove at hev
      simp only [not_le.2 htpos, not_le.2 hu_pos, ↓reduceIte] at hev
      split_ifs at hev with hr
      simp only [Option.some.injEq] at hev; subst hev
      have hu_eq : realRem 1 t = 1 - (q : ℝ) * t := by rw [realRem_eq_sub_floor_mul, hflq]
      have hz_eq : realRem t (realRem 1 t) = (1 + (p : ℝ) * (q : ℝ)) * t - (p : ℝ) := by
        rw [realRem_eq_sub_floor_mul, hflp, hu_eq]; ring
      have ht_eq : t = ((p : ℤ) : ℝ) / (Q' : ℝ) + ((1 : ℤ) : ℝ) / (Q' : ℝ) * realRem t (realRem 1 t) := by
        dsimp [Q']; push_cast; field_simp [hQ'pos.ne']; linarith
      rw [← ht_eq]
      exact ⟨hs'.2.1, hs'.2.2.1, (mem_Jstar_Ioo hs'.1).2⟩
    some (ProperCell.ofWitnessSet (p : ℤ) Q' hQ' 1 (Or.inl rfl) S hne
      (1 / (1 + ((p : ℝ) + 1) * (q : ℝ))) hB hS).1
  else none

noncomputable def initCoverC : CellCover := CellCover.ofProd initBranchC

lemma covers_initCoverC {t h' : ℝ} (ht : t ∈ Jstar) (hev : evalMove .C t t = some h') :
    initCoverC.covers t h' := by
  have ⟨htpos, ht1⟩ := mem_Jstar_Ioo ht
  have hu_pos : 0 < realRem 1 t := by
    unfold evalMove at hev
    simp only [not_le.2 htpos, ↓reduceIte] at hev
    by_contra hle; push Not at hle; simp [hle] at hev
  have hu_lt : realRem 1 t < t := (realRem_bounds (x := 1) (by norm_num) htpos).2
  set q : ℕ := Nat.floor (1 / t)
  set p : ℕ := Nat.floor (t / realRem 1 t)
  have hq1 : 1 ≤ q := (Nat.one_le_floor_iff _).2 ((one_lt_div htpos).2 ht1).le
  have hp1 : 1 ≤ p := (Nat.one_le_floor_iff _).2 ((one_lt_div hu_pos).2 hu_lt).le
  unfold initCoverC
  rw [CellCover.covers_ofProd]
  refine ⟨(p - 1, q - 1), ?_⟩
  have hpeq : p - 1 + 1 = p := by omega
  have hqeq : q - 1 + 1 = q := by omega
  let S : Set ℝ := {z : ℝ | ∃ t0, t0 ∈ Jstar ∧ 0 < realRem 1 t0 ∧
      Nat.floor (1 / t0) = q - 1 + 1 ∧ Nat.floor (t0 / realRem 1 t0) = p - 1 + 1 ∧
      evalMove .C t0 t0 = some z}
  have hmem : h' ∈ S := ⟨t, ht, hu_pos, hqeq.symm, hpeq.symm, hev⟩
  have hne : S.Nonempty := ⟨h', hmem⟩
  unfold initBranchC
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  refine ⟨_, rfl, ?_⟩
  have hQ'pos : (0 : ℝ) < ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos _)
  have hflq : Nat.floor (1 / t) = q - 1 + 1 := hqeq.symm
  have hflp : Nat.floor (t / realRem 1 t) = p - 1 + 1 := hpeq.symm
  have hu_eq : realRem 1 t = 1 - ((q - 1 + 1 : ℕ) : ℝ) * t := by rw [realRem_eq_sub_floor_mul, hflq]
  have hz_eq : h' = (1 + ((p - 1 + 1 : ℕ) : ℝ) * ((q - 1 + 1 : ℕ) : ℝ)) * t - ((p - 1 + 1 : ℕ) : ℝ) := by
    unfold evalMove at hev
    simp only [not_le.2 htpos, not_le.2 hu_pos, ↓reduceIte] at hev
    split_ifs at hev with hr
    simp only [Option.some.injEq] at hev; subst hev
    rw [realRem_eq_sub_floor_mul, hflp, hu_eq]; ring
  have ht_eq : t = (((p - 1 + 1 : ℕ) : ℤ) : ℝ) / ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℝ) +
      ((1 : ℤ) : ℝ) / ((1 + (p - 1 + 1) * (q - 1 + 1) : ℕ) : ℝ) * h' := by
    push_cast at hz_eq ⊢; field_simp [hQ'pos.ne']; linarith
  rw [ht_eq]
  exact (ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _).2.2.2.2.2.2 h' hmem

lemma totalCap_initCoverC_le : initCoverC.totalCap ≤ 9 := by
  unfold initCoverC
  rw [CellCover.totalCap_ofProd]
  have hterm : ∀ pq : ℕ × ℕ,
      optCap (initBranchC pq) ≤
        ENNReal.ofReal (1 / (((pq.1 + 1 : ℕ) : ℝ) * Real.sqrt ((pq.1 + 1 : ℕ) : ℝ))) *
        ENNReal.ofReal (1 / (((pq.2 + 1 : ℕ) : ℝ) * Real.sqrt ((pq.2 + 1 : ℕ) : ℝ))) := by
    intro pq
    unfold initBranchC
    dsimp only
    split_ifs with hne
    · simp only [optCap]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      set res := ProperCell.ofWitnessSet _ _ _ _ _ _ hne _ _ _
      have ⟨_, hQeq, _, _, hLle, _⟩ := res.2
      have hcap := ProperCell.cap_le_of_params hLle
      have hppos : (0 : ℝ) < ((pq.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos pq.1)
      have hqpos : (0 : ℝ) < ((pq.2 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos pq.2)
      have hQcast : (res.1.Q : ℝ) = 1 + ((pq.1 + 1 : ℕ) : ℝ) * ((pq.2 + 1 : ℕ) : ℝ) := by
        rw [hQeq, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      rw [hQcast] at hcap
      have h1 : 1 / (1 + ((pq.1 + 1 : ℕ) : ℝ) * ((pq.2 + 1 : ℕ) : ℝ)) ≤
          1 / (((pq.1 + 1 : ℕ) : ℝ) * ((pq.2 + 1 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (mul_pos hppos hqpos) (by linarith)
      have h2 : Real.sqrt (1 / (1 + (((pq.1 + 1 : ℕ) : ℝ) + 1) * ((pq.2 + 1 : ℕ) : ℝ))) ≤
          1 / (Real.sqrt ((pq.1 + 1 : ℕ) : ℝ) * Real.sqrt ((pq.2 + 1 : ℕ) : ℝ)) := by
        calc Real.sqrt (1 / (1 + (((pq.1 + 1 : ℕ) : ℝ) + 1) * ((pq.2 + 1 : ℕ) : ℝ)))
            ≤ Real.sqrt (1 / (((pq.1 + 1 : ℕ) : ℝ) * ((pq.2 + 1 : ℕ) : ℝ))) :=
              Real.sqrt_le_sqrt (one_div_le_one_div_of_le (mul_pos hppos hqpos) (by nlinarith))
          _ = 1 / Real.sqrt (((pq.1 + 1 : ℕ) : ℝ) * ((pq.2 + 1 : ℕ) : ℝ)) := by
              rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
          _ = 1 / (Real.sqrt ((pq.1 + 1 : ℕ) : ℝ) * Real.sqrt ((pq.2 + 1 : ℕ) : ℝ)) := by
              rw [Real.sqrt_mul hppos.le]
      calc res.1.cap ≤ (1 / (1 + ((pq.1 + 1 : ℕ) : ℝ) * ((pq.2 + 1 : ℕ) : ℝ))) *
              Real.sqrt (1 / (1 + (((pq.1 + 1 : ℕ) : ℝ) + 1) * ((pq.2 + 1 : ℕ) : ℝ))) := hcap
        _ ≤ (1 / (((pq.1 + 1 : ℕ) : ℝ) * ((pq.2 + 1 : ℕ) : ℝ))) *
              (1 / (Real.sqrt ((pq.1 + 1 : ℕ) : ℝ) * Real.sqrt ((pq.2 + 1 : ℕ) : ℝ))) :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
        _ = 1 / (((pq.1 + 1 : ℕ) : ℝ) * Real.sqrt ((pq.1 + 1 : ℕ) : ℝ)) *
              (1 / (((pq.2 + 1 : ℕ) : ℝ) * Real.sqrt ((pq.2 + 1 : ℕ) : ℝ))) := by
            simp only [one_div, mul_inv]; ring
    · simp [optCap]
  refine le_trans (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_prod']
  have h1 : ∀ p : ℕ,
      (∑' q : ℕ,
        ENNReal.ofReal (1 / (((p + 1 : ℕ) : ℝ) * Real.sqrt ((p + 1 : ℕ) : ℝ))) *
        ENNReal.ofReal (1 / (((q + 1 : ℕ) : ℝ) * Real.sqrt ((q + 1 : ℕ) : ℝ)))) ≤
      ENNReal.ofReal (1 / (((p + 1 : ℕ) : ℝ) * Real.sqrt ((p + 1 : ℕ) : ℝ))) * 3 := by
    intro p; rw [ENNReal.tsum_mul_left]; gcongr; exact tsum_nat_inv_three_halves_le_three
  refine le_trans (ENNReal.tsum_le_tsum h1) ?_
  rw [ENNReal.tsum_mul_right]
  calc _ ≤ (3 : ℝ≥0∞) * 3 := by gcongr; exact tsum_nat_inv_three_halves_le_three
    _ = 9 := by norm_num

noncomputable def initCover : Move → CellCover
  | .A => initCoverA
  | .C => initCoverC
  | _ => CellCover.empty

lemma covers_initCover {m : Move} {t h' : ℝ} (ht : t ∈ Jstar) (hev : evalMove m t t = some h') :
    (initCover m).covers t h' := by
  have ⟨hAC, _⟩ := evalMove_from_t_only_AC ht hev
  rcases hAC with rfl | rfl
  · exact covers_initCoverA ht hev
  · exact covers_initCoverC ht hev

/-! ### Word Covers, Word Enumeration, and Capacity & Measure Bounds -/

noncomputable def wordCoverFrom (cov : CellCover) : Word → CellCover
  | [] => cov
  | m :: ms => wordCoverFrom (cov.bind (coverMove m)) ms

noncomputable def wordCover : Word → CellCover
  | [] => CellCover.empty
  | m :: ms => wordCoverFrom (initCover m) ms

lemma wordCoverFrom_append_singleton (cov : CellCover) (ms : Word) (m : Move) :
    wordCoverFrom cov (ms ++ [m]) = (wordCoverFrom cov ms).bind (coverMove m) := by
  induction ms generalizing cov with
  | nil => rfl
  | cons m0 ms ih => exact ih (cov.bind (coverMove m0))

lemma wordCover_append_singleton {w : Word} (hw : w ≠ []) (m : Move) :
    wordCover (w ++ [m]) = (wordCover w).bind (coverMove m) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons m0 ms => exact wordCoverFrom_append_singleton (initCover m0) ms m

lemma covers_wordCoverFrom {cov : CellCover} {w : Word} {t h h' : ℝ}
    (hs : SafeModulus t h) (hcov : cov.covers t h) (hev : evalWordFrom w t h = some h') :
    (wordCoverFrom cov w).covers t h' := by
  induction w generalizing cov h with
  | nil =>
    simp only [evalWordFrom, not_le.2 hs.2.1, ↓reduceIte, Option.some.injEq] at hev
    subst hev
    exact hcov
  | cons m ms ih =>
    simp only [evalWordFrom] at hev
    cases hm : evalMove m t h with
    | none => rw [hm] at hev; simp at hev
    | some h1 =>
      rw [hm] at hev
      have ⟨hs1, _⟩ := evalMove_safe hs hm
      have hcov1 : (cov.bind (coverMove m)).covers t h1 := by
        rcases hcov with ⟨n, C, hn, hC⟩
        exact CellCover.covers_bind ⟨C, ⟨n, hn⟩, covers_coverMove hs hC hm⟩
      exact ih hs1 hcov1 hev

lemma covers_wordCover {w : Word} (hw : w ≠ []) {t h' : ℝ}
    (ht : t ∈ Jstar) (hev : evalWord w t = some h') :
    (wordCover w).covers t h' := by
  cases w with
  | nil => exact absurd rfl hw
  | cons m ms =>
    unfold evalWord evalWordFrom at hev
    cases hm : evalMove m t t with
    | none => rw [hm] at hev; simp at hev
    | some h1 =>
      rw [hm] at hev
      have ⟨_, hs1⟩ := evalMove_from_t_only_AC ht hm
      exact covers_wordCoverFrom hs1 (covers_initCover ht hm) hev

/-- Exact list of all six-move words of primitive remainder cost `k`. -/
def wordsOfCost : ℕ → List Word
  | 0 => [[]]
  | 1 => [[.A], [.B]]
  | 2 => [[.C], [.D]] ++ (wordsOfCost 1).map (· ++ [.A]) ++ (wordsOfCost 1).map (· ++ [.B])
  | k + 3 =>
      (wordsOfCost (k + 2)).map (· ++ [.A]) ++ (wordsOfCost (k + 2)).map (· ++ [.B]) ++
      (wordsOfCost (k + 1)).map (· ++ [.C]) ++ (wordsOfCost (k + 1)).map (· ++ [.D]) ++
      (wordsOfCost k).map (· ++ [.E]) ++ (wordsOfCost k).map (· ++ [.F])

lemma wordCost_eq_zero_iff {w : Word} : wordCost w = 0 ↔ w = [] := by
  cases w with
  | nil => simp [wordCost]
  | cons m ms =>
    have hm : 1 ≤ m.cost := by cases m <;> decide
    simp [wordCost]; omega

lemma mem_wordsOfCost_iff : ∀ k w, w ∈ wordsOfCost k ↔ wordCost w = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      intro w; simp [wordsOfCost, wordCost_eq_zero_iff]
    | 1 =>
      intro w
      constructor
      · intro hw; simp [wordsOfCost] at hw; rcases hw with rfl | rfl <;> rfl
      · intro hcost
        cases w with
        | nil => simp [wordCost] at hcost
        | cons m ms =>
          have hm : 1 ≤ m.cost := by cases m <;> decide
          simp [wordCost] at hcost
          have hms : ms = [] := wordCost_eq_zero_iff.1 (by omega)
          subst hms
          cases m <;> simp [Move.cost, wordCost] at hcost <;> simp [wordsOfCost]
    | 2 =>
      intro w
      constructor
      · intro hw
        simp only [wordsOfCost, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with (((rfl | rfl) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
        · rfl
        · rfl
        · rcases hu with rfl | rfl <;> rfl
        · rcases hu with rfl | rfl <;> rfl
      · intro hcost
        induction w using List.reverseRecOn with
        | nil => simp [wordCost] at hcost
        | append_singleton u m _ =>
          rw [wordCost_append] at hcost
          simp only [wordCost, Nat.add_zero] at hcost
          cases m with
          | A =>
            have hu : wordCost u = 1 := by simp [Move.cost] at hcost; omega
            simp only [wordsOfCost, List.mem_append, List.mem_map]
            left; right; exact ⟨u, (ih 1 (by omega) u).2 hu, rfl⟩
          | B =>
            have hu : wordCost u = 1 := by simp [Move.cost] at hcost; omega
            simp only [wordsOfCost, List.mem_append, List.mem_map]
            right; exact ⟨u, (ih 1 (by omega) u).2 hu, rfl⟩
          | C =>
            have hu : u = [] := wordCost_eq_zero_iff.1 (by simp [Move.cost] at hcost; omega)
            subst hu; simp [wordsOfCost]
          | D =>
            have hu : u = [] := wordCost_eq_zero_iff.1 (by simp [Move.cost] at hcost; omega)
            subst hu; simp [wordsOfCost]
          | E => simp [Move.cost] at hcost
          | F => simp [Move.cost] at hcost
    | k + 3 =>
      intro w
      constructor
      · intro hw
        simp only [wordsOfCost, List.mem_append, List.mem_map] at hw
        rcases hw with (((((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
        · rw [wordCost_append, (ih (k + 2) (by omega) u).1 hu]; rfl
        · rw [wordCost_append, (ih (k + 2) (by omega) u).1 hu]; rfl
        · rw [wordCost_append, (ih (k + 1) (by omega) u).1 hu]; rfl
        · rw [wordCost_append, (ih (k + 1) (by omega) u).1 hu]; rfl
        · rw [wordCost_append, (ih k (by omega) u).1 hu]; rfl
        · rw [wordCost_append, (ih k (by omega) u).1 hu]; rfl
      · intro hcost
        induction w using List.reverseRecOn with
        | nil => simp [wordCost] at hcost
        | append_singleton u m _ =>
          rw [wordCost_append] at hcost
          simp only [wordCost, Nat.add_zero] at hcost
          simp only [wordsOfCost, List.mem_append, List.mem_map]
          cases m with
          | A =>
            have hu : wordCost u = k + 2 := by simp [Move.cost] at hcost; omega
            left; left; left; left; left; exact ⟨u, (ih _ (by omega) u).2 hu, rfl⟩
          | B =>
            have hu : wordCost u = k + 2 := by simp [Move.cost] at hcost; omega
            left; left; left; left; right; exact ⟨u, (ih _ (by omega) u).2 hu, rfl⟩
          | C =>
            have hu : wordCost u = k + 1 := by simp [Move.cost] at hcost; omega
            left; left; left; right; exact ⟨u, (ih _ (by omega) u).2 hu, rfl⟩
          | D =>
            have hu : wordCost u = k + 1 := by simp [Move.cost] at hcost; omega
            left; left; right; exact ⟨u, (ih _ (by omega) u).2 hu, rfl⟩
          | E =>
            have hu : wordCost u = k := by simp [Move.cost] at hcost; omega
            left; right; exact ⟨u, (ih _ (by omega) u).2 hu, rfl⟩
          | F =>
            have hu : wordCost u = k := by simp [Move.cost] at hcost; omega
            right; exact ⟨u, (ih _ (by omega) u).2 hu, rfl⟩

/-- Elementary word count bound: `(wordsOfCost k).length ≤ 3 ^ k` for all `k : ℕ`. -/
lemma length_wordsOfCost_le : ∀ k : ℕ, (wordsOfCost k).length ≤ 3 ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [wordsOfCost]
    | 1 => simp [wordsOfCost]
    | 2 => simp [wordsOfCost]
    | k + 3 =>
      have h2 := ih (k + 2) (by omega)
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [wordsOfCost, List.length_append, List.length_map]
      have hpow : 3 ^ (k + 3) = 27 * 3 ^ k := by ring
      have hpow2 : 3 ^ (k + 2) = 9 * 3 ^ k := by ring
      have hpow1 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      omega

/-- Sum of `totalCap` across a list of words. -/
noncomputable def totalCapList (ws : List Word) : ℝ≥0∞ :=
  (ws.map (fun w => (wordCover w).totalCap)).sum

lemma totalCapList_append (ws₁ ws₂ : List Word) :
    totalCapList (ws₁ ++ ws₂) = totalCapList ws₁ + totalCapList ws₂ := by
  simp [totalCapList]

lemma totalCapList_map_append_le {ws : List Word} (hne : ∀ w ∈ ws, w ≠ []) (m : Move) :
    totalCapList (ws.map (· ++ [m])) ≤ moveMultiplier m * totalCapList ws := by
  induction ws with
  | nil => simp [totalCapList]
  | cons w ws ih =>
    have hw : w ≠ [] := hne w (by simp)
    have hws : ∀ u ∈ ws, u ≠ [] := fun u hu => hne u (by simp [hu])
    simp only [List.map_cons, totalCapList, List.sum_cons, mul_add]
    gcongr
    · rw [wordCover_append_singleton hw m]
      exact CellCover.totalCap_bind_le _ _ _ (totalCap_coverMove_le m)
    · exact ih hws

/-- **Master Capacity Bound:**
For every `k : ℕ`, the sum of capacities of `wordCover w` over all cost-`k` words `w` is `≤ 35 ^ k`. -/
theorem sum_wordCover_cap_le : ∀ k : ℕ, totalCapList (wordsOfCost k) ≤ (35 : ℝ≥0∞) ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp [totalCapList, wordsOfCost, wordCover, CellCover.totalCap_empty]
    | 1 =>
      simp only [totalCapList, wordsOfCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, wordCover, wordCoverFrom, initCover, CellCover.totalCap_empty, pow_one]
      exact le_trans totalCap_initCoverA_le (by norm_num)
    | 2 =>
      have h1 := ih 1 (by omega)
      have hne1 : ∀ w ∈ wordsOfCost 1, w ≠ [] := fun w hw => by
        have hc := (mem_wordsOfCost_iff 1 w).1 hw
        intro h; subst h; simp [wordCost] at hc
      simp only [wordsOfCost, totalCapList_append]
      have hCD : totalCapList [[.C], [.D]] ≤ 9 := by
        simp only [totalCapList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, wordCover, wordCoverFrom, initCover, CellCover.totalCap_empty]
        exact totalCap_initCoverC_le
      have hA := totalCapList_map_append_le hne1 .A
      have hB := totalCapList_map_append_le hne1 .B
      simp only [moveMultiplier] at hA hB
      calc totalCapList [[.C], [.D]] + totalCapList ((wordsOfCost 1).map (· ++ [.A])) +
            totalCapList ((wordsOfCost 1).map (· ++ [.B]))
          ≤ 9 + 12 * totalCapList (wordsOfCost 1) + 12 * totalCapList (wordsOfCost 1) := by gcongr
        _ ≤ 9 + 12 * (35 : ℝ≥0∞) ^ 1 + 12 * (35 : ℝ≥0∞) ^ 1 := by gcongr
        _ ≤ (35 : ℝ≥0∞) ^ 2 := by norm_num
    | k + 3 =>
      have h2 := ih (k + 2) (by omega)
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hne2 : ∀ w ∈ wordsOfCost (k + 2), w ≠ [] := fun w hw => by
        have hc := (mem_wordsOfCost_iff (k + 2) w).1 hw
        intro h; subst h; simp [wordCost] at hc
      have hne1 : ∀ w ∈ wordsOfCost (k + 1), w ≠ [] := fun w hw => by
        have hc := (mem_wordsOfCost_iff (k + 1) w).1 hw
        intro h; subst h; simp [wordCost] at hc
      have hA := totalCapList_map_append_le hne2 .A
      have hB := totalCapList_map_append_le hne2 .B
      have hC := totalCapList_map_append_le hne1 .C
      have hD := totalCapList_map_append_le hne1 .D
      have hE : totalCapList ((wordsOfCost k).map (· ++ [.E])) ≤ 228 * totalCapList (wordsOfCost k) := by
        cases k with
        | zero =>
          simp [wordsOfCost, totalCapList, wordCover, wordCoverFrom, initCover, CellCover.totalCap_empty]
        | succ k' =>
          have hne0 : ∀ w ∈ wordsOfCost (k' + 1), w ≠ [] := fun w hw => by
            have hc := (mem_wordsOfCost_iff (k' + 1) w).1 hw
            intro h; subst h; simp [wordCost] at hc
          simpa [moveMultiplier] using totalCapList_map_append_le hne0 .E
      have hF : totalCapList ((wordsOfCost k).map (· ++ [.F])) ≤ 9084 * totalCapList (wordsOfCost k) := by
        cases k with
        | zero =>
          simp [wordsOfCost, totalCapList, wordCover, wordCoverFrom, initCover, CellCover.totalCap_empty]
        | succ k' =>
          have hne0 : ∀ w ∈ wordsOfCost (k' + 1), w ≠ [] := fun w hw => by
            have hc := (mem_wordsOfCost_iff (k' + 1) w).1 hw
            intro h; subst h; simp [wordCost] at hc
          simpa [moveMultiplier] using totalCapList_map_append_le hne0 .F
      simp only [moveMultiplier] at hA hB hC hD
      simp only [wordsOfCost, totalCapList_append]
      calc totalCapList ((wordsOfCost (k + 2)).map (· ++ [.A])) +
              totalCapList ((wordsOfCost (k + 2)).map (· ++ [.B])) +
              totalCapList ((wordsOfCost (k + 1)).map (· ++ [.C])) +
              totalCapList ((wordsOfCost (k + 1)).map (· ++ [.D])) +
              totalCapList ((wordsOfCost k).map (· ++ [.E])) +
              totalCapList ((wordsOfCost k).map (· ++ [.F]))
          ≤ 12 * totalCapList (wordsOfCost (k + 2)) + 12 * totalCapList (wordsOfCost (k + 2)) +
              48 * totalCapList (wordsOfCost (k + 1)) + 48 * totalCapList (wordsOfCost (k + 1)) +
              228 * totalCapList (wordsOfCost k) + 9084 * totalCapList (wordsOfCost k) := by gcongr
        _ ≤ 12 * (35 : ℝ≥0∞) ^ (k + 2) + 12 * (35 : ℝ≥0∞) ^ (k + 2) +
              48 * (35 : ℝ≥0∞) ^ (k + 1) + 48 * (35 : ℝ≥0∞) ^ (k + 1) +
              228 * (35 : ℝ≥0∞) ^ k + 9084 * (35 : ℝ≥0∞) ^ k := by gcongr
        _ = (12 * 35 ^ 2 + 12 * 35 ^ 2 + 48 * 35 + 48 * 35 + 228 + 9084) * (35 : ℝ≥0∞) ^ k := by ring
        _ ≤ (35 ^ 3 : ℝ≥0∞) * (35 : ℝ≥0∞) ^ k := by
            gcongr; norm_num
        _ = (35 : ℝ≥0∞) ^ (k + 3) := by ring

/-- Summed capacity bound on real inputs.
For every primitive cost `k : ℕ` and every threshold `δ > 0`, the sum over all cost-`k` words `w`
of the Lebesgue measure of `{t ∈ J* | ∃ h, evalWord w t = some h ∧ 0 < h ∧ h < δ}` is at most
`35 ^ k * √δ`. -/
theorem sixMove_measure_bound (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ((wordsOfCost k).map fun w =>
      volume {t : ℝ | t ∈ Jstar ∧ ∃ h, evalWord w t = some h ∧ 0 < h ∧ h < δ}).sum ≤
    (35 : ℝ≥0∞) ^ k * ENNReal.ofReal (Real.sqrt δ) := by
  cases k with
  | zero =>
    simp only [wordsOfCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, pow_zero, one_mul, evalWord, evalWordFrom]
    by_cases hδ1 : δ ≤ 1
    · have hsub : {t : ℝ | t ∈ Jstar ∧ ∃ h, (if t ≤ 0 then none else some t) = some h ∧ 0 < h ∧ h < δ} ⊆
          Set.Ioo (0 : ℝ) δ := by
        rintro t ⟨ht, h, hev, h0, hδ'⟩
        simp only [not_le.2 (mem_Jstar_Ioo ht).1, ↓reduceIte, Option.some.injEq] at hev
        subst hev; exact ⟨h0, hδ'⟩
      refine le_trans (measure_mono hsub) ?_
      rw [Real.volume_Ioo, sub_zero]
      apply ENNReal.ofReal_le_ofReal
      have hsq : Real.sqrt δ ≤ 1 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
      calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ.le).symm
        _ ≤ 1 * Real.sqrt δ := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
        _ = Real.sqrt δ := one_mul _
    · push Not at hδ1
      have hsub : {t : ℝ | t ∈ Jstar ∧ ∃ h, (if t ≤ 0 then none else some t) = some h ∧ 0 < h ∧ h < δ} ⊆
          Set.Icc (0 : ℝ) 1 := fun t ht =>
        ⟨(mem_Jstar_Ioo ht.1).1.le, (mem_Jstar_Ioo ht.1).2.le⟩
      refine le_trans (measure_mono hsub) ?_
      rw [Real.volume_Icc, sub_zero]
      apply ENNReal.ofReal_le_ofReal
      have : (1 : ℝ) ≤ Real.sqrt δ := by rw [Real.le_sqrt (by norm_num) hδ.le]; linarith
      exact this
  | succ k' =>
    have hstep : ∀ ws : List Word, (∀ w ∈ ws, w ≠ []) →
        (ws.map fun w =>
          volume {t : ℝ | t ∈ Jstar ∧ ∃ h, evalWord w t = some h ∧ 0 < h ∧ h < δ}).sum ≤
        totalCapList ws * ENNReal.ofReal (Real.sqrt δ) := by
      intro ws hne
      induction ws with
      | nil => simp [totalCapList]
      | cons w ws ih =>
        have hw : w ≠ [] := hne w (by simp)
        have hws : ∀ u ∈ ws, u ≠ [] := fun u hu => hne u (by simp [hu])
        simp only [List.map_cons, List.sum_cons, totalCapList, add_mul]
        gcongr
        · have hsub : {t : ℝ | t ∈ Jstar ∧ ∃ h, evalWord w t = some h ∧ 0 < h ∧ h < δ} ⊆
              {t : ℝ | ∃ h, (wordCover w).covers t h ∧ h < δ} := by
            rintro t ⟨ht, h, hev, _, hhδ⟩
            exact ⟨h, covers_wordCover hw ht hev, hhδ⟩
          exact le_trans (measure_mono hsub) ((wordCover w).measure_small hδ)
        · exact ih hws
    have hne : ∀ w ∈ wordsOfCost (k' + 1), w ≠ [] := fun w hw => by
      have hc := (mem_wordsOfCost_iff (k' + 1) w).1 hw
      intro h; subst h; simp [wordCost] at hc
    refine le_trans (hstep (wordsOfCost (k' + 1)) hne) ?_
    gcongr
    exact sum_wordCover_cap_le (k' + 1)

end ShortGCD.Modulus.Capacity
