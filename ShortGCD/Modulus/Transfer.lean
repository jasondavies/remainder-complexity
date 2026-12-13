module

public import Mathlib

@[expose] public section

/-! # From real quotient histories to integer inputs

Transfer and Rankin bounds for an arbitrary fixed scheme. A preliminary
calculation treats the increasing quotients of a Pierce chain.
-/

open MeasureTheory Set Finset
open scoped Classical

namespace ShortGCD.Modulus.Transfer

/-! ## Pierce Factorial-Slope Lemma -/

/-- One step of the Pierce iteration `x ↦ a % x`, tracking value and unreduced slope. -/
def pierceVal (a b : ℕ) : ℕ → ℕ
  | 0 => b
  | n + 1 => a % pierceVal a b n

/-- The `n`-th Pierce quotient `a / x_n` (0-indexed). -/
def pierceQuot (a b n : ℕ) : ℕ := a / pierceVal a b n

/-- Unreduced slope magnitude `∏_{i < k} q_i` of the `k`-step Pierce scheme. -/
def pierceSlopeProd (a b k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, pierceQuot a b i

/-- Deterministic strict monotonicity of Pierce quotients: if `0 < a % x < x`, then
`a / x < a / (a % x)`. -/
theorem pierceQuot_strict_step {a x : ℕ} (hr_pos : 0 < a % x) (hr_lt : a % x < x) :
    a / x < a / (a % x) := by
  set q := a / x
  set r := a % x
  have hdiv : q * x + r = a := by
    rw [mul_comm]; exact Nat.div_add_mod a x
  by_cases hq : q = 0
  · have ha : a = r := by rw [hq, zero_mul, zero_add] at hdiv; exact hdiv.symm
    rw [hq, ha, Nat.div_self hr_pos]
    omega
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have h1 : q * r < q * x := Nat.mul_lt_mul_of_pos_left hr_lt hqpos
    have h2 : (q + 1) * r ≤ a := by nlinarith
    have hle : q + 1 ≤ a / r := (Nat.le_div_iff_mul_le hr_pos).2 h2
    omega

/-- If `b < a` and `pierceVal a b i > 0` for all `i ≤ k` (non-stopped through step `k`), then
all Pierce values up to `k` are strictly decreasing and positive. -/
theorem pierceVal_pos_and_strict_anti {a b k : ℕ} (hpos_all : ∀ i ≤ k, 0 < pierceVal a b i) :
    ∀ i < k, 0 < pierceVal a b (i + 1) ∧ pierceVal a b (i + 1) < pierceVal a b i := by
  intro i hi
  have hpos_next : 0 < pierceVal a b (i + 1) := hpos_all (i + 1) (by omega)
  have hpos_curr : 0 < pierceVal a b i := hpos_all i (by omega)
  exact ⟨hpos_next, Nat.mod_lt a hpos_curr⟩

/-- On every non-stopped input `0 < b < a` (`pierceVal a b i > 0` for all `i ≤ k`), the `i`-th
Pierce quotient satisfies `pierceQuot a b i ≥ i + 1` for all `i < k`. -/
theorem pierceQuot_ge_succ {a b k : ℕ} (hba : b < a) (hpos_all : ∀ i ≤ k, 0 < pierceVal a b i) :
    ∀ i < k, i + 1 ≤ pierceQuot a b i := by
  have hstep := pierceVal_pos_and_strict_anti hpos_all
  intro i hi
  induction i with
  | zero =>
    have hbpos : 0 < b := hpos_all 0 (Nat.zero_le k)
    unfold pierceQuot pierceVal
    exact Nat.div_pos (le_of_lt hba) hbpos
  | succ m ih =>
    have hm : m < k := by omega
    have ihm : m + 1 ≤ pierceQuot a b m := ih hm
    have ⟨hpos, hlt⟩ := hstep m hm
    have hltq : pierceQuot a b m < pierceQuot a b (m + 1) := by
      show a / pierceVal a b m < a / (a % pierceVal a b m)
      exact pierceQuot_strict_step hpos hlt
    omega

/-- **Pierce Factorial-Slope Lemma:** If `b < a` and the `k`-step Pierce execution is non-stopped
(`pierceVal a b i > 0` for all `i ≤ k`), then the unreduced slope magnitude `∏_{i < k} q_i` is
at least `k!`. -/
theorem pierceSlopeProd_ge_factorial {a b k : ℕ} (hba : b < a)
    (hpos_all : ∀ i ≤ k, 0 < pierceVal a b i) :
    Nat.factorial k ≤ pierceSlopeProd a b k := by
  have hq := pierceQuot_ge_succ hba hpos_all
  have hfact : ∀ n : ℕ, Nat.factorial n = ∏ i ∈ Finset.range n, (i + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ih, mul_comm]
  unfold pierceSlopeProd
  rw [hfact k]
  exact Finset.prod_le_prod fun i hi => hq i (Finset.mem_range.1 hi)

/-! ## Straight-Line Schemes and Integer / Symbolic / Real Semantics -/

/-- A single remainder instruction at step `m` picks two previously computed registers
`i, j ∈ Fin (m + 2)`. -/
structure Instr (m : ℕ) where
  lhs : Fin (m + 2)
  rhs : Fin (m + 2)

/-- A `k`-call straight-line remainder scheme. -/
abbrev Scheme (k : ℕ) := (m : Fin k) → Instr m.1

/-- Take the `t`-step prefix of a `k`-call scheme (`t ≤ k`). -/
def Scheme.take {k : ℕ} (S : Scheme k) (t : ℕ) (ht : t ≤ k) : Scheme t :=
  fun m => S ⟨m.1, lt_of_lt_of_le m.2 ht⟩

/-- Symbolic affine form `(u, w)` representing `u * p + w * b` (or `u + w * s` on reals). -/
abbrev Form := ℤ × ℤ

def Form.evalInt (f : Form) (p b : ℕ) : ℤ := f.1 * (p : ℤ) + f.2 * (b : ℤ)
def Form.evalReal (f : Form) (s : ℝ) : ℝ := (f.1 : ℝ) + (f.2 : ℝ) * s

lemma Form.evalInt_eq_mul_evalReal (f : Form) (p b : ℕ) (hp : (p : ℝ) ≠ 0) :
    (f.evalInt p b : ℝ) = (p : ℝ) * f.evalReal ((b : ℝ) / p) := by
  unfold Form.evalInt Form.evalReal
  push_cast
  field_simp [hp]

/-- Quotient product `∏_{i < t} (1 + q_i)` of a quotient vector `q : Fin t → ℕ`. -/
def qProd {t : ℕ} (q : Fin t → ℕ) : ℕ :=
  ∏ i : Fin t, (1 + q i)

lemma qProd_pos {t : ℕ} (q : Fin t → ℕ) : 0 < qProd q := by
  unfold qProd
  exact Finset.prod_pos fun i _ => by omega

/-- Append a single value to a vector `Fin (m + 2) → α`. -/
def snocReg {α : Type*} {m : ℕ} (v : Fin (m + 2) → α) (x : α) : Fin (m + 3) → α :=
  Fin.snoc v x

/-- Symbolic affine forms produced along a quotient vector `q : Fin t → ℕ`. -/
def symForms : {t : ℕ} → Scheme t → (Fin t → ℕ) → Fin (t + 2) → Form
  | 0, _, _ => ![((1 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ))]
  | t + 1, S, q =>
    let prev := symForms (S.take t (Nat.le_succ t)) (fun i => q i.castSucc)
    let ins := S ⟨t, Nat.lt_succ_self t⟩
    let fx := prev ins.lhs
    let fy := prev ins.rhs
    let qt : ℤ := q ⟨t, Nat.lt_succ_self t⟩
    Fin.snoc prev (fx.1 - qt * fy.1, fx.2 - qt * fy.2)

/-- Slope bound: every symbolic form produced along `q : Fin t → ℕ` has `|w| ≤ qProd q`. -/
theorem symForms_slope_le : ∀ {t : ℕ} (S : Scheme t) (q : Fin t → ℕ) (r : Fin (t + 2)),
    ((symForms S q r).2).natAbs ≤ qProd q
  | 0, _, _, r => by
    fin_cases r <;> simp [symForms, qProd]
  | t + 1, S, q, r => by
    have hprod : qProd q = qProd (fun i : Fin t => q i.castSucc) * (1 + q ⟨t, Nat.lt_succ_self t⟩) := by
      unfold qProd
      exact Fin.prod_univ_castSucc (fun i : Fin (t + 1) => 1 + q i)
    rw [hprod]
    set S' := S.take t (Nat.le_succ t)
    set q' := fun i : Fin t => q i.castSucc
    set qt := q ⟨t, Nat.lt_succ_self t⟩
    have ih := symForms_slope_le S' q'
    simp only [symForms]
    refine Fin.lastCases ?_ (fun i => ?_) r
    · simp only [Fin.snoc_last]
      set ins := S ⟨t, Nat.lt_succ_self t⟩
      have hx := ih ins.lhs
      have hy := ih ins.rhs
      have htri : ((symForms S' q' ins.lhs).2 - (qt : ℤ) * (symForms S' q' ins.rhs).2).natAbs
          ≤ ((symForms S' q' ins.lhs).2).natAbs + qt * ((symForms S' q' ins.rhs).2).natAbs := by
        have h1 := Int.natAbs_sub_le (symForms S' q' ins.lhs).2 ((qt : ℤ) * (symForms S' q' ins.rhs).2)
        simpa [Int.natAbs_mul] using h1
      calc _ ≤ ((symForms S' q' ins.lhs).2).natAbs + qt * ((symForms S' q' ins.rhs).2).natAbs := htri
        _ ≤ qProd q' + qt * qProd q' := Nat.add_le_add hx (Nat.mul_le_mul_left qt hy)
        _ = qProd q' * (1 + qt) := by ring
    · simp only [Fin.snoc_castSucc]
      exact le_trans (ih i) (Nat.le_mul_of_pos_right _ (by omega))

/-- Integer execution state after `t` steps: `none` if a zero divisor occurred, otherwise
`some (regs, quotients)`. -/
def execInt : {t : ℕ} → Scheme t → ℕ → ℕ → Option ((Fin (t + 2) → ℕ) × (Fin t → ℕ))
  | 0, _, p, b => some (![p, b], Fin.elim0)
  | t + 1, S, p, b =>
    match execInt (S.take t (Nat.le_succ t)) p b with
    | none => none
    | some (regs, qs) =>
      let ins := S ⟨t, Nat.lt_succ_self t⟩
      let x := regs ins.lhs
      let y := regs ins.rhs
      if y = 0 then none
      else some (Fin.snoc regs (x % y), Fin.snoc qs (x / y))

/-- Every defined integer execution agrees with `symForms` evaluated at `(p, b)`. -/
theorem execInt_eq_symForms : ∀ {t : ℕ} (S : Scheme t) (p b : ℕ)
    {regs : Fin (t + 2) → ℕ} {qs : Fin t → ℕ},
    execInt S p b = some (regs, qs) →
    ∀ r : Fin (t + 2), (regs r : ℤ) = (symForms S qs r).evalInt p b
  | 0, _, p, b, regs, qs, h, r => by
    simp only [execInt, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    fin_cases r <;> simp [symForms, Form.evalInt]
  | t + 1, S, p, b, regs, qs, h, r => by
    simp only [execInt] at h
    cases hprev : execInt (S.take t (Nat.le_succ t)) p b with
    | none => simp [hprev] at h
    | some st =>
      rcases st with ⟨regs', qs'⟩
      simp only [hprev] at h
      set ins := S ⟨t, Nat.lt_succ_self t⟩
      split_ifs at h with hy0
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hqs_init : (fun i : Fin t => (Fin.snoc qs' (regs' ins.lhs / regs' ins.rhs) : Fin (t + 1) → ℕ) i.castSucc) = qs' := by
        funext i; simp only [Fin.snoc_castSucc]
      have hqs_last : (Fin.snoc qs' (regs' ins.lhs / regs' ins.rhs) : Fin (t + 1) → ℕ) ⟨t, Nat.lt_succ_self t⟩ =
          regs' ins.lhs / regs' ins.rhs := by
        change (Fin.snoc qs' (regs' ins.lhs / regs' ins.rhs) : Fin (t + 1) → ℕ) (Fin.last t) = _
        simp only [Fin.snoc_last]
      have ih := execInt_eq_symForms (S.take t (Nat.le_succ t)) p b hprev
      simp only [symForms, hqs_init]
      refine Fin.lastCases ?_ (fun i => ?_) r
      · simp only [Fin.snoc_last]
        have hx := ih ins.lhs
        have hy := ih ins.rhs
        have hmod : ((regs' ins.lhs % regs' ins.rhs : ℕ) : ℤ) =
            (regs' ins.lhs : ℤ) - (regs' ins.lhs / regs' ins.rhs : ℕ) * (regs' ins.rhs : ℤ) := by
          have h1 : regs' ins.lhs / regs' ins.rhs * regs' ins.rhs + regs' ins.lhs % regs' ins.rhs = regs' ins.lhs := by
            rw [mul_comm]; exact Nat.div_add_mod _ _
          have h2 := congrArg (fun n : ℕ => (n : ℤ)) h1
          rw [Nat.cast_add, Nat.cast_mul] at h2
          linarith
        rw [hmod, hx, hy, hqs_last]
        unfold Form.evalInt
        ring
      · simp only [Fin.snoc_castSucc]
        exact ih i

/-- If `execInt S p b = some (regs, qs)`, then for every step `ℓ < t`, the divisor is positive
and the quotient inequalities hold for `symForms`. -/
theorem execInt_step_ineqs : ∀ {t : ℕ} (S : Scheme t) (p b : ℕ)
    {regs : Fin (t + 2) → ℕ} {qs : Fin t → ℕ},
    execInt S p b = some (regs, qs) →
    ∀ ℓ : Fin t,
      let S' := S.take ℓ.1 (le_of_lt ℓ.2)
      let q' : Fin ℓ.1 → ℕ := fun i => qs ⟨i.1, lt_trans i.2 ℓ.2⟩
      let ins := S ℓ
      0 < (symForms S' q' ins.rhs).evalInt p b ∧
      (qs ℓ : ℤ) * (symForms S' q' ins.rhs).evalInt p b ≤ (symForms S' q' ins.lhs).evalInt p b ∧
      (symForms S' q' ins.lhs).evalInt p b < ((qs ℓ + 1 : ℕ) : ℤ) * (symForms S' q' ins.rhs).evalInt p b
  | 0, _, _, _, _, _, _, ℓ => Fin.elim0 ℓ
  | t + 1, S, p, b, regs, qs, h, ℓ => by
    simp only [execInt] at h
    cases hprev : execInt (S.take t (Nat.le_succ t)) p b with
    | none => simp [hprev] at h
    | some st =>
      rcases st with ⟨regs', qs'⟩
      simp only [hprev] at h
      set ins := S ⟨t, Nat.lt_succ_self t⟩
      split_ifs at h with hy0
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine Fin.lastCases ?_ (fun i => ?_) ℓ
      · dsimp only [Fin.last]
        have hq_eq : (fun i : Fin t => (Fin.snoc qs' (regs' ins.lhs / regs' ins.rhs) : Fin (t + 1) → ℕ) ⟨i.1, lt_trans i.2 (Nat.lt_succ_self t)⟩) = qs' := by
          funext i
          change (Fin.snoc qs' (regs' ins.lhs / regs' ins.rhs) : Fin (t + 1) → ℕ) i.castSucc = qs' i
          simp only [Fin.snoc_castSucc]
        have hq_last : (Fin.snoc qs' (regs' ins.lhs / regs' ins.rhs) : Fin (t + 1) → ℕ) ⟨t, Nat.lt_succ_self t⟩ =
            regs' ins.lhs / regs' ins.rhs := by
          change (Fin.snoc qs' (regs' ins.lhs / regs' ins.rhs) : Fin (t + 1) → ℕ) (Fin.last t) = _
          simp only [Fin.snoc_last]
        rw [hq_eq, hq_last]
        have heq := execInt_eq_symForms (S.take t (Nat.le_succ t)) p b hprev
        rw [← heq ins.lhs, ← heq ins.rhs]
        have hypos : 0 < regs' ins.rhs := Nat.pos_of_ne_zero hy0
        have hdiv : regs' ins.lhs / regs' ins.rhs * regs' ins.rhs + regs' ins.lhs % regs' ins.rhs = regs' ins.lhs := by
          rw [mul_comm]; exact Nat.div_add_mod _ _
        have hmodlt : regs' ins.lhs % regs' ins.rhs < regs' ins.rhs := Nat.mod_lt _ hypos
        refine ⟨by exact_mod_cast hypos, ?_, ?_⟩
        · exact_mod_cast (show regs' ins.lhs / regs' ins.rhs * regs' ins.rhs ≤ regs' ins.lhs by omega)
        · exact_mod_cast (show regs' ins.lhs < (regs' ins.lhs / regs' ins.rhs + 1) * regs' ins.rhs by nlinarith)
      · have ih := execInt_step_ineqs (S.take t (Nat.le_succ t)) p b hprev i
        have hq_eq : (fun j : Fin i.castSucc.1 => (Fin.snoc qs' (regs' ins.lhs / regs' ins.rhs) : Fin (t + 1) → ℕ) ⟨j.1, lt_trans j.2 i.castSucc.2⟩) =
            (fun j : Fin i.castSucc.1 => qs' ⟨j.1, lt_trans j.2 i.2⟩) := by
          funext j
          change (Fin.snoc qs' (regs' ins.lhs / regs' ins.rhs) : Fin (t + 1) → ℕ) (⟨j.1, lt_trans j.2 i.2⟩ : Fin t).castSucc = _
          simp only [Fin.snoc_castSucc]
        have hq_i : (Fin.snoc qs' (regs' ins.lhs / regs' ins.rhs) : Fin (t + 1) → ℕ) i.castSucc = qs' i := by
          simp only [Fin.snoc_castSucc]
        dsimp only
        rw [hq_eq, hq_i]
        exact ih

/-- Prefix consistency of `execInt`: if `t ≤ k` and `execInt S p b = some (regs, qs)`, then
`execInt (S.take t ht) p b` is defined with the truncated registers and quotients. -/
theorem execInt_take {k : ℕ} (S : Scheme k) (p b : ℕ) :
    ∀ {t : ℕ} (ht : t ≤ k) {regs : Fin (k + 2) → ℕ} {qs : Fin k → ℕ},
    execInt S p b = some (regs, qs) →
    execInt (S.take t ht) p b =
      some (fun r => regs ⟨r.1, by omega⟩, fun i => qs ⟨i.1, lt_of_lt_of_le i.2 ht⟩) := by
  induction k with
  | zero =>
    intro t ht regs qs h
    have ht0 : t = 0 := by omega
    subst ht0
    simp only [execInt, Option.some.injEq, Prod.mk.injEq] at h ⊢
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by funext r; fin_cases r <;> rfl, by funext i; exact Fin.elim0 i⟩
  | succ m ih =>
    intro t ht regs qs h
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact h
    · simp only [execInt] at h
      cases hprev : execInt (S.take m (Nat.le_succ m)) p b with
      | none => simp [hprev] at h
      | some st =>
        rcases st with ⟨regs', qs'⟩
        simp only [hprev] at h
        split_ifs at h with hy0
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hle : t ≤ m := Nat.le_of_lt_succ hlt
        have h1 := ih (S.take m (Nat.le_succ m)) hle hprev
        have htake : (S.take m (Nat.le_succ m)).take t hle = S.take t ht := rfl
        rw [htake] at h1
        rw [h1]
        congr 1
        refine Prod.ext ?_ ?_
        · funext r
          change regs' ⟨r.1, by omega⟩ =
            (Fin.snoc regs' (regs' (S ⟨m, Nat.lt_succ_self m⟩).lhs % regs' (S ⟨m, Nat.lt_succ_self m⟩).rhs) : Fin (m + 3) → ℕ)
              (⟨r.1, by omega⟩ : Fin (m + 2)).castSucc
          simp only [Fin.snoc_castSucc]
        · funext i
          change qs' ⟨i.1, lt_of_lt_of_le i.2 hle⟩ =
            (Fin.snoc qs' (regs' (S ⟨m, Nat.lt_succ_self m⟩).lhs / regs' (S ⟨m, Nat.lt_succ_self m⟩).rhs) : Fin (m + 1) → ℕ)
              (⟨i.1, lt_of_lt_of_le i.2 hle⟩ : Fin m).castSucc
          simp only [Fin.snoc_castSucc]

/-! ## Uniqueness for a prescribed target -/

/-- A fixed form can take a given positive value below the denominator
at most once on a grid. The coefficient of the variable cannot vanish. -/
theorem unique_hit {p t : ℕ} (ht : 0 < t ∧ t < p) {f : Form}
    {b₁ b₂ : ℕ} (h1 : f.evalInt p b₁ = t) (h2 : f.evalInt p b₂ = t) : b₁ = b₂ := by
  have hw0 : f.2 ≠ 0 := by
    intro h0
    unfold Form.evalInt at h1
    rw [h0, zero_mul, add_zero] at h1
    have hdvd : (p : ℤ) ∣ t := ⟨f.1, by linarith⟩
    exact Nat.not_dvd_of_pos_of_lt ht.1 ht.2 (Int.ofNat_dvd.1 hdvd)
  unfold Form.evalInt at h1 h2
  have h : f.2 * (b₁ : ℤ) = f.2 * (b₂ : ℤ) := add_left_cancel (h1.trans h2.symm)
  exact_mod_cast mul_left_cancel₀ hw0 h

/-- Uniqueness of a unit hit on a prime grid. -/
theorem prime_unique_hit_one {p : ℕ} (hp : Nat.Prime p) {f : Form}
    {b₁ b₂ : ℕ} (h1 : f.evalInt p b₁ = 1) (h2 : f.evalInt p b₂ = 1) : b₁ = b₂ :=
  unique_hit (t := 1) ⟨Nat.one_pos, hp.one_lt⟩ (by simpa) (by simpa)

/-- A separate observation on prime grids. The transfer theorem below
only follows defined prefixes and does not need this small-slope test. -/
theorem prime_no_accidental_zero {p : ℕ} (hp : Nat.Prime p) {f : Form} (hw : f.2.natAbs < p)
    {b : ℕ} (hb : 1 ≤ b ∧ b < p) (h0 : f.evalInt p b = 0) : f = (0, 0) := by
  unfold Form.evalInt at h0
  have hdvd : (p : ℤ) ∣ f.2 * (b : ℤ) := ⟨-f.1, by linarith⟩
  have hdvd_nat : p ∣ f.2.natAbs * b := by
    have := Int.natAbs_dvd_natAbs.2 hdvd
    simpa [Int.natAbs_mul] using this
  rcases hp.dvd_mul.1 hdvd_nat with hpw | hpb
  · have hwz : f.2.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hpw hw
    have hw0 : f.2 = 0 := Int.natAbs_eq_zero.1 hwz
    rw [hw0, zero_mul, add_zero] at h0
    have hu0 : f.1 = 0 := (mul_eq_zero.1 h0).resolve_right (by exact_mod_cast hp.ne_zero)
    exact Prod.ext hu0 hw0
  · exfalso
    have : b = 0 := Nat.eq_zero_of_dvd_of_lt hpb hb.2
    omega

/-! ## Real Execution and Pairwise-Disjoint Crossing Intervals -/

/-- Real execution state after `t` steps on `(1, s)`: `none` if a divisor is `≤ 0`, otherwise
`some (regs, quotients)` where quotients are `⌊x / y⌋₊`. -/
noncomputable def execReal : {t : ℕ} → Scheme t → ℝ → Option ((Fin (t + 2) → ℝ) × (Fin t → ℕ))
  | 0, _, s => some (![1, s], Fin.elim0)
  | t + 1, S, s =>
    match execReal (S.take t (Nat.le_succ t)) s with
    | none => none
    | some (regs, qs) =>
      let ins := S ⟨t, Nat.lt_succ_self t⟩
      let x := regs ins.lhs
      let y := regs ins.rhs
      if y ≤ 0 then none
      else
        let q := Nat.floor (x / y)
        some (Fin.snoc regs (x - (q : ℝ) * y), Fin.snoc qs q)

/-- The real crossing interval `crossingCell S t q' X` for a first crossing at step `t`
(0-indexed `t : Fin k`, meaning the `(t+1)`-st call crosses `X` after prefix `q' : Fin t.1 → ℕ`
with `qProd q' ≤ X`). -/
def crossingCell {k : ℕ} (S : Scheme k) (t : Fin k) (q' : Fin t.1 → ℕ) (X : ℕ) : Set ℝ :=
  { s ∈ Set.Ioo (0 : ℝ) 1 |
    (∀ ℓ : Fin t.1,
      let S' := S.take ℓ.1 (by omega)
      let q'' : Fin ℓ.1 → ℕ := fun i => q' ⟨i.1, lt_trans i.2 ℓ.2⟩
      let ins := S ⟨ℓ.1, lt_trans ℓ.2 t.2⟩
      0 < (symForms S' q'' ins.rhs).evalReal s ∧
      (q' ℓ : ℝ) * (symForms S' q'' ins.rhs).evalReal s ≤ (symForms S' q'' ins.lhs).evalReal s ∧
      (symForms S' q'' ins.lhs).evalReal s < ((q' ℓ + 1 : ℕ) : ℝ) * (symForms S' q'' ins.rhs).evalReal s)
    ∧
    let St := S.take t.1 (le_of_lt t.2)
    let inst := S t
    0 < (symForms St q' inst.rhs).evalReal s ∧
    ((X / qProd q' : ℕ) : ℝ) * (symForms St q' inst.rhs).evalReal s ≤ (symForms St q' inst.lhs).evalReal s }

/-- Every `crossingCell` is a convex subset of `ℝ` (hence an interval). -/
theorem crossingCell_convex {k : ℕ} (S : Scheme k) (t : Fin k) (q' : Fin t.1 → ℕ) (X : ℕ) :
    Convex ℝ (crossingCell S t q' X) := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  simp only [smul_eq_mul]
  have hlin : ∀ (f : Form), f.evalReal (a * s₁ + b * s₂) = a * f.evalReal s₁ + b * f.evalReal s₂ := by
    intro f; unfold Form.evalReal
    have : (f.1 : ℝ) = (a + b) * (f.1 : ℝ) := by rw [hab, one_mul]
    linarith
  have hpos : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < a * x + b * y := by
    intro x y hx hy
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_mul, zero_add]; nlinarith
    · nlinarith
  have hlt : ∀ {x₁ y₁ x₂ y₂ : ℝ}, x₁ < y₁ → x₂ < y₂ → a * x₁ + b * x₂ < a * y₁ + b * y₂ := by
    intro x₁ y₁ x₂ y₂ h1 h2
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_mul, zero_add, zero_mul, zero_add]; nlinarith
    · nlinarith
  refine ⟨⟨hpos hs₁.1.1 hs₂.1.1, by have := hlt hs₁.1.2 hs₂.1.2; linarith⟩, ?_, ?_, ?_⟩
  · intro ℓ
    rcases hs₁.2.1 ℓ with ⟨h1p, h1l, h1u⟩
    rcases hs₂.2.1 ℓ with ⟨h2p, h2l, h2u⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hlin]; exact hpos h1p h2p
    · rw [hlin, hlin]; nlinarith
    · rw [hlin, hlin]
      have := hlt h1u h2u
      linarith
  · rw [hlin]; exact hpos hs₁.2.2.1 hs₂.2.2.1
  · rw [hlin, hlin]; nlinarith [hs₁.2.2.2, hs₂.2.2.2]

/-- On `s ∈ crossingCell S t q' X`, the real execution `execReal (S.take m hm) s` is defined for
every `m ≤ t.1` and matches `symForms` and `q'`. -/
lemma execReal_on_crossingCell_prefix {k : ℕ} (S : Scheme k) (t : Fin k) (q' : Fin t.1 → ℕ)
    (X : ℕ) {s : ℝ} (hs : s ∈ crossingCell S t q' X) :
    ∀ (m : ℕ) (hm : m ≤ t.1),
      execReal (S.take m (le_trans hm (le_of_lt t.2))) s =
        some (fun r => (symForms (S.take m (le_trans hm (le_of_lt t.2))) (fun i => q' ⟨i.1, lt_of_lt_of_le i.2 hm⟩) r).evalReal s,
              fun i => q' ⟨i.1, lt_of_lt_of_le i.2 hm⟩) := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [execReal, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · funext r; fin_cases r <;> simp [symForms, Form.evalReal]
    · funext i; exact Fin.elim0 i
  | succ n ih =>
    intro hm
    have hn : n ≤ t.1 := Nat.le_of_succ_le hm
    have hprev := ih hn
    simp only [execReal]
    have htake : (S.take (n + 1) (le_trans hm (le_of_lt t.2))).take n (Nat.le_succ n) =
        S.take n (le_trans hn (le_of_lt t.2)) := rfl
    rw [htake, hprev]
    have hℓ := hs.2.1 ⟨n, hm⟩
    rcases hℓ with ⟨hypos, hlo, hhi⟩
    have hnotle : ¬ (symForms (S.take n (le_trans hn (le_of_lt t.2))) (fun i => q' ⟨i.1, lt_of_lt_of_le i.2 hn⟩)
        (S ⟨n, lt_of_lt_of_le hm (le_of_lt t.2)⟩).rhs).evalReal s ≤ 0 := not_le.2 hypos
    simp only [Scheme.take, hnotle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    have hfloor : Nat.floor
        ((symForms (S.take n (le_trans hn (le_of_lt t.2))) (fun i => q' ⟨i.1, lt_of_lt_of_le i.2 hn⟩)
            (S ⟨n, lt_of_lt_of_le hm (le_of_lt t.2)⟩).lhs).evalReal s /
          (symForms (S.take n (le_trans hn (le_of_lt t.2))) (fun i => q' ⟨i.1, lt_of_lt_of_le i.2 hn⟩)
            (S ⟨n, lt_of_lt_of_le hm (le_of_lt t.2)⟩).rhs).evalReal s) = q' ⟨n, hm⟩ := by
      rw [Nat.floor_eq_iff]
      · refine ⟨(le_div_iff₀ hypos).2 hlo, (div_lt_iff₀ hypos).2 (by exact_mod_cast hhi)⟩
      · exact div_nonneg (le_trans (mul_nonneg (Nat.cast_nonneg _) hypos.le) hlo) hypos.le
    rw [hfloor]
    have hq_sub : (fun i : Fin n => q' ⟨i.castSucc.1, lt_of_lt_of_le i.castSucc.2 hm⟩) =
        (fun i : Fin n => q' ⟨i.1, lt_of_lt_of_le i.2 hn⟩) := rfl
    refine ⟨?_, ?_⟩
    · funext r
      refine Fin.lastCases ?_ (fun i => ?_) r
      · simp only [Fin.snoc_last, symForms, htake, hq_sub, Scheme.take, Form.evalReal]
        push_cast; ring
      · simp only [Fin.snoc_castSucc, symForms, htake, hq_sub]
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]; rfl
      · simp only [Fin.snoc_castSucc]; rfl

/-- The real crossing event: there exists a step `t < k` such that the `(t+1)`-st real step is
defined and `qProd qs > X`. -/
def realCrossingEvent {k : ℕ} (S : Scheme k) (X : ℕ) : Set ℝ :=
  { s ∈ Set.Ioo (0 : ℝ) 1 |
    ∃ (t : Fin k) (regs : Fin (t.1 + 3) → ℝ) (qs : Fin (t.1 + 1) → ℕ),
      execReal (S.take (t.1 + 1) t.2) s = some (regs, qs) ∧ X < qProd qs }

/-- Every `crossingCell S t q' X` (with `qProd q' ≤ X`) is contained in `realCrossingEvent S X`,
and realizes `t` as the *exact first* crossing step with exact prefix `q'`. -/
theorem crossingCell_mem_and_first {k : ℕ} (S : Scheme k) (t : Fin k) (q' : Fin t.1 → ℕ)
    (X : ℕ) (hq' : qProd q' ≤ X) {s : ℝ} (hs : s ∈ crossingCell S t q' X) :
    s ∈ realCrossingEvent S X ∧
    (∀ (m : ℕ) (hm : m ≤ t.1) (regs : Fin (m + 2) → ℝ) (qs : Fin m → ℕ),
      execReal (S.take m (le_trans hm (le_of_lt t.2))) s = some (regs, qs) →
      qProd qs ≤ X) := by
  have hpre := execReal_on_crossingCell_prefix S t q' X hs
  have ht_pre := hpre t.1 le_rfl
  -- Compute execReal at t.1 + 1
  have hstep_t : ∃ regs qs, execReal (S.take (t.1 + 1) t.2) s = some (regs, qs) ∧ X < qProd qs := by
    simp only [execReal]
    have htake : (S.take (t.1 + 1) t.2).take t.1 (Nat.le_succ t.1) = S.take t.1 (le_of_lt t.2) := rfl
    rw [htake, ht_pre]
    rcases hs.2.2 with ⟨hypos, hlo⟩
    have hnotle : ¬ (symForms (S.take t.1 (le_of_lt t.2)) q' (S t).rhs).evalReal s ≤ 0 := not_le.2 hypos
    simp only [Scheme.take, hnotle, ↓reduceIte]
    refine ⟨_, _, rfl, ?_⟩
    set qt := Nat.floor ((symForms (S.take t.1 (le_of_lt t.2)) q' (S t).lhs).evalReal s /
        (symForms (S.take t.1 (le_of_lt t.2)) q' (S t).rhs).evalReal s)
    have hqt_ge : X / qProd q' ≤ qt :=
      Nat.le_floor ((le_div_iff₀ hypos).2 hlo)
    have hprod_eq : qProd (Fin.snoc q' qt : Fin (t.1 + 1) → ℕ) = qProd q' * (1 + qt) := by
      unfold qProd
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hprod_eq]
    have hMpos : 0 < qProd q' := qProd_pos q'
    have h1 : X < qProd q' * (1 + X / qProd q') := by
      have := Nat.lt_mul_div_succ X hMpos
      linarith
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (by omega))
  refine ⟨⟨hs.1, t, hstep_t⟩, ?_⟩
  intro m hm regs qs hexec
  rw [hpre m hm] at hexec
  simp only [Option.some.injEq, Prod.mk.injEq] at hexec
  rcases hexec with ⟨_, rfl⟩
  -- Product of prefix of q' divides qProd q' ≤ X
  have hle : qProd (fun i : Fin m => q' ⟨i.1, lt_of_lt_of_le i.2 hm⟩) ≤ qProd q' := by
    unfold qProd
    let e : Fin m ↪ Fin t.1 := ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hm⟩, fun a b h => Fin.ext (by simpa using h)⟩
    have hmap : (∏ i : Fin m, (1 + q' (e i))) = ∏ j ∈ Finset.univ.map e, (1 + q' j) :=
      (Finset.prod_map Finset.univ e (fun j => 1 + q' j)).symm
    change (∏ i : Fin m, (1 + q' (e i))) ≤ ∏ j : Fin t.1, (1 + q' j)
    rw [hmap]
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) (fun j _ _ => by omega)
  exact le_trans hle hq'

/-- Distinct pairs `(t₁, q₁') ≠ (t₂, q₂')` (both with `qProd ≤ X`) have pairwise disjoint
`crossingCell`s. -/
theorem crossingCell_pairwiseDisjoint {k : ℕ} (S : Scheme k) (X : ℕ) :
    ∀ {t₁ t₂ : Fin k} {q₁' : Fin t₁.1 → ℕ} {q₂' : Fin t₂.1 → ℕ},
      qProd q₁' ≤ X → qProd q₂' ≤ X →
      (s : ℝ) → s ∈ crossingCell S t₁ q₁' X → s ∈ crossingCell S t₂ q₂' X →
      (⟨t₁, q₁'⟩ : Σ t : Fin k, Fin t.1 → ℕ) = ⟨t₂, q₂'⟩ := by
  intro t₁ t₂ q₁' q₂' hq₁ hq₂ s hs₁ hs₂
  have hf₁ := crossingCell_mem_and_first S t₁ q₁' X hq₁ hs₁
  have hf₂ := crossingCell_mem_and_first S t₂ q₂' X hq₂ hs₂
  have hpre₁ := execReal_on_crossingCell_prefix S t₁ q₁' X hs₁
  have hpre₂ := execReal_on_crossingCell_prefix S t₂ q₂' X hs₂
  have ht_eq : t₁ = t₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · -- t₁ + 1 ≤ t₂, contradicts first-crossing of t₂
      have ⟨regs, qs, hexec, hgtX⟩ : ∃ regs qs, execReal (S.take (t₁.1 + 1) t₁.2) s = some (regs, qs) ∧ X < qProd qs := by
        -- reprove from hs₁
        simp only [execReal]
        have htake : (S.take (t₁.1 + 1) t₁.2).take t₁.1 (Nat.le_succ t₁.1) = S.take t₁.1 (le_of_lt t₁.2) := rfl
        rw [htake, hpre₁ t₁.1 le_rfl]
        rcases hs₁.2.2 with ⟨hypos, hlo⟩
        have hnotle : ¬ (symForms (S.take t₁.1 (le_of_lt t₁.2)) q₁' (S t₁).rhs).evalReal s ≤ 0 := not_le.2 hypos
        simp only [Scheme.take, hnotle, ↓reduceIte]
        refine ⟨_, _, rfl, ?_⟩
        set qt := Nat.floor ((symForms (S.take t₁.1 (le_of_lt t₁.2)) q₁' (S t₁).lhs).evalReal s /
            (symForms (S.take t₁.1 (le_of_lt t₁.2)) q₁' (S t₁).rhs).evalReal s)
        have hqt_ge : X / qProd q₁' ≤ qt := Nat.le_floor ((le_div_iff₀ hypos).2 hlo)
        have hprod_eq : qProd (Fin.snoc q₁' qt : Fin (t₁.1 + 1) → ℕ) = qProd q₁' * (1 + qt) := by
          unfold qProd; rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hprod_eq]
        have h1 : X < qProd q₁' * (1 + X / qProd q₁') := by
          have := Nat.lt_mul_div_succ X (qProd_pos q₁'); linarith
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (by omega))
      have hleX := hf₂.2 (t₁.1 + 1) hlt regs qs hexec
      omega
    · have ⟨regs, qs, hexec, hgtX⟩ : ∃ regs qs, execReal (S.take (t₂.1 + 1) t₂.2) s = some (regs, qs) ∧ X < qProd qs := by
        simp only [execReal]
        have htake : (S.take (t₂.1 + 1) t₂.2).take t₂.1 (Nat.le_succ t₂.1) = S.take t₂.1 (le_of_lt t₂.2) := rfl
        rw [htake, hpre₂ t₂.1 le_rfl]
        rcases hs₂.2.2 with ⟨hypos, hlo⟩
        have hnotle : ¬ (symForms (S.take t₂.1 (le_of_lt t₂.2)) q₂' (S t₂).rhs).evalReal s ≤ 0 := not_le.2 hypos
        simp only [Scheme.take, hnotle, ↓reduceIte]
        refine ⟨_, _, rfl, ?_⟩
        set qt := Nat.floor ((symForms (S.take t₂.1 (le_of_lt t₂.2)) q₂' (S t₂).lhs).evalReal s /
            (symForms (S.take t₂.1 (le_of_lt t₂.2)) q₂' (S t₂).rhs).evalReal s)
        have hqt_ge : X / qProd q₂' ≤ qt := Nat.le_floor ((le_div_iff₀ hypos).2 hlo)
        have hprod_eq : qProd (Fin.snoc q₂' qt : Fin (t₂.1 + 1) → ℕ) = qProd q₂' * (1 + qt) := by
          unfold qProd; rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hprod_eq]
        have h1 : X < qProd q₂' * (1 + X / qProd q₂') := by
          have := Nat.lt_mul_div_succ X (qProd_pos q₂'); linarith
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (by omega))
      have hleX := hf₁.2 (t₂.1 + 1) hgt regs qs hexec
      omega
  subst ht_eq
  have heq := (hpre₁ t₁.1 le_rfl).symm.trans (hpre₂ t₁.1 le_rfl)
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  exact congrArg (Sigma.mk t₁) heq.2

/-! ## Lattice-Point Count in Any Convex Subset of `(0, 1)` -/

/-- For any positive integer `p` and any convex subset `I ⊆ (0, 1)`, the number of
integers `b ∈ {1, ..., p - 1}` with `b / p ∈ I` is at most `p * (volume I).toReal + 1`. -/
theorem card_rationals_in_convex_le {p : ℕ} (hp : 0 < p) {I : Set ℝ}
    (hI_conv : Convex ℝ I) (hI_sub : I ⊆ Set.Ioo (0 : ℝ) 1) :
    (((Finset.Ioo 0 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ I)).card : ℝ)
      ≤ (p : ℝ) * (volume I).toReal + 1 := by
  set S : Finset ℕ := (Finset.Ioo 0 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ I)
  by_cases hne : S.Nonempty
  · set bmin : ℕ := S.min' hne
    set bmax : ℕ := S.max' hne
    have hmin_mem : bmin ∈ S := Finset.min'_mem S hne
    have hmax_mem : bmax ∈ S := Finset.max'_mem S hne
    have hmin_le_max : bmin ≤ bmax := Finset.min'_le S bmax hmax_mem
    have hcard_le : S.card ≤ bmax - bmin + 1 := by
      have hsub : S ⊆ Finset.Icc bmin bmax := fun b hb =>
        Finset.mem_Icc.2 ⟨Finset.min'_le S b hb, Finset.le_max' S b hb⟩
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      omega
    have hIcc_sub : Set.Icc ((bmin : ℝ) / p) ((bmax : ℝ) / p) ⊆ I :=
      hI_conv.ordConnected.out (Finset.mem_filter.1 hmin_mem).2 (Finset.mem_filter.1 hmax_mem).2
    have hvol_le : volume (Set.Icc ((bmin : ℝ) / p) ((bmax : ℝ) / p)) ≤ volume I :=
      measure_mono hIcc_sub
    have hvol_fin : volume I ≠ ⊤ := by
      have h1 : volume I ≤ volume (Set.Ioo (0 : ℝ) 1) := measure_mono hI_sub
      rw [Real.volume_Ioo] at h1
      exact ne_top_of_le_ne_top (by simp) h1
    have hvol_real : (bmax : ℝ) / p - (bmin : ℝ) / p ≤ (volume I).toReal := by
      have h1 := ENNReal.toReal_mono hvol_fin hvol_le
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by
        have hp' : (0 : ℝ) < p := by exact_mod_cast hp
        have hle' : (bmin : ℝ) ≤ bmax := by exact_mod_cast hmin_le_max
        exact sub_nonneg.2 (div_le_div_of_nonneg_right hle' hp'.le))] at h1
      exact h1
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have hdiff : ((bmax - bmin : ℕ) : ℝ) ≤ (p : ℝ) * (volume I).toReal := by
      rw [Nat.cast_sub hmin_le_max]
      have := mul_le_mul_of_nonneg_left hvol_real hpR.le
      have hmul : (p : ℝ) * ((bmax : ℝ) / p - (bmin : ℝ) / p) = (bmax : ℝ) - bmin := by
        field_simp [hpR.ne']
      linarith
    have hcardR : (S.card : ℝ) ≤ ((bmax - bmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

/-! ## Finite Quotient-Tuple Set and Main Transfer Theorem -/

/-- The finite set of quotient vectors `q : Fin t → ℕ` with `qProd q ≤ X`. -/
def smallTuples (t X : ℕ) : Finset (Fin t → ℕ) :=
  (Fintype.piFinset (fun _ : Fin t => Finset.range X)).filter (fun q => qProd q ≤ X)

lemma mem_smallTuples_iff {t X : ℕ} {q : Fin t → ℕ} :
    q ∈ smallTuples t X ↔ qProd q ≤ X := by
  unfold smallTuples
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro hle i
  have h1 : 1 + q i ≤ qProd q := by
    unfold qProd
    have hsub : ({i} : Finset (Fin t)) ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.prod_le_prod_of_subset_of_one_le (f := fun j : Fin t => 1 + q j) hsub
      (fun j _ _ => by omega)
    simpa using this
  omega

/-- Monotonicity of `smallTuples.card` in `t`: for `t ≤ k`, `(smallTuples t X).card ≤ (smallTuples k X).card`. -/
theorem card_smallTuples_mono {t k X : ℕ} (htk : t ≤ k) :
    (smallTuples t X).card ≤ (smallTuples k X).card := by
  refine Finset.card_le_card_of_injOn
    (fun (q : Fin t → ℕ) (i : Fin k) => if h : i.1 < t then q ⟨i.1, h⟩ else 0) ?_ ?_
  · intro q hq
    have hq' : qProd q ≤ X := mem_smallTuples_iff.1 (Finset.mem_coe.1 hq)
    rw [Finset.mem_coe, mem_smallTuples_iff]
    -- Extending by zeros multiplies qProd by 1
    have heq : qProd (fun i : Fin k => if h : i.1 < t then q ⟨i.1, h⟩ else 0) = qProd q := by
      unfold qProd
      let emb : Fin t ↪ Fin k := ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 htk⟩,
        fun a b h => Fin.ext (by simpa using h)⟩
      have h1 : (∏ i : Fin k, (1 + if h : i.1 < t then q ⟨i.1, h⟩ else 0))
          = ∏ i ∈ Finset.univ.map emb, (1 + if h : i.1 < t then q ⟨i.1, h⟩ else 0) := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
        have hnot : ¬ j.1 < t := by
          intro hlt
          apply hj
          exact Finset.mem_map.2 ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hnot]
      rw [h1, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      change (1 + if h : i.1 < t then q ⟨i.1, h⟩ else 0) = 1 + q i
      simp [i.2]
    rw [heq]; exact hq'
  · intro q₁ _ q₂ _ heq
    funext i
    have h := congrFun heq ⟨i.1, lt_of_lt_of_le i.2 htk⟩
    simpa [i.2] using h

/-- Some defined nonempty prefix ends in a member of the target set. -/
def producesIn (T : Finset ℕ) {k : ℕ} (S : Scheme k) (p b : ℕ) : Prop :=
  ∃ (r : Fin k) (regs : Fin (r.1 + 3) → ℕ) (qs : Fin (r.1 + 1) → ℕ),
    execInt (S.take (r.1 + 1) r.2) p b = some (regs, qs) ∧ regs (Fin.last (r.1 + 2)) ∈ T

/-- Quotient-product transfer on an arbitrary grid. The boundary cost
counts the input intervals and the possible positive targets separately. -/
theorem quotient_transfer {k m : ℕ} (S : Scheme k) {p X : ℕ}
    (hp : 0 < p) (hXpos : 1 ≤ X) {T : Finset ℕ} (hT : ∀ t ∈ T, 0 < t ∧ t < p)
    (J : Fin m → Set ℝ)
    (hJ_conv : ∀ u, Convex ℝ (J u))
    (hJ_sub : ∀ u, J u ⊆ Set.Ioo (0 : ℝ) 1)
    (hJ_disj : Pairwise (fun u v => Disjoint (J u) (J v))) :
    let Jstar := ⋃ u, J u
    (((Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Jstar ∧ producesIn T S p b)).card : ℝ)
      ≤ (p : ℝ) * (volume (Jstar ∩ realCrossingEvent S X)).toReal
        + ((m + T.card : ℕ) : ℝ) * (k : ℝ) * ((smallTuples k X).card : ℝ) := by
  intro Jstar
  set Hits : Finset ℕ := (Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Jstar ∧ producesIn T S p b)
  -- Split Hits into Event A (some hitting prefix r has qProd qs ≤ X) and Event B (all hitting prefixes have qProd qs > X)
  set EventA : Finset ℕ := Hits.filter (fun b =>
    ∃ (r : Fin k) (regs : Fin (r.1 + 3) → ℕ) (qs : Fin (r.1 + 1) → ℕ),
      execInt (S.take (r.1 + 1) r.2) p b = some (regs, qs) ∧
      regs (Fin.last (r.1 + 2)) ∈ T ∧ qProd qs ≤ X)
  set EventB : Finset ℕ := Hits.filter (fun b =>
    ¬ ∃ (r : Fin k) (regs : Fin (r.1 + 3) → ℕ) (qs : Fin (r.1 + 1) → ℕ),
      execInt (S.take (r.1 + 1) r.2) p b = some (regs, qs) ∧
      regs (Fin.last (r.1 + 2)) ∈ T ∧ qProd qs ≤ X)
  have hsplit : Hits.card = EventA.card + EventB.card :=
    (Finset.card_filter_add_card_filter_not (s := Hits) _).symm
  -- Record the target along with the hitting history.
  have hEventA : EventA.card ≤ T.card * (k * (smallTuples k X).card) := by
    let idxSet : Finset (Σ r : Fin k, Fin (r.1 + 1) → ℕ) :=
      Finset.univ.sigma (fun r : Fin k => smallTuples (r.1 + 1) X)
    let output : (Σ r : Fin k, Fin (r.1 + 1) → ℕ) → Form := fun i =>
      symForms (S.take (i.1.1 + 1) i.1.2) i.2 (Fin.last (i.1.1 + 2))
    have hA_le_idx : EventA.card ≤ (T ×ˢ idxSet).card := by
      by_cases hEmpty : EventA.Nonempty
      · have hchoose : ∀ b ∈ EventA, ∃ pair ∈ T ×ˢ idxSet,
            (output pair.2).evalInt p b = pair.1 := by
          intro b hb
          obtain ⟨r, regs, qs, hexec, ht, hq⟩ := (Finset.mem_filter.1 hb).2
          refine ⟨(regs (Fin.last (r.1 + 2)), ⟨r, qs⟩), Finset.mem_product.2 ⟨ht, ?_⟩, ?_⟩
          · exact Finset.mem_sigma.2 ⟨Finset.mem_univ r, mem_smallTuples_iff.2 hq⟩
          · dsimp only [output]
            rw [← execInt_eq_symForms _ p b hexec]
        choose f hf_mem hf_wit using hchoose
        obtain ⟨b0, hb0⟩ := hEmpty
        refine Finset.card_le_card_of_injOn (fun b => if hb : b ∈ EventA then f b hb else f b0 hb0) ?_ ?_
        · intro b hb
          have hb' : b ∈ EventA := Finset.mem_coe.1 hb
          simpa only [Finset.mem_coe, hb', ↓reduceDIte] using hf_mem b hb'
        · intro b₁ hb₁ b₂ hb₂ heq
          have hb₁' : b₁ ∈ EventA := Finset.mem_coe.1 hb₁
          have hb₂' : b₂ ∈ EventA := Finset.mem_coe.1 hb₂
          simp only [hb₁', hb₂', ↓reduceDIte] at heq
          have h1 := hf_wit b₁ hb₁'
          rw [heq] at h1
          exact unique_hit (hT _ (Finset.mem_product.1 (hf_mem b₂ hb₂')).1) h1 (hf_wit b₂ hb₂')
      · rw [Finset.not_nonempty_iff_eq_empty.1 hEmpty, Finset.card_empty]
        exact Nat.zero_le _
    have hidx_card : idxSet.card ≤ k * (smallTuples k X).card := by
      rw [Finset.card_sigma]
      calc ∑ r : Fin k, (smallTuples (r.1 + 1) X).card
          ≤ ∑ _r : Fin k, (smallTuples k X).card :=
            Finset.sum_le_sum fun r _ => card_smallTuples_mono r.2
        _ = k * (smallTuples k X).card := by simp
    rw [Finset.card_product] at hA_le_idx
    exact le_trans hA_le_idx (Nat.mul_le_mul_left _ hidx_card)
  -- === Bound Event B: ≤ p * volume(Jstar ∩ realCrossingEvent S X).toReal + m * k * (smallTuples k X).card ===
  -- For every b ∈ EventB, find the unique first crossing (t, q') with qProd q' ≤ X and b/p ∈ crossingCell S t q' X.
  let crossIdx : Finset (Σ t : Fin k, Fin t.1 → ℕ) :=
    Finset.univ.sigma (fun t : Fin k => smallTuples t.1 X)
  have hB_cover : ∀ b ∈ EventB, ∃ c ∈ crossIdx, ((b : ℝ) / p) ∈ Jstar ∩ crossingCell S c.1 c.2 X := by
    intro b hb
    have hHit := (Finset.mem_filter.1 hb).1
    have hnotA := (Finset.mem_filter.1 hb).2
    have hb_Ioo := Finset.mem_Ioo.1 (Finset.mem_filter.1 hHit).1
    have hb_Jstar := (Finset.mem_filter.1 hHit).2.1
    obtain ⟨r, regs, qs, hexec, h1⟩ := (Finset.mem_filter.1 hHit).2.2
    have hgtX : X < qProd qs := by
      by_contra hle
      exact hnotA ⟨r, regs, qs, hexec, h1, not_lt.1 hle⟩
    -- Find the first index t ≤ r with qProd (prefix of length t+1) > X
    have hex_cross : ∃ t : ℕ, ∃ ht : t < r.1 + 1,
        X < qProd (fun i : Fin (t + 1) => qs ⟨i.1, lt_of_lt_of_le i.2 ht⟩) :=
      ⟨r.1, Nat.lt_succ_self r.1, hgtX⟩
    let t0 := Nat.find hex_cross
    have ht0_spec := Nat.find_spec hex_cross
    obtain ⟨ht0_lt, ht0_gt⟩ := ht0_spec
    have ht0_k : t0 < k := lt_of_lt_of_le ht0_lt r.2
    let tFin : Fin k := ⟨t0, ht0_k⟩
    let q' : Fin t0 → ℕ := fun i => qs ⟨i.1, lt_trans i.2 ht0_lt⟩
    have hq'_le : qProd q' ≤ X := by
      rcases Nat.eq_zero_or_pos t0 with ht0 | ht0
      · have hprod1 : qProd q' = 1 := by
          unfold qProd
          exact Finset.prod_eq_one fun i _ => absurd i.2 (by omega)
        omega
      · have hmin := Nat.find_min hex_cross (show t0 - 1 < t0 by omega)
        push Not at hmin
        have h := hmin (by omega)
        have heq_p : qProd q' = qProd (fun i : Fin (t0 - 1 + 1) => qs ⟨i.1, by omega⟩) := by
          unfold qProd
          refine Finset.prod_bij (fun (i : Fin t0) _ => (⟨i.1, by omega⟩ : Fin (t0 - 1 + 1)))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ he => Fin.ext (by simpa using he))
            (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        rw [heq_p]; exact h
    refine ⟨⟨tFin, q'⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ tFin, mem_smallTuples_iff.2 hq'_le⟩, hb_Jstar, ?_⟩
    -- Prove (b : ℝ)/p ∈ crossingCell S tFin q' X
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have hb_unit : ((b : ℝ) / p) ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos (by exact_mod_cast (by omega : 0 < b)) hpR,
              (div_lt_one hpR).2 (by exact_mod_cast hb_Ioo.2)⟩
    have hexec_t := execInt_take (S.take (r.1 + 1) r.2) p b ht0_lt hexec
    have hineqs := execInt_step_ineqs (S.take (r.1 + 1) r.2) p b hexec
    refine ⟨hb_unit, ?_, ?_, ?_⟩
    · intro ℓ
      have hℓ_r : ℓ.1 < r.1 + 1 := lt_trans ℓ.2 ht0_lt
      have hℓ := hineqs ⟨ℓ.1, hℓ_r⟩
      rcases hℓ with ⟨hpos, hlo, hhi⟩
      have hconv : ∀ (f : Form), (f.evalInt p b : ℝ) = (p : ℝ) * f.evalReal ((b : ℝ) / p) :=
        fun f => Form.evalInt_eq_mul_evalReal f p b hpR.ne'
      have hposR : (0 : ℝ) < (p : ℝ) * (symForms (S.take ℓ.1 (by omega)) (fun i => q' ⟨i.1, lt_trans i.2 ℓ.2⟩) (S ⟨ℓ.1, lt_trans ℓ.2 tFin.2⟩).rhs).evalReal ((b : ℝ) / p) := by
        rw [← hconv]; exact_mod_cast hpos
      have hloR : (q' ℓ : ℝ) * ((p : ℝ) * (symForms (S.take ℓ.1 (by omega)) (fun i => q' ⟨i.1, lt_trans i.2 ℓ.2⟩) (S ⟨ℓ.1, lt_trans ℓ.2 tFin.2⟩).rhs).evalReal ((b : ℝ) / p))
          ≤ (p : ℝ) * (symForms (S.take ℓ.1 (by omega)) (fun i => q' ⟨i.1, lt_trans i.2 ℓ.2⟩) (S ⟨ℓ.1, lt_trans ℓ.2 tFin.2⟩).lhs).evalReal ((b : ℝ) / p) := by
        rw [← hconv, ← hconv]; exact_mod_cast hlo
      have hhiR : (p : ℝ) * (symForms (S.take ℓ.1 (by omega)) (fun i => q' ⟨i.1, lt_trans i.2 ℓ.2⟩) (S ⟨ℓ.1, lt_trans ℓ.2 tFin.2⟩).lhs).evalReal ((b : ℝ) / p)
          < ((q' ℓ + 1 : ℕ) : ℝ) * ((p : ℝ) * (symForms (S.take ℓ.1 (by omega)) (fun i => q' ⟨i.1, lt_trans i.2 ℓ.2⟩) (S ⟨ℓ.1, lt_trans ℓ.2 tFin.2⟩).rhs).evalReal ((b : ℝ) / p)) := by
        rw [← hconv, ← hconv]; exact_mod_cast hhi
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · have ht_ineq := hineqs ⟨t0, ht0_lt⟩
      have hposR : (0 : ℝ) < (p : ℝ) * (symForms (S.take t0 (le_of_lt ht0_k)) q' (S tFin).rhs).evalReal ((b : ℝ) / p) := by
        rw [← Form.evalInt_eq_mul_evalReal _ p b hpR.ne']; exact_mod_cast ht_ineq.1
      nlinarith
    · have ht_ineq := hineqs ⟨t0, ht0_lt⟩
      -- Show X / qProd q' ≤ qs ⟨t0, ht0_lt⟩
      have hqprod_split : qProd (fun i : Fin (t0 + 1) => qs ⟨i.1, lt_of_lt_of_le i.2 ht0_lt⟩)
          = qProd q' * (1 + qs ⟨t0, ht0_lt⟩) := by
        unfold qProd
        rw [Fin.prod_univ_castSucc]
        rfl
      rw [hqprod_split] at ht0_gt
      have hqt_ge : X / qProd q' ≤ qs ⟨t0, ht0_lt⟩ := by
        by_contra hlt
        have hle : qs ⟨t0, ht0_lt⟩ + 1 ≤ X / qProd q' := by omega
        have h1 : qProd q' * (1 + qs ⟨t0, ht0_lt⟩) ≤ qProd q' * (X / qProd q') :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : qProd q' * (X / qProd q') ≤ X := Nat.mul_div_le X (qProd q')
        omega
      have hpos_rhs := ht_ineq.1
      have hlo_t := ht_ineq.2.1
      have hlo_qstar : ((X / qProd q' : ℕ) : ℤ) * (symForms (S.take t0 (le_of_lt ht0_k)) q' (S tFin).rhs).evalInt p b
          ≤ (symForms (S.take t0 (le_of_lt ht0_k)) q' (S tFin).lhs).evalInt p b :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hqt_ge) hpos_rhs.le) hlo_t
      have hloR : ((X / qProd q' : ℕ) : ℝ) * ((p : ℝ) * (symForms (S.take t0 (le_of_lt ht0_k)) q' (S tFin).rhs).evalReal ((b : ℝ) / p))
          ≤ (p : ℝ) * (symForms (S.take t0 (le_of_lt ht0_k)) q' (S tFin).lhs).evalReal ((b : ℝ) / p) := by
        rw [← Form.evalInt_eq_mul_evalReal _ p b hpR.ne', ← Form.evalInt_eq_mul_evalReal _ p b hpR.ne']
        have hcast : ((X / qProd q' : ℕ) : ℝ) = (((X / qProd q' : ℕ) : ℤ) : ℝ) := by norm_cast
        rw [hcast]
        exact_mod_cast hlo_qstar
      nlinarith
  -- Bound EventB.card by summing over crossIdx and u : Fin m
  have hEventB : (EventB.card : ℝ) ≤ (p : ℝ) * (volume (Jstar ∩ realCrossingEvent S X)).toReal
      + (m : ℝ) * (k : ℝ) * ((smallTuples k X).card : ℝ) := by
    have hsub_union : EventB ⊆ crossIdx.biUnion (fun c =>
        Finset.univ.biUnion (fun u : Fin m =>
          (Finset.Ioo 0 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ J u ∩ crossingCell S c.1 c.2 X))) := by
      intro b hb
      obtain ⟨c, hc, hb_Jstar, hb_cell⟩ := hB_cover b hb
      obtain ⟨u, hb_Ju⟩ := Set.mem_iUnion.1 hb_Jstar
      have hb_Ioo : b ∈ Finset.Ioo 0 p := by
        have := Finset.mem_Ioo.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).1
        exact Finset.mem_Ioo.2 ⟨by omega, this.2⟩
      exact Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_biUnion.2 ⟨u, Finset.mem_univ u,
        Finset.mem_filter.2 ⟨hb_Ioo, hb_Ju, hb_cell⟩⟩⟩
    have hcard_bi : (EventB.card : ℝ) ≤ ∑ c ∈ crossIdx, ∑ u : Fin m,
        (((Finset.Ioo 0 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ J u ∩ crossingCell S c.1 c.2 X)).card : ℝ) := by
      have h1 := Finset.card_le_card hsub_union
      have h2 := le_trans h1 Finset.card_biUnion_le
      have h3 : (∑ c ∈ crossIdx, (Finset.univ.biUnion (fun u : Fin m =>
          (Finset.Ioo 0 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ J u ∩ crossingCell S c.1 c.2 X))).card)
          ≤ ∑ c ∈ crossIdx, ∑ u : Fin m,
            ((Finset.Ioo 0 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ J u ∩ crossingCell S c.1 c.2 X)).card :=
        Finset.sum_le_sum fun c _ => Finset.card_biUnion_le
      exact_mod_cast le_trans h2 h3
    -- Apply card_rationals_in_convex_le to each (c, u)
    have hterm : ∀ c ∈ crossIdx, ∀ u : Fin m,
        (((Finset.Ioo 0 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ J u ∩ crossingCell S c.1 c.2 X)).card : ℝ)
        ≤ (p : ℝ) * (volume (J u ∩ crossingCell S c.1 c.2 X)).toReal + 1 := by
      intro c _ u
      convert card_rationals_in_convex_le hp
        ((hJ_conv u).inter (crossingCell_convex S c.1 c.2 X))
        (Set.inter_subset_left.trans (hJ_sub u)) using 2
      congr 1; ext b; simp
    have hsum1 : (EventB.card : ℝ) ≤
        (p : ℝ) * (∑ c ∈ crossIdx, ∑ u : Fin m, (volume (J u ∩ crossingCell S c.1 c.2 X)).toReal)
        + (m : ℝ) * (crossIdx.card : ℝ) := by
      calc (EventB.card : ℝ)
          ≤ ∑ c ∈ crossIdx, ∑ u : Fin m, ((p : ℝ) * (volume (J u ∩ crossingCell S c.1 c.2 X)).toReal + 1) :=
            le_trans hcard_bi (Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun u _ => hterm c hc u)
        _ = (p : ℝ) * (∑ c ∈ crossIdx, ∑ u : Fin m, (volume (J u ∩ crossingCell S c.1 c.2 X)).toReal)
            + (m : ℝ) * (crossIdx.card : ℝ) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
    -- Show ∑ c ∑ u volume(J u ∩ cell c).toReal ≤ volume(Jstar ∩ realCrossingEvent S X).toReal
    have hvol_sum : (∑ c ∈ crossIdx, ∑ u : Fin m, (volume (J u ∩ crossingCell S c.1 c.2 X)).toReal)
        ≤ (volume (Jstar ∩ realCrossingEvent S X)).toReal := by
      have hmeas_cell : ∀ c ∈ crossIdx, ∀ u : Fin m, MeasurableSet (J u ∩ crossingCell S c.1 c.2 X) :=
        fun c _ u => ((hJ_conv u).inter (crossingCell_convex S c.1 c.2 X)).ordConnected.measurableSet
      have hfin_pair : ∀ c ∈ crossIdx, ∀ u : Fin m, volume (J u ∩ crossingCell S c.1 c.2 X) ≠ ⊤ := by
        intro c _ u
        have h1 : volume (J u ∩ crossingCell S c.1 c.2 X) ≤ volume (Set.Ioo (0 : ℝ) 1) :=
          measure_mono (Set.inter_subset_left.trans (hJ_sub u))
        rw [Real.volume_Ioo] at h1
        exact ne_top_of_le_ne_top (by simp) h1
      have hfin_target : volume (Jstar ∩ realCrossingEvent S X) ≠ ⊤ := by
        have h1 : volume (Jstar ∩ realCrossingEvent S X) ≤ volume (Set.Ioo (0 : ℝ) 1) :=
          measure_mono (Set.inter_subset_right.trans fun _ hs => hs.1)
        rw [Real.volume_Ioo] at h1
        exact ne_top_of_le_ne_top (by simp) h1
      -- Combine the double sum into a single sum over crossIdx ×ˢ Finset.univ
      rw [← Finset.sum_product']
      rw [← ENNReal.toReal_sum (fun x hx => hfin_pair x.1 (Finset.mem_product.1 hx).1 x.2)]
      apply ENNReal.toReal_mono hfin_target
      have hdisj : Set.PairwiseDisjoint
          ((crossIdx ×ˢ (Finset.univ : Finset (Fin m)) : Finset _) : Set ((Σ t : Fin k, Fin t.1 → ℕ) × Fin m))
          (fun x => J x.2 ∩ crossingCell S x.1.1 x.1.2 X) := by
        intro x hx y hy hne
        rw [Function.onFun, Set.disjoint_left]
        intro s hsx hsy
        apply hne
        have hu : x.2 = y.2 := by
          by_contra hune
          exact Set.disjoint_left.1 (hJ_disj hune) hsx.1 hsy.1
        have hc : x.1 = y.1 := by
          have hx1 := (Finset.mem_product.1 (Finset.mem_coe.1 hx)).1
          have hy1 := (Finset.mem_product.1 (Finset.mem_coe.1 hy)).1
          have hqx : qProd x.1.2 ≤ X := mem_smallTuples_iff.1 (Finset.mem_sigma.1 hx1).2
          have hqy : qProd y.1.2 ≤ X := mem_smallTuples_iff.1 (Finset.mem_sigma.1 hy1).2
          exact crossingCell_pairwiseDisjoint S X hqx hqy s hsx.2 hsy.2
        exact Prod.ext hc hu
      rw [← measure_biUnion_finset hdisj (fun x hx => hmeas_cell x.1 (Finset.mem_product.1 hx).1 x.2)]
      apply measure_mono
      intro s hs
      simp only [Set.mem_iUnion, exists_prop] at hs
      obtain ⟨⟨c, u⟩, hcu, hsJu, hsCell⟩ := hs
      have hqc : qProd c.2 ≤ X := mem_smallTuples_iff.1 (Finset.mem_sigma.1 (Finset.mem_product.1 hcu).1).2
      exact ⟨Set.mem_iUnion.2 ⟨u, hsJu⟩, (crossingCell_mem_and_first S c.1 c.2 X hqc hsCell).1⟩
    have hcross_card : crossIdx.card ≤ k * (smallTuples k X).card := by
      rw [Finset.card_sigma]
      calc ∑ t : Fin k, (smallTuples t.1 X).card
          ≤ ∑ _t : Fin k, (smallTuples k X).card :=
            Finset.sum_le_sum fun t _ => card_smallTuples_mono (le_of_lt t.2)
        _ = k * (smallTuples k X).card := by simp
    have hcrossR : (crossIdx.card : ℝ) ≤ (k : ℝ) * ((smallTuples k X).card : ℝ) := by
      exact_mod_cast hcross_card
    calc (EventB.card : ℝ)
        ≤ (p : ℝ) * (volume (Jstar ∩ realCrossingEvent S X)).toReal + (m : ℝ) * (crossIdx.card : ℝ) := by
          nlinarith [hsum1, hvol_sum]
      _ ≤ (p : ℝ) * (volume (Jstar ∩ realCrossingEvent S X)).toReal + (m : ℝ) * ((k : ℝ) * ((smallTuples k X).card : ℝ)) := by
          gcongr
      _ = _ := by ring
  -- Combine Event A + Event B
  have hAR : (EventA.card : ℝ) ≤ (T.card : ℝ) * ((k : ℝ) * ((smallTuples k X).card : ℝ)) := by exact_mod_cast hEventA
  have htot : (Hits.card : ℝ) = (EventA.card : ℝ) + (EventB.card : ℝ) := by exact_mod_cast hsplit
  rw [htot]
  push_cast
  linarith

/-- Specialization to a unit target. -/
def producesOne {k : ℕ} (S : Scheme k) (p b : ℕ) : Prop :=
  producesIn {1} S p b

/-- The original prime-grid special case. -/
theorem prime_quotient_transfer {k m : ℕ} (S : Scheme k) {p X : ℕ}
    (hp : Nat.Prime p) (hXpos : 1 ≤ X)
    (J : Fin m → Set ℝ)
    (hJ_conv : ∀ u, Convex ℝ (J u))
    (hJ_sub : ∀ u, J u ⊆ Set.Ioo (0 : ℝ) 1)
    (hJ_disj : Pairwise (fun u v => Disjoint (J u) (J v))) :
    let Jstar := ⋃ u, J u
    (((Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Jstar ∧ producesOne S p b)).card : ℝ)
      ≤ (p : ℝ) * (volume (Jstar ∩ realCrossingEvent S X)).toReal
        + ((m + 1 : ℕ) : ℝ) * (k : ℝ) * ((smallTuples k X).card : ℝ) := by
  simpa [producesOne] using quotient_transfer S hp.pos hXpos
    (T := {1}) (by simp [hp.one_lt]) J hJ_conv hJ_sub hJ_disj

/-! ## Rankin's Bound on `(smallTuples k X).card` -/

/-- Elementary harmonic-zeta upper bound: for `α > 1` and `X ≥ 1`,
`∑_{a = 1}^X a^(-α) ≤ 1 + 1 / (α - 1)`. -/
lemma sum_rpow_neg_le {α : ℝ} (hα : 1 < α) (X : ℕ) :
    ∑ a ∈ Finset.Icc 1 X, (a : ℝ) ^ (-α) ≤ 1 + 1 / (α - 1) := by
  cases X with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
    have : 0 < α - 1 := by linarith
    positivity
  | succ N =>
    -- Split off a = 1; for a ≥ 2, a^(-α) ≤ ∫_{a-1}^a x^(-α) dx = ((a-1)^(1-α) - a^(1-α)) / (α - 1)
    have hstep : ∀ n : ℕ, 1 ≤ n →
        ((n + 1 : ℕ) : ℝ) ^ (-α) ≤ ((n : ℝ) ^ (1 - α) - ((n + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
      intro n hn
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hpos : 0 < α - 1 := by linarith
      -- By MVT on f(x) = x^(1 - α) on [n, n + 1]:
      -- f(n+1) - f(n) = (1 - α) * c^(-α) for some c ∈ (n, n+1), and c^(-α) ≥ (n+1)^(-α)
      have hderiv : ∀ x ∈ Set.Icc (n : ℝ) (n + 1 : ℝ),
          HasDerivAt (fun t : ℝ => t ^ (1 - α)) ((1 - α) * x ^ (-α)) x := by
        intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hnR hx.1
        have h := Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hxpos.ne')
        simpa [sub_sub_cancel_left, neg_sub] using h
      have hlt : (n : ℝ) < (n + 1 : ℝ) := by linarith
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - α))
        (fun t => (1 - α) * t ^ (-α)) hlt
        (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
        (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
      have hsub1 : ((n + 1 : ℝ) - n) = 1 := by ring
      rw [hsub1, div_one] at hc_eq
      have hc_le : ((n + 1 : ℕ) : ℝ) ^ (-α) ≤ c ^ (-α) := by
        have hcpos : 0 < c := lt_trans hnR hc_mem.1
        have hcle : c ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; exact hc_mem.2.le
        exact Real.rpow_le_rpow_of_nonpos hcpos hcle (by linarith)
      have heq_neg : (n : ℝ) ^ (1 - α) - ((n + 1 : ℕ) : ℝ) ^ (1 - α) = (α - 1) * c ^ (-α) := by
        push_cast at hc_eq ⊢; linarith
      rw [heq_neg, mul_div_cancel_left₀ _ hpos.ne']
      exact hc_le
    -- Telescope the sum over n = 1, ..., N
    have htele : ∑ n ∈ Finset.Icc 1 N, ((n + 1 : ℕ) : ℝ) ^ (-α)
        ≤ (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
      calc ∑ n ∈ Finset.Icc 1 N, ((n + 1 : ℕ) : ℝ) ^ (-α)
          ≤ ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ (1 - α) - ((n + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) :=
            Finset.sum_le_sum fun n hn => hstep n (Finset.mem_Icc.1 hn).1
        _ = (∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ (1 - α) - ((n + 1 : ℕ) : ℝ) ^ (1 - α))) / (α - 1) :=
            (Finset.sum_div _ _ _).symm
        _ = (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) := by
            congr 1
            induction N with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
              have hm : ∑ n ∈ Finset.Icc 1 m, ((n : ℝ) ^ (1 - α) - ((n + 1 : ℕ) : ℝ) ^ (1 - α))
                  = 1 - ((m + 1 : ℕ) : ℝ) ^ (1 - α) := ih
              rw [hm]; ring
    have hsplit : ∑ a ∈ Finset.Icc 1 (N + 1), (a : ℝ) ^ (-α)
        = 1 + ∑ n ∈ Finset.Icc 1 N, ((n + 1 : ℕ) : ℝ) ^ (-α) := by
      have h1 : Finset.Icc 1 (N + 1) = insert 1 ((Finset.Icc 1 N).image (· + 1)) := by
        ext a
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro ⟨h1a, haN⟩
          rcases eq_or_lt_of_le h1a with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨a - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨b, ⟨hb1, hbN⟩, rfl⟩) <;> omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => by omega)]
      simp
    rw [hsplit]
    have hnonneg : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (1 - α) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hpos : 0 < α - 1 := by linarith
    have hdiv : (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - α)) / (α - 1) ≤ 1 / (α - 1) :=
      div_le_div_of_nonneg_right (by linarith) hpos.le
    linarith

/-- **Rankin's Trick for `smallTuples k X`:** for `X ≥ 2` and `k ≥ 1`,
`(smallTuples k X).card ≤ X * (exp 1 * (1 + log X / k)) ^ k`. -/
theorem card_smallTuples_rankin {k X : ℕ} (hk : 1 ≤ k) (hX : 2 ≤ X) :
    ((smallTuples k X).card : ℝ) ≤ (X : ℝ) * (Real.exp 1 * (1 + Real.log X / k)) ^ k := by
  have hXR : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hlogX : 0 < Real.log X := Real.log_pos hXR
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set α : ℝ := 1 + (k : ℝ) / Real.log X
  have hα : 1 < α := by dsimp [α]; linarith [div_pos hkR hlogX]
  -- Each q ∈ smallTuples k X has 1 ≤ (X / qProd q)^α = X^α * ∏ (1 + q_i)^(-α)
  have hstep1 : ((smallTuples k X).card : ℝ)
      ≤ (X : ℝ) ^ α * ∑ q ∈ smallTuples k X, ∏ i : Fin k, ((1 + q i : ℕ) : ℝ) ^ (-α) := by
    rw [Finset.mul_sum]
    calc ((smallTuples k X).card : ℝ)
        = ∑ _q ∈ smallTuples k X, (1 : ℝ) := by simp
      _ ≤ ∑ q ∈ smallTuples k X, (X : ℝ) ^ α * ∏ i : Fin k, ((1 + q i : ℕ) : ℝ) ^ (-α) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqle : qProd q ≤ X := mem_smallTuples_iff.1 hq
          have hqpos : (0 : ℝ) < qProd q := by exact_mod_cast qProd_pos q
          have hprod_rpow : ∏ i : Fin k, ((1 + q i : ℕ) : ℝ) ^ (-α) = ((qProd q : ℕ) : ℝ) ^ (-α) := by
            unfold qProd
            rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun i _ => Nat.cast_nonneg _)]
          rw [hprod_rpow, Real.rpow_neg hqpos.le, ← div_eq_mul_inv]
          rw [one_le_div (Real.rpow_pos_of_pos hqpos _)]
          exact Real.rpow_le_rpow hqpos.le (by exact_mod_cast hqle) (by linarith)
  -- Enlarge sum over smallTuples to all a : Fin k → Icc 1 X
  have hstep2 : ∑ q ∈ smallTuples k X, ∏ i : Fin k, ((1 + q i : ℕ) : ℝ) ^ (-α)
      ≤ (∑ a ∈ Finset.Icc 1 X, (a : ℝ) ^ (-α)) ^ k := by
    have hpow : (∑ a ∈ Finset.Icc 1 X, (a : ℝ) ^ (-α)) ^ k
        = ∑ a ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 X), ∏ i : Fin k, (a i : ℝ) ^ (-α) := by
      have hconst : (∑ a ∈ Finset.Icc 1 X, (a : ℝ) ^ (-α)) ^ k
          = ∏ _i : Fin k, ∑ a ∈ Finset.Icc 1 X, (a : ℝ) ^ (-α) := by
        simp [Finset.prod_const]
      rw [hconst]
      exact Finset.prod_univ_sum (fun _ : Fin k => Finset.Icc 1 X) (fun _ a => (a : ℝ) ^ (-α))
    rw [hpow]
    let f : (Fin k → ℕ) → (Fin k → ℕ) := fun q i => 1 + q i
    have hinj : Set.InjOn f (smallTuples k X) := fun q₁ _ q₂ _ h => by
      funext i; have := congrFun h i; dsimp [f] at this; omega
    have hsub : (smallTuples k X).image f ⊆ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 X) := by
      intro a ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hqle : qProd q ≤ X := mem_smallTuples_iff.1 hq
      have hi_le : 1 + q i ≤ qProd q := by
        unfold qProd
        have h1 := Finset.prod_le_prod_of_subset_of_one_le (f := fun j : Fin k => 1 + q j)
          (Finset.subset_univ ({i} : Finset (Fin k))) (fun j _ _ => by omega)
        rw [Finset.prod_singleton] at h1
        exact h1
      dsimp only [f]
      exact ⟨Nat.le_add_right 1 (q i), le_trans hi_le hqle⟩
    have himg : ∑ a ∈ (smallTuples k X).image f, ∏ i : Fin k, (a i : ℝ) ^ (-α)
        = ∑ q ∈ smallTuples k X, ∏ i : Fin k, ((1 + q i : ℕ) : ℝ) ^ (-α) :=
      Finset.sum_image (f := fun a : Fin k → ℕ => ∏ i : Fin k, (a i : ℝ) ^ (-α))
        (fun x hx y hy h => hinj hx hy h)
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hstep3 : (∑ a ∈ Finset.Icc 1 X, (a : ℝ) ^ (-α)) ^ k ≤ (1 + Real.log X / k) ^ k := by
    have hsum := sum_rpow_neg_le hα X
    have hα_sub : 1 / (α - 1) = Real.log X / k := by
      dsimp [α]; field_simp [hkR.ne', hlogX.ne']; ring
    rw [hα_sub] at hsum
    exact pow_le_pow_left₀
      (Finset.sum_nonneg fun a _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hsum k
  have hXα : (X : ℝ) ^ α = (X : ℝ) * (Real.exp 1) ^ k := by
    have hXpos : (0 : ℝ) < X := by linarith
    dsimp [α]
    rw [Real.rpow_add hXpos, Real.rpow_one, Real.rpow_def_of_pos hXpos, ← Real.exp_nat_mul]
    congr 1
    field_simp [hlogX.ne']
  calc ((smallTuples k X).card : ℝ)
      ≤ (X : ℝ) ^ α * (∑ a ∈ Finset.Icc 1 X, (a : ℝ) ^ (-α)) ^ k :=
        le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ ≤ (X : ℝ) ^ α * (1 + Real.log X / k) ^ k :=
        mul_le_mul_of_nonneg_left hstep3 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (X : ℝ) * (Real.exp 1 * (1 + Real.log X / k)) ^ k := by
        rw [hXα, mul_pow, mul_assoc]

end ShortGCD.Modulus.Transfer
