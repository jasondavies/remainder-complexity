module

public import ShortGCD.Modulus.Transfer
public import ShortGCD.Modulus.Capacity

@[expose] public section

/-! # The six-move language on arbitrary integer grids

The compiler expands a word into ordinary remainder calls. Producing a
member of the target set at any defined call is enough for a hit, including an
intermediate call inside the expansion of a move. The lower bound holds for the union
over all words in the budget, with arbitrary input-dependent choices.
-/

open MeasureTheory Set Finset Filter
open scoped Classical ENNReal
open ShortGCD.Modulus.Transfer
open ShortGCD.Modulus.Capacity

namespace ShortGCD.Modulus.Grid

/-! ## Canonical Compilation of Six-Move Words into Straight-Line `Scheme`s -/

/-- Cast a `Scheme n` along a length equality `h : n = m`. -/
def schemeCast {n m : ℕ} (h : n = m) (S : Scheme n) : Scheme m := by
  subst h; exact S

lemma producesIn_cast (T : Finset ℕ) {n m : ℕ} (h : n = m) (S : Scheme n) (p b : ℕ) :
    producesIn T (schemeCast h S) p b ↔ producesIn T S p b := by
  subst h; rfl

lemma realCrossingEvent_cast {n m : ℕ} (h : n = m) (S : Scheme n) (X : ℕ) :
    realCrossingEvent (schemeCast h S) X = realCrossingEvent S X := by
  subst h; rfl

/-- Append a single remainder instruction at the end of a `Scheme n`. -/
def snocScheme {n : ℕ} (S : Scheme n) (ins : Instr n) : Scheme (n + 1) :=
  Fin.lastCases ins (fun i => S i)

lemma snocScheme_take {n : ℕ} (S : Scheme n) (ins : Instr n) :
    (snocScheme S ins).take n (Nat.le_succ n) = S := by
  funext i
  exact Fin.lastCases_castSucc (motive := fun j : Fin (n + 1) => Instr j.1) i

lemma snocScheme_last {n : ℕ} (S : Scheme n) (ins : Instr n) :
    snocScheme S ins ⟨n, Nat.lt_succ_self n⟩ = ins :=
  Fin.lastCases_last (motive := fun j : Fin (n + 1) => Instr j.1)

/-- One-step real execution equation for `snocScheme`. -/
lemma execReal_snocScheme {n : ℕ} (S : Scheme n) (ins : Instr n) (s : ℝ) :
    execReal (snocScheme S ins) s =
      match execReal S s with
      | none => none
      | some (regs, qs) =>
        let x := regs ins.lhs
        let y := regs ins.rhs
        if y ≤ 0 then none
        else some (Fin.snoc regs (realRem x y), Fin.snoc qs (Nat.floor (x / y))) := by
  conv_lhs => unfold execReal
  rw [snocScheme_take, snocScheme_last]
  cases execReal S s with
  | none => rfl
  | some p =>
    rcases p with ⟨regs, qs⟩
    dsimp only
    split_ifs <;> rfl

/-- Inversion lemma for `execReal (snocScheme S ins) s = some (regs, qs)`. -/
lemma execReal_snoc_inv {n : ℕ} (S : Scheme n) (ins : Instr n) {s : ℝ}
    {regs : Fin (n + 3) → ℝ} {qs : Fin (n + 1) → ℕ}
    (hex : execReal (snocScheme S ins) s = some (regs, qs)) :
    ∃ regs0 qs0, execReal S s = some (regs0, qs0) ∧
      0 < regs0 ins.rhs ∧
      regs = Fin.snoc regs0 (realRem (regs0 ins.lhs) (regs0 ins.rhs)) ∧
      qs = Fin.snoc qs0 (Nat.floor (regs0 ins.lhs / regs0 ins.rhs)) := by
  rw [execReal_snocScheme] at hex
  cases h0 : execReal S s with
  | none => rw [h0] at hex; simp at hex
  | some p0 =>
    rcases p0 with ⟨regs0, qs0⟩
    rw [h0] at hex; dsimp only at hex
    split_ifs at hex with hy
    simp only [Option.some.injEq, Prod.mk.injEq] at hex
    exact ⟨regs0, qs0, rfl, lt_of_not_ge hy, hex.1.symm, hex.2.symm⟩

/-- Register invariants of ANY `Scheme n` executed on `s ∈ (0, 1)`:
`regs 0 = 1`, `regs 1 = s`, and every register lies in `[0, 1]`. -/
lemma execReal_invariants : ∀ {n : ℕ} (S : Scheme n) {s : ℝ}, s ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ {regs : Fin (n + 2) → ℝ} {qs : Fin n → ℕ},
    execReal S s = some (regs, qs) →
    regs 0 = 1 ∧ regs 1 = s ∧ ∀ r : Fin (n + 2), 0 ≤ regs r ∧ regs r ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro S s hs regs qs hex
    simp only [execReal, Option.some.injEq, Prod.mk.injEq] at hex
    rcases hex with ⟨rfl, _⟩
    refine ⟨by simp, by simp, fun r => ?_⟩
    fin_cases r
    · simp
    · simp; exact ⟨hs.1.le, hs.2.le⟩
  | succ m ih =>
    intro S s hs regs qs hex
    unfold execReal at hex
    cases hprev : execReal (S.take m (Nat.le_succ m)) s with
    | none => rw [hprev] at hex; simp at hex
    | some p =>
      rcases p with ⟨regs0, qs0⟩
      rw [hprev] at hex
      dsimp only at hex
      split_ifs at hex with hy
      simp only [Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, _⟩
      have ⟨h0, h1, hbd⟩ := ih (S.take m (Nat.le_succ m)) hs hprev
      have hypos : 0 < regs0 (S ⟨m, Nat.lt_succ_self m⟩).rhs := lt_of_not_ge hy
      have hxnn : 0 ≤ regs0 (S ⟨m, Nat.lt_succ_self m⟩).lhs := (hbd _).1
      have hyle : regs0 (S ⟨m, Nat.lt_succ_self m⟩).rhs ≤ 1 := (hbd _).2
      have hrem_bd := realRem_bounds hxnn hypos
      refine ⟨?_, ?_, fun r => ?_⟩
      · have h0eq : (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc := rfl
        rw [h0eq, Fin.snoc_castSucc]; exact h0
      · have h1eq : (1 : Fin (m + 3)) = (1 : Fin (m + 2)).castSucc := by
          ext; simp
        rw [h1eq, Fin.snoc_castSucc]; exact h1
      · refine Fin.lastCases ?_ (fun i => ?_) r
        · rw [Fin.snoc_last]
          change 0 ≤ realRem _ _ ∧ realRem _ _ ≤ 1
          exact ⟨hrem_bd.1, le_trans hrem_bd.2.le hyle⟩
        · rw [Fin.snoc_castSucc]; exact hbd i

/-- Prefix consistency of `execReal`. -/
lemma execReal_take : ∀ {n : ℕ} (S : Scheme n) {s : ℝ} {m : ℕ} (hm : m ≤ n)
    {regs : Fin (n + 2) → ℝ} {qs : Fin n → ℕ},
    execReal S s = some (regs, qs) →
    execReal (S.take m hm) s =
      some (fun r => regs ⟨r.1, by omega⟩, fun i => qs ⟨i.1, by omega⟩) := by
  intro n
  induction n with
  | zero =>
    intro S s m hm regs qs hex
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [execReal, Option.some.injEq, Prod.mk.injEq] at hex ⊢
    rcases hex with ⟨rfl, rfl⟩
    exact ⟨funext fun r => by fin_cases r <;> rfl, funext fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro S s m hm regs qs hex
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have htake : S.take (k + 1) le_rfl = S := by funext i; rfl
      rw [htake, hex]
    · have hmk : m ≤ k := Nat.le_of_lt_succ hlt
      unfold execReal at hex
      cases hprev : execReal (S.take k (Nat.le_succ k)) s with
      | none => rw [hprev] at hex; simp at hex
      | some p =>
        rcases p with ⟨regs0, qs0⟩
        rw [hprev] at hex
        dsimp only at hex
        split_ifs at hex with hy
        simp only [Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, rfl⟩
        have hsub := ih (S.take k (Nat.le_succ k)) hmk hprev
        have htake_eq : (S.take k (Nat.le_succ k)).take m hmk = S.take m hm := rfl
        rw [htake_eq] at hsub
        rw [hsub]
        congr 1
        refine Prod.ext ?_ ?_
        · funext r
          dsimp only
          have hr : r.1 < k + 2 := by omega
          have heq : (⟨r.1, by omega⟩ : Fin (k + 3)) = (⟨r.1, hr⟩ : Fin (k + 2)).castSucc := rfl
          rw [heq, Fin.snoc_castSucc]
        · funext i
          dsimp only
          have hi : i.1 < k := by omega
          have heq : (⟨i.1, by omega⟩ : Fin (k + 1)) = (⟨i.1, hi⟩ : Fin k).castSucc := rfl
          rw [heq, Fin.snoc_castSucc]

/-- Append one six-move letter `m` (`A, B, C, D, E, F`) to a straight-line scheme `S : Scheme n`,
assuming `Fin.last (n + 1)` holds the current modulus `h`. -/
def appendMove {n : ℕ} (S : Scheme n) : (m : Move) → Scheme (n + m.cost)
  | .A => snocScheme S ⟨0, Fin.last (n + 1)⟩
  | .B => snocScheme S ⟨1, Fin.last (n + 1)⟩
  | .C =>
      let S1 := snocScheme S ⟨0, Fin.last (n + 1)⟩
      snocScheme S1 ⟨(Fin.last (n + 1)).castSucc, Fin.last (n + 2)⟩
  | .D =>
      let S1 := snocScheme S ⟨1, Fin.last (n + 1)⟩
      snocScheme S1 ⟨(Fin.last (n + 1)).castSucc, Fin.last (n + 2)⟩
  | .E =>
      let S1 := snocScheme S ⟨0, Fin.last (n + 1)⟩
      let S2 := snocScheme S1 ⟨1, (Fin.last (n + 1)).castSucc⟩
      snocScheme S2 ⟨Fin.last (n + 3), (Fin.last (n + 2)).castSucc⟩
  | .F =>
      let S1 := snocScheme S ⟨1, Fin.last (n + 1)⟩
      let S2 := snocScheme S1 ⟨0, (Fin.last (n + 1)).castSucc⟩
      snocScheme S2 ⟨Fin.last (n + 3), (Fin.last (n + 2)).castSucc⟩

/-- Primitive cost of a reversed word (right-associative addition so `n + m.cost` is definitional). -/
def revWordCost : Word → ℕ
  | [] => 0
  | m :: ms => revWordCost ms + m.cost

lemma revWordCost_reverse (w : Word) : revWordCost w.reverse = wordCost w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u m ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only [revWordCost, ih, wordCost_append, wordCost, Nat.add_zero]

/-- Compile a reversed word `rw` into a `Scheme (revWordCost rw)` without casts. -/
def schemeOfRev : (rw : Word) → Scheme (revWordCost rw)
  | [] => fun i => Fin.elim0 i
  | m :: ms => appendMove (schemeOfRev ms) m

/-- Canonical compilation of a six-move word `w` into a `Scheme (wordCost w)`. -/
def schemeOfWord (w : Word) : Scheme (wordCost w) :=
  schemeCast (revWordCost_reverse w) (schemeOfRev w.reverse)

/-! ## Divisor Words and Exact Correspondence Between `execReal` and `evalWord` -/

/-- List of all six-move words whose values appear as divisors during the execution of `rw.reverse`. -/
def divisorWordsRev : Word → List Word
  | [] => []
  | .A :: ms => divisorWordsRev ms ++ [ms.reverse]
  | .B :: ms => divisorWordsRev ms ++ [ms.reverse]
  | .C :: ms => divisorWordsRev ms ++ [ms.reverse, ms.reverse ++ [.A]]
  | .D :: ms => divisorWordsRev ms ++ [ms.reverse, ms.reverse ++ [.B]]
  | .E :: ms => divisorWordsRev ms ++ [ms.reverse, ms.reverse ++ [.A]]
  | .F :: ms => divisorWordsRev ms ++ [ms.reverse, ms.reverse ++ [.B]]

def divisorWords (w : Word) : List Word := divisorWordsRev w.reverse

lemma divisorWords_nil : divisorWords [] = [] := rfl

lemma divisorWords_append_singleton (v : Word) (m : Move) :
    divisorWords (v ++ [m]) =
      match m with
      | .A => divisorWords v ++ [v]
      | .B => divisorWords v ++ [v]
      | .C => divisorWords v ++ [v, v ++ [.A]]
      | .D => divisorWords v ++ [v, v ++ [.B]]
      | .E => divisorWords v ++ [v, v ++ [.A]]
      | .F => divisorWords v ++ [v, v ++ [.B]] := by
  unfold divisorWords
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  cases m <;> simp [divisorWordsRev]

lemma evalWordFrom_append_singleton {s : ℝ} (hs : 0 ≤ s) (w : Word) (m : Move) (h : ℝ) :
    evalWordFrom (w ++ [m]) s h = (evalWordFrom w s h).bind (evalMove m s) := by
  induction w generalizing h with
  | nil =>
    simp only [List.nil_append, evalWordFrom]
    split_ifs with hh
    · simp only [Option.bind_none]
      cases m <;> simp [evalMove, hh]
    · simp only [Option.bind_some]
      cases hm : evalMove m s h with
      | none => rfl
      | some h1 =>
        have ⟨hpos, _⟩ := evalMove_pos_and_lt hs hm
        simp [not_le.2 hpos]
  | cons m0 ms ih =>
    simp only [List.cons_append, evalWordFrom]
    cases evalMove m0 s h with
    | none => rfl
    | some h1 => exact ih h1

lemma evalWord_append_singleton {s : ℝ} (hs : 0 ≤ s) (w : Word) (m : Move) :
    evalWord (w ++ [m]) s = (evalWord w s).bind (evalMove m s) :=
  evalWordFrom_append_singleton hs w m s

/-- Helper: if `evalWord w s = some h` and `s ∈ (0, 1)`, then `0 < h < 1`. -/
lemma evalWord_pos_and_lt_one {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (w : Word) {h : ℝ}
    (hev : evalWord w s = some h) : 0 < h ∧ h < 1 := by
  induction w using List.reverseRecOn generalizing h with
  | nil =>
    unfold evalWord evalWordFrom at hev
    simp only [not_le.2 hs.1, ↓reduceIte, Option.some.injEq] at hev
    subst hev; exact hs
  | append_singleton u m ih =>
    rw [evalWord_append_singleton hs.1.le] at hev
    cases hu : evalWord u s with
    | none => rw [hu] at hev; simp at hev
    | some h0 =>
      rw [hu] at hev
      have ⟨_, h0_lt1⟩ := ih hu
      have ⟨hpos, hlt⟩ := evalMove_pos_and_lt hs.1.le hev
      exact ⟨hpos, lt_trans hlt h0_lt1⟩

/-- Helper: taking a `k`-prefix of `snocScheme S ins` for `k ≤ n` equals `S.take k _`. -/
lemma snocScheme_take_le {n k : ℕ} (S : Scheme n) (ins : Instr n) (hk : k ≤ n) :
    (snocScheme S ins).take k (le_trans hk (Nat.le_succ n)) = S.take k hk := by
  funext i
  exact Fin.lastCases_castSucc (motive := fun j : Fin (n + 1) => Instr j.1) ⟨i.1, lt_of_lt_of_le i.2 hk⟩

/-- Helper: `S.take m hm` at `m = n` is definitionally `S`. -/
lemma scheme_take_self {n : ℕ} (S : Scheme n) : S.take n le_rfl = S := by
  funext i; rfl

/-- Helper: extracting the last quotient at `t.1 = m` from `execReal (S.take (t.1 + 1) ht) s`. -/
lemma execReal_take_eq_of_eq {n m : ℕ} {S : Scheme n} {t : Fin n} (hteq : t.1 = m) {s : ℝ}
    {regs : Fin (t.1 + 3) → ℝ} {qs : Fin (t.1 + 1) → ℕ}
    (hex : execReal (S.take (t.1 + 1) t.2) s = some (regs, qs)) :
    ∃ regs' qs', execReal (S.take (m + 1) (by omega)) s = some (regs', qs') ∧
      qs' (Fin.last m) = qs (Fin.last t.1) := by
  subst hteq
  exact ⟨regs, qs, hex, rfl⟩

/-- **Exact Execution Correspondence (Inductive Core):**
For any reversed word `rw` and `s ∈ (0, 1)`:
1. If `execReal (schemeOfRev rw) s = some (regs, qs)` and `regs (Fin.last _) > 0`, then
   `evalWord rw.reverse s = some (regs (Fin.last _))`.
2. For EVERY prefix step `t < revWordCost rw` such that `execReal ((schemeOfRev rw).take (t.1 + 1) t.2) s = some (regs, qs)`,
   there exists `u ∈ divisorWordsRev rw` with `evalWord u s = some y`, `0 < y < 1`, and `1 + qs (Fin.last t.1) < 2 / y`. -/
theorem execReal_schemeOfRev_correspondence (rw : Word) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ regs qs, execReal (schemeOfRev rw) s = some (regs, qs) →
      0 < regs (Fin.last (revWordCost rw + 1)) →
      evalWord rw.reverse s = some (regs (Fin.last (revWordCost rw + 1))))
    ∧
    (∀ (t : Fin (revWordCost rw)) regs qs,
      execReal ((schemeOfRev rw).take (t.1 + 1) t.2) s = some (regs, qs) →
      ∃ u ∈ divisorWordsRev rw, ∃ y : ℝ,
        evalWord u s = some y ∧ 0 < y ∧ y < 1 ∧ ((1 + qs (Fin.last t.1) : ℕ) : ℝ) < 2 / y) := by
  induction rw with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro regs qs hex _
      simp only [schemeOfRev, revWordCost, execReal, Option.some.injEq] at hex
      rcases hex with ⟨rfl, _⟩
      simp [revWordCost, evalWord, evalWordFrom, not_le.2 hs.1]
    · intro t; exact Fin.elim0 t
  | cons m ms ih =>
    rcases ih with ⟨ih_val, ih_step⟩
    set n := revWordCost ms
    set S := schemeOfRev ms
    have hprev_y : ∀ regs0 qs0, execReal S s = some (regs0, qs0) →
        0 < regs0 (Fin.last (n + 1)) →
        evalWord ms.reverse s = some (regs0 (Fin.last (n + 1))) ∧ regs0 (Fin.last (n + 1)) < 1 := by
      intro regs0 qs0 hex hy
      have hev := ih_val regs0 qs0 hex hy
      exact ⟨hev, (evalWord_pos_and_lt_one hs ms.reverse hev).2⟩
    have hquot_lt : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 < y → y < 1 →
        ((1 + Nat.floor (x / y) : ℕ) : ℝ) < 2 / y := by
      intro x y hx0 hx1 hy0 hy1
      have hfl : (Nat.floor (x / y) : ℝ) ≤ x / y := Nat.floor_le (div_nonneg hx0 hy0.le)
      have hxy : x / y ≤ 1 / y := div_le_div_of_nonneg_right hx1 hy0.le
      have h1y : 1 < 1 / y := (one_lt_div hy0).2 hy1
      push_cast
      have h2y : 1 / y + 1 / y = 2 / y := by ring
      linarith
    have htake_lt : ∀ (t : Fin (n + m.cost)) (ht : t.1 < n),
        (appendMove S m).take (t.1 + 1) t.2 = S.take (t.1 + 1) ht := by
      intro t ht
      have hle : t.1 + 1 ≤ n := ht
      cases m with
      | A => exact snocScheme_take_le S _ hle
      | B => exact snocScheme_take_le S _ hle
      | C =>
        change (snocScheme (snocScheme S _) _).take (t.1 + 1) (by dsimp [Move.cost] at t; omega) = _
        rw [snocScheme_take_le _ _ (by omega), snocScheme_take_le _ _ hle]
      | D =>
        change (snocScheme (snocScheme S _) _).take (t.1 + 1) (by dsimp [Move.cost] at t; omega) = _
        rw [snocScheme_take_le _ _ (by omega), snocScheme_take_le _ _ hle]
      | E =>
        change (snocScheme (snocScheme (snocScheme S _) _) _).take (t.1 + 1) (by dsimp [Move.cost] at t; omega) = _
        rw [snocScheme_take_le _ _ (by omega), snocScheme_take_le _ _ (by omega), snocScheme_take_le _ _ hle]
      | F =>
        change (snocScheme (snocScheme (snocScheme S _) _) _).take (t.1 + 1) (by dsimp [Move.cost] at t; omega) = _
        rw [snocScheme_take_le _ _ (by omega), snocScheme_take_le _ _ (by omega), snocScheme_take_le _ _ hle]
    cases m with
    | A =>
      dsimp only [revWordCost, Move.cost, schemeOfRev, appendMove]
      refine ⟨?_, ?_⟩
      · intro regs qs hex hlast_pos
        obtain ⟨regs0, qs0, h0, hypos, rfl, rfl⟩ := execReal_snoc_inv S ⟨0, Fin.last (n + 1)⟩ hex
        have ⟨hr0, _, _⟩ := execReal_invariants S hs h0
        have ⟨hev0, _⟩ := hprev_y regs0 qs0 h0 hypos
        rw [Fin.snoc_last, hr0] at hlast_pos ⊢
        rw [List.reverse_cons, evalWord_append_singleton hs.1.le, hev0]
        simp [evalMove, not_le.2 hypos, not_le.2 hlast_pos]
      · intro t regs qs hex
        by_cases htn : t.1 < n
        · have hex0 : execReal (S.take (t.1 + 1) htn) s = some (regs, qs) := by
            rw [← htake_lt t htn]; exact hex
          obtain ⟨u, hu, y, hev, hy0, hy1, hq⟩ := ih_step ⟨t.1, htn⟩ regs qs hex0
          exact ⟨u, by simp [divisorWordsRev, hu], y, hev, hy0, hy1, hq⟩
        · have hteq : t.1 = n := by have := t.2; omega
          obtain ⟨regs', qs', hex', hq_eq⟩ := execReal_take_eq_of_eq hteq hex
          rw [scheme_take_self] at hex'
          obtain ⟨regs0, qs0, h0, hypos, _, rfl⟩ := execReal_snoc_inv S ⟨0, Fin.last (n + 1)⟩ hex'
          have ⟨hr0, _, _⟩ := execReal_invariants S hs h0
          have ⟨hev0, hy1⟩ := hprev_y regs0 qs0 h0 hypos
          rw [Fin.snoc_last, hr0] at hq_eq
          refine ⟨ms.reverse, by simp [divisorWordsRev], regs0 (Fin.last (n + 1)), hev0, hypos, hy1, ?_⟩
          rw [← hq_eq]; exact hquot_lt (by norm_num) le_rfl hypos hy1
    | B =>
      dsimp only [revWordCost, Move.cost, schemeOfRev, appendMove]
      refine ⟨?_, ?_⟩
      · intro regs qs hex hlast_pos
        obtain ⟨regs0, qs0, h0, hypos, rfl, rfl⟩ := execReal_snoc_inv S ⟨1, Fin.last (n + 1)⟩ hex
        have ⟨_, hr1, _⟩ := execReal_invariants S hs h0
        have ⟨hev0, _⟩ := hprev_y regs0 qs0 h0 hypos
        rw [Fin.snoc_last, hr1] at hlast_pos ⊢
        rw [List.reverse_cons, evalWord_append_singleton hs.1.le, hev0]
        simp [evalMove, not_le.2 hypos, not_le.2 hlast_pos]
      · intro t regs qs hex
        by_cases htn : t.1 < n
        · have hex0 : execReal (S.take (t.1 + 1) htn) s = some (regs, qs) := by
            rw [← htake_lt t htn]; exact hex
          obtain ⟨u, hu, y, hev, hy0, hy1, hq⟩ := ih_step ⟨t.1, htn⟩ regs qs hex0
          exact ⟨u, by simp [divisorWordsRev, hu], y, hev, hy0, hy1, hq⟩
        · have hteq : t.1 = n := by have := t.2; omega
          obtain ⟨regs', qs', hex', hq_eq⟩ := execReal_take_eq_of_eq hteq hex
          rw [scheme_take_self] at hex'
          obtain ⟨regs0, qs0, h0, hypos, _, rfl⟩ := execReal_snoc_inv S ⟨1, Fin.last (n + 1)⟩ hex'
          have ⟨_, hr1, _⟩ := execReal_invariants S hs h0
          have ⟨hev0, hy1⟩ := hprev_y regs0 qs0 h0 hypos
          rw [Fin.snoc_last, hr1] at hq_eq
          refine ⟨ms.reverse, by simp [divisorWordsRev], regs0 (Fin.last (n + 1)), hev0, hypos, hy1, ?_⟩
          rw [← hq_eq]; exact hquot_lt hs.1.le hs.2.le hypos hy1
    | C =>
      dsimp only [revWordCost, Move.cost, schemeOfRev, appendMove]
      set S1 := snocScheme S ⟨0, Fin.last (n + 1)⟩
      set S2 := snocScheme S1 ⟨(Fin.last (n + 1)).castSucc, Fin.last (n + 2)⟩
      refine ⟨?_, ?_⟩
      · intro regs qs hex hlast_pos
        obtain ⟨regs1, qs1, h1, hupos, rfl, rfl⟩ := execReal_snoc_inv S1 _ hex
        obtain ⟨regs0, qs0, h0, hypos, rfl, rfl⟩ := execReal_snoc_inv S _ h1
        have ⟨hr0, _, _⟩ := execReal_invariants S hs h0
        have ⟨hev0, _⟩ := hprev_y regs0 qs0 h0 hypos
        simp only [n, Fin.snoc_last, Fin.snoc_castSucc, hr0] at hupos hlast_pos hev0 hypos ⊢
        rw [List.reverse_cons, evalWord_append_singleton hs.1.le, hev0]
        simp [evalMove, not_le.2 hypos, not_le.2 hupos, not_le.2 hlast_pos]
      · intro t regs qs hex
        by_cases htn : t.1 < n
        · have hex0 : execReal (S.take (t.1 + 1) htn) s = some (regs, qs) := by
            rw [← htake_lt t htn]; exact hex
          obtain ⟨u, hu, y, hev, hy0, hy1, hq⟩ := ih_step ⟨t.1, htn⟩ regs qs hex0
          exact ⟨u, by simp [divisorWordsRev, hu], y, hev, hy0, hy1, hq⟩
        · by_cases htn0 : t.1 = n
          · obtain ⟨regs', qs', hex', hq_eq⟩ := execReal_take_eq_of_eq htn0 hex
            have htake1 : S2.take (n + 1) (by omega) = S1 := snocScheme_take S1 _
            rw [htake1] at hex'
            obtain ⟨regs0, qs0, h0, hypos, _, rfl⟩ := execReal_snoc_inv S _ hex'
            have ⟨hr0, _, _⟩ := execReal_invariants S hs h0
            have ⟨hev0, hy1⟩ := hprev_y regs0 qs0 h0 hypos
            rw [Fin.snoc_last, hr0] at hq_eq
            refine ⟨ms.reverse, by simp [divisorWordsRev], regs0 (Fin.last (n + 1)), hev0, hypos, hy1, ?_⟩
            rw [← hq_eq]; exact hquot_lt (by norm_num) le_rfl hypos hy1
          · have hteq : t.1 = n + 1 := by have := t.2; omega
            obtain ⟨regs', qs', hex', hq_eq⟩ := execReal_take_eq_of_eq hteq hex
            rw [scheme_take_self] at hex'
            obtain ⟨regs1, qs1, h1, hupos, _, rfl⟩ := execReal_snoc_inv S1 _ hex'
            obtain ⟨regs0, qs0, h0, hypos, rfl, rfl⟩ := execReal_snoc_inv S _ h1
            have ⟨hr0, _, _⟩ := execReal_invariants S hs h0
            have ⟨hev0, hy1⟩ := hprev_y regs0 qs0 h0 hypos
            simp only [n, Fin.snoc_last, Fin.snoc_castSucc, hr0] at hupos hq_eq hev0 hypos
            have hu1 : realRem 1 (regs0 (Fin.last (n + 1))) < 1 :=
              lt_trans (realRem_bounds (x := 1) (by norm_num) hypos).2 hy1
            have hevA : evalWord (ms.reverse ++ [.A]) s = some (realRem 1 (regs0 (Fin.last (n + 1)))) := by
              rw [evalWord_append_singleton hs.1.le, hev0]
              dsimp only [n]
              simp [evalMove, not_le.2 hypos, not_le.2 hupos]
            refine ⟨ms.reverse ++ [.A], by simp [divisorWordsRev],
              realRem 1 (regs0 (Fin.last (n + 1))), hevA, hupos, hu1, ?_⟩
            rw [← hq_eq]; exact hquot_lt hypos.le hy1.le hupos hu1
    | D =>
      dsimp only [revWordCost, Move.cost, schemeOfRev, appendMove]
      set S1 := snocScheme S ⟨1, Fin.last (n + 1)⟩
      set S2 := snocScheme S1 ⟨(Fin.last (n + 1)).castSucc, Fin.last (n + 2)⟩
      refine ⟨?_, ?_⟩
      · intro regs qs hex hlast_pos
        obtain ⟨regs1, qs1, h1, hvpos, rfl, rfl⟩ := execReal_snoc_inv S1 _ hex
        obtain ⟨regs0, qs0, h0, hypos, rfl, rfl⟩ := execReal_snoc_inv S _ h1
        have ⟨_, hr1, _⟩ := execReal_invariants S hs h0
        have ⟨hev0, _⟩ := hprev_y regs0 qs0 h0 hypos
        simp only [n, Fin.snoc_last, Fin.snoc_castSucc, hr1] at hvpos hlast_pos hev0 hypos ⊢
        rw [List.reverse_cons, evalWord_append_singleton hs.1.le, hev0]
        simp [evalMove, not_le.2 hypos, not_le.2 hvpos, not_le.2 hlast_pos]
      · intro t regs qs hex
        by_cases htn : t.1 < n
        · have hex0 : execReal (S.take (t.1 + 1) htn) s = some (regs, qs) := by
            rw [← htake_lt t htn]; exact hex
          obtain ⟨u, hu, y, hev, hy0, hy1, hq⟩ := ih_step ⟨t.1, htn⟩ regs qs hex0
          exact ⟨u, by simp [divisorWordsRev, hu], y, hev, hy0, hy1, hq⟩
        · by_cases htn0 : t.1 = n
          · obtain ⟨regs', qs', hex', hq_eq⟩ := execReal_take_eq_of_eq htn0 hex
            have htake1 : S2.take (n + 1) (by omega) = S1 := snocScheme_take S1 _
            rw [htake1] at hex'
            obtain ⟨regs0, qs0, h0, hypos, _, rfl⟩ := execReal_snoc_inv S _ hex'
            have ⟨_, hr1, _⟩ := execReal_invariants S hs h0
            have ⟨hev0, hy1⟩ := hprev_y regs0 qs0 h0 hypos
            rw [Fin.snoc_last, hr1] at hq_eq
            refine ⟨ms.reverse, by simp [divisorWordsRev], regs0 (Fin.last (n + 1)), hev0, hypos, hy1, ?_⟩
            rw [← hq_eq]; exact hquot_lt hs.1.le hs.2.le hypos hy1
          · have hteq : t.1 = n + 1 := by have := t.2; omega
            obtain ⟨regs', qs', hex', hq_eq⟩ := execReal_take_eq_of_eq hteq hex
            rw [scheme_take_self] at hex'
            obtain ⟨regs1, qs1, h1, hvpos, _, rfl⟩ := execReal_snoc_inv S1 _ hex'
            obtain ⟨regs0, qs0, h0, hypos, rfl, rfl⟩ := execReal_snoc_inv S _ h1
            have ⟨_, hr1, _⟩ := execReal_invariants S hs h0
            have ⟨hev0, hy1⟩ := hprev_y regs0 qs0 h0 hypos
            simp only [n, Fin.snoc_last, Fin.snoc_castSucc, hr1] at hvpos hq_eq hev0 hypos
            have hv1 : realRem s (regs0 (Fin.last (n + 1))) < 1 :=
              lt_trans (realRem_bounds hs.1.le hypos).2 hy1
            have hevB : evalWord (ms.reverse ++ [.B]) s = some (realRem s (regs0 (Fin.last (n + 1)))) := by
              rw [evalWord_append_singleton hs.1.le, hev0]
              dsimp only [n]
              simp [evalMove, not_le.2 hypos, not_le.2 hvpos]
            refine ⟨ms.reverse ++ [.B], by simp [divisorWordsRev],
              realRem s (regs0 (Fin.last (n + 1))), hevB, hvpos, hv1, ?_⟩
            rw [← hq_eq]; exact hquot_lt hypos.le hy1.le hvpos hv1
    | E =>
      dsimp only [revWordCost, Move.cost, schemeOfRev, appendMove]
      set S1 := snocScheme S ⟨0, Fin.last (n + 1)⟩
      set S2 := snocScheme S1 ⟨1, (Fin.last (n + 1)).castSucc⟩
      set S3 := snocScheme S2 ⟨Fin.last (n + 3), (Fin.last (n + 2)).castSucc⟩
      have h1eq : (1 : Fin (n + 3)) = (1 : Fin (n + 2)).castSucc := by ext; simp
      refine ⟨?_, ?_⟩
      · intro regs qs hex hlast_pos
        obtain ⟨regs2, qs2, h2, hupos, rfl, rfl⟩ := execReal_snoc_inv S2 _ hex
        obtain ⟨regs1, qs1, h1, _, rfl, rfl⟩ := execReal_snoc_inv S1 _ h2
        obtain ⟨regs0, qs0, h0, hypos, rfl, rfl⟩ := execReal_snoc_inv S _ h1
        have ⟨hr0, hr1, _⟩ := execReal_invariants S hs h0
        have ⟨hev0, _⟩ := hprev_y regs0 qs0 h0 hypos
        simp only [h1eq, n, Fin.snoc_last, Fin.snoc_castSucc, hr0, hr1] at hupos hlast_pos hev0 hypos ⊢
        rw [List.reverse_cons, evalWord_append_singleton hs.1.le, hev0]
        simp [evalMove, not_le.2 hypos, not_le.2 hupos, not_le.2 hlast_pos]
      · intro t regs qs hex
        by_cases htn : t.1 < n
        · have hex0 : execReal (S.take (t.1 + 1) htn) s = some (regs, qs) := by
            rw [← htake_lt t htn]; exact hex
          obtain ⟨u, hu, y, hev, hy0, hy1, hq⟩ := ih_step ⟨t.1, htn⟩ regs qs hex0
          exact ⟨u, by simp [divisorWordsRev, hu], y, hev, hy0, hy1, hq⟩
        · by_cases htn0 : t.1 = n
          · obtain ⟨regs', qs', hex', hq_eq⟩ := execReal_take_eq_of_eq htn0 hex
            have htake1 : S3.take (n + 1) (by omega) = S1 := by
              rw [snocScheme_take_le S2 _ (Nat.le_succ _), snocScheme_take S1 _]
            rw [htake1] at hex'
            obtain ⟨regs0, qs0, h0, hypos, _, rfl⟩ := execReal_snoc_inv S _ hex'
            have ⟨hr0, _, _⟩ := execReal_invariants S hs h0
            have ⟨hev0, hy1⟩ := hprev_y regs0 qs0 h0 hypos
            rw [Fin.snoc_last, hr0] at hq_eq
            refine ⟨ms.reverse, by simp [divisorWordsRev], regs0 (Fin.last (n + 1)), hev0, hypos, hy1, ?_⟩
            rw [← hq_eq]; exact hquot_lt (by norm_num) le_rfl hypos hy1
          · by_cases htn1 : t.1 = n + 1
            · obtain ⟨regs', qs', hex', hq_eq⟩ := execReal_take_eq_of_eq htn1 hex
              have htake2 : S3.take (n + 2) (by omega) = S2 := snocScheme_take S2 _
              rw [htake2] at hex'
              obtain ⟨regs1, qs1, h1, _, _, rfl⟩ := execReal_snoc_inv S1 _ hex'
              obtain ⟨regs0, qs0, h0, hypos, rfl, rfl⟩ := execReal_snoc_inv S _ h1
              have ⟨_, hr1, _⟩ := execReal_invariants S hs h0
              have ⟨hev0, hy1⟩ := hprev_y regs0 qs0 h0 hypos
              simp only [h1eq, n, Fin.snoc_last, Fin.snoc_castSucc, hr1] at hq_eq
              refine ⟨ms.reverse, by simp [divisorWordsRev], regs0 (Fin.last (n + 1)), hev0, hypos, hy1, ?_⟩
              rw [← hq_eq]; exact hquot_lt hs.1.le hs.2.le hypos hy1
            · have hteq : t.1 = n + 2 := by have := t.2; omega
              obtain ⟨regs', qs', hex', hq_eq⟩ := execReal_take_eq_of_eq hteq hex
              rw [scheme_take_self] at hex'
              obtain ⟨regs2, qs2, h2, hupos, _, rfl⟩ := execReal_snoc_inv S2 _ hex'
              obtain ⟨regs1, qs1, h1, _, rfl, rfl⟩ := execReal_snoc_inv S1 _ h2
              obtain ⟨regs0, qs0, h0, hypos, rfl, rfl⟩ := execReal_snoc_inv S _ h1
              have ⟨hr0, hr1, _⟩ := execReal_invariants S hs h0
              have ⟨hev0, hy1⟩ := hprev_y regs0 qs0 h0 hypos
              simp only [h1eq, n, Fin.snoc_last, Fin.snoc_castSucc, hr0, hr1] at hupos hq_eq hev0 hypos
              have hu1 : realRem 1 (regs0 (Fin.last (n + 1))) < 1 :=
                lt_trans (realRem_bounds (x := 1) (by norm_num) hypos).2 hy1
              have hv_bd := realRem_bounds hs.1.le hypos
              have hevA : evalWord (ms.reverse ++ [.A]) s = some (realRem 1 (regs0 (Fin.last (n + 1)))) := by
                rw [evalWord_append_singleton hs.1.le, hev0]
                dsimp only [n]
                simp [evalMove, not_le.2 hypos, not_le.2 hupos]
              refine ⟨ms.reverse ++ [.A], by simp [divisorWordsRev],
                realRem 1 (regs0 (Fin.last (n + 1))), hevA, hupos, hu1, ?_⟩
              rw [← hq_eq]; exact hquot_lt hv_bd.1 (le_trans hv_bd.2.le hy1.le) hupos hu1
    | F =>
      dsimp only [revWordCost, Move.cost, schemeOfRev, appendMove]
      set S1 := snocScheme S ⟨1, Fin.last (n + 1)⟩
      set S2 := snocScheme S1 ⟨0, (Fin.last (n + 1)).castSucc⟩
      set S3 := snocScheme S2 ⟨Fin.last (n + 3), (Fin.last (n + 2)).castSucc⟩
      have h0eq : (0 : Fin (n + 3)) = (0 : Fin (n + 2)).castSucc := rfl
      refine ⟨?_, ?_⟩
      · intro regs qs hex hlast_pos
        obtain ⟨regs2, qs2, h2, hvpos, rfl, rfl⟩ := execReal_snoc_inv S2 _ hex
        obtain ⟨regs1, qs1, h1, _, rfl, rfl⟩ := execReal_snoc_inv S1 _ h2
        obtain ⟨regs0, qs0, h0, hypos, rfl, rfl⟩ := execReal_snoc_inv S _ h1
        have ⟨hr0, hr1, _⟩ := execReal_invariants S hs h0
        have ⟨hev0, _⟩ := hprev_y regs0 qs0 h0 hypos
        simp only [h0eq, n, Fin.snoc_last, Fin.snoc_castSucc, hr0, hr1] at hvpos hlast_pos hev0 hypos ⊢
        rw [List.reverse_cons, evalWord_append_singleton hs.1.le, hev0]
        simp [evalMove, not_le.2 hypos, not_le.2 hvpos, not_le.2 hlast_pos]
      · intro t regs qs hex
        by_cases htn : t.1 < n
        · have hex0 : execReal (S.take (t.1 + 1) htn) s = some (regs, qs) := by
            rw [← htake_lt t htn]; exact hex
          obtain ⟨u, hu, y, hev, hy0, hy1, hq⟩ := ih_step ⟨t.1, htn⟩ regs qs hex0
          exact ⟨u, by simp [divisorWordsRev, hu], y, hev, hy0, hy1, hq⟩
        · by_cases htn0 : t.1 = n
          · obtain ⟨regs', qs', hex', hq_eq⟩ := execReal_take_eq_of_eq htn0 hex
            have htake1 : S3.take (n + 1) (by omega) = S1 := by
              rw [snocScheme_take_le S2 _ (Nat.le_succ _), snocScheme_take S1 _]
            rw [htake1] at hex'
            obtain ⟨regs0, qs0, h0, hypos, _, rfl⟩ := execReal_snoc_inv S _ hex'
            have ⟨_, hr1, _⟩ := execReal_invariants S hs h0
            have ⟨hev0, hy1⟩ := hprev_y regs0 qs0 h0 hypos
            rw [Fin.snoc_last, hr1] at hq_eq
            refine ⟨ms.reverse, by simp [divisorWordsRev], regs0 (Fin.last (n + 1)), hev0, hypos, hy1, ?_⟩
            rw [← hq_eq]; exact hquot_lt hs.1.le hs.2.le hypos hy1
          · by_cases htn1 : t.1 = n + 1
            · obtain ⟨regs', qs', hex', hq_eq⟩ := execReal_take_eq_of_eq htn1 hex
              have htake2 : S3.take (n + 2) (by omega) = S2 := snocScheme_take S2 _
              rw [htake2] at hex'
              obtain ⟨regs1, qs1, h1, _, _, rfl⟩ := execReal_snoc_inv S1 _ hex'
              obtain ⟨regs0, qs0, h0, hypos, rfl, rfl⟩ := execReal_snoc_inv S _ h1
              have ⟨hr0, _, _⟩ := execReal_invariants S hs h0
              have ⟨hev0, hy1⟩ := hprev_y regs0 qs0 h0 hypos
              simp only [h0eq, n, Fin.snoc_last, Fin.snoc_castSucc, hr0] at hq_eq
              refine ⟨ms.reverse, by simp [divisorWordsRev], regs0 (Fin.last (n + 1)), hev0, hypos, hy1, ?_⟩
              rw [← hq_eq]; exact hquot_lt (by norm_num) le_rfl hypos hy1
            · have hteq : t.1 = n + 2 := by have := t.2; omega
              obtain ⟨regs', qs', hex', hq_eq⟩ := execReal_take_eq_of_eq hteq hex
              rw [scheme_take_self] at hex'
              obtain ⟨regs2, qs2, h2, hvpos, _, rfl⟩ := execReal_snoc_inv S2 _ hex'
              obtain ⟨regs1, qs1, h1, _, rfl, rfl⟩ := execReal_snoc_inv S1 _ h2
              obtain ⟨regs0, qs0, h0, hypos, rfl, rfl⟩ := execReal_snoc_inv S _ h1
              have ⟨hr0, hr1, _⟩ := execReal_invariants S hs h0
              have ⟨hev0, hy1⟩ := hprev_y regs0 qs0 h0 hypos
              simp only [h0eq, n, Fin.snoc_last, Fin.snoc_castSucc, hr0, hr1] at hvpos hq_eq hev0 hypos
              have hv1 : realRem s (regs0 (Fin.last (n + 1))) < 1 :=
                lt_trans (realRem_bounds hs.1.le hypos).2 hy1
              have hu_bd := realRem_bounds (x := 1) (by norm_num) hypos
              have hevB : evalWord (ms.reverse ++ [.B]) s = some (realRem s (regs0 (Fin.last (n + 1)))) := by
                rw [evalWord_append_singleton hs.1.le, hev0]
                dsimp only [n]
                simp [evalMove, not_le.2 hypos, not_le.2 hvpos]
              refine ⟨ms.reverse ++ [.B], by simp [divisorWordsRev],
                realRem s (regs0 (Fin.last (n + 1))), hevB, hvpos, hv1, ?_⟩
              rw [← hq_eq]; exact hquot_lt hu_bd.1 (le_trans hu_bd.2.le hy1.le) hvpos hv1

/-- **Crossing-Event Containment:** For any six-move word `w` with `k = wordCost w ≥ 1` and any
cutoff `X ≥ 1`, every `s ∈ J* ∩ realCrossingEvent (schemeOfWord w) X` satisfies `0 < h_u(s) < 2 X^(-1/k)`
for some `u ∈ divisorWords w`. -/
theorem realCrossingEvent_schemeOfWord_subset (w : Word) {X : ℕ} (hX : 1 ≤ X)
    (hk : 1 ≤ wordCost w) :
    let δ : ℝ := 2 * (X : ℝ) ^ (-(1 : ℝ) / (wordCost w : ℝ))
    Jstar ∩ realCrossingEvent (schemeOfWord w) X ⊆
      ⋃ u ∈ divisorWords w, {s : ℝ | s ∈ Jstar ∧ ∃ h, evalWord u s = some h ∧ 0 < h ∧ h < δ} := by
  intro δ s ⟨hsJ, hsCross⟩
  have hcast_eq : revWordCost w.reverse = wordCost w := revWordCost_reverse w
  have hsCrossRev : s ∈ realCrossingEvent (schemeOfRev w.reverse) X := by
    rw [← realCrossingEvent_cast hcast_eq]; exact hsCross
  rcases hsCrossRev with ⟨hsIoo, t', regs', qs', hex', hqgt'⟩
  -- Pigeonhole on `qProd qs' = ∏ i : Fin (t'.1 + 1), (1 + qs' i) > X`
  have hex_i : ∃ i : Fin (t'.1 + 1), (X : ℝ) < ((1 + qs' i : ℕ) : ℝ) ^ (wordCost w) := by
    by_contra hall
    push Not at hall
    have hprod_le : ((qProd qs' : ℕ) : ℝ) ^ (wordCost w) ≤ (X : ℝ) ^ (t'.1 + 1) := by
      unfold qProd
      rw [Nat.cast_prod, ← Finset.prod_pow]
      calc ∏ i : Fin (t'.1 + 1), ((1 + qs' i : ℕ) : ℝ) ^ (wordCost w)
          ≤ ∏ _i : Fin (t'.1 + 1), (X : ℝ) := by
            gcongr with i _
            exact hall i
        _ = (X : ℝ) ^ (t'.1 + 1) := by simp
    have ht_le : t'.1 + 1 ≤ wordCost w := by omega
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hXpow : (X : ℝ) ^ (t'.1 + 1) ≤ (X : ℝ) ^ (wordCost w) :=
      pow_le_pow_right₀ hX1 ht_le
    have hlt_pow : (X : ℝ) ^ (wordCost w) < ((qProd qs' : ℕ) : ℝ) ^ (wordCost w) := by
      have hgtR : (X : ℝ) < ((qProd qs' : ℕ) : ℝ) := by exact_mod_cast hqgt'
      exact pow_lt_pow_left₀ hgtR (by positivity) (by omega)
    linarith
  obtain ⟨i, hi_gt⟩ := hex_i
  have hi_le : i.1 + 1 ≤ t'.1 + 1 := i.2
  have hi_lt : i.1 < revWordCost w.reverse := lt_of_lt_of_le i.2 t'.2
  have hex_i' := execReal_take ((schemeOfRev w.reverse).take (t'.1 + 1) t'.2) hi_le hex'
  have htake_eq : ((schemeOfRev w.reverse).take (t'.1 + 1) t'.2).take (i.1 + 1) hi_le =
      (schemeOfRev w.reverse).take (i.1 + 1) hi_lt := rfl
  rw [htake_eq] at hex_i'
  obtain ⟨u, hu, y, hev, hy0, hy1, hq_bound⟩ :=
    (execReal_schemeOfRev_correspondence w.reverse hsIoo).2 ⟨i.1, hi_lt⟩ _ _ hex_i'
  have hq_same : qs' ⟨(Fin.last i.1).1, by omega⟩ = qs' i := by congr 1
  rw [hq_same] at hq_bound
  have hy_lt_δ : y < δ := by
    have hkR : (0 : ℝ) < (wordCost w : ℝ) := by exact_mod_cast (by omega : 0 < wordCost w)
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hq_pos : (0 : ℝ) < ((1 + qs' i : ℕ) : ℝ) := by positivity
    have hX_rpow : (X : ℝ) ^ ((1 : ℝ) / (wordCost w : ℝ)) < ((1 + qs' i : ℕ) : ℝ) := by
      have h1 : (X : ℝ) ^ ((1 : ℝ) / (wordCost w : ℝ)) <
          (((1 + qs' i : ℕ) : ℝ) ^ (wordCost w)) ^ ((1 : ℝ) / (wordCost w : ℝ)) :=
        Real.rpow_lt_rpow hXpos.le hi_gt (by positivity)
      have h2 : (((1 + qs' i : ℕ) : ℝ) ^ (wordCost w)) ^ ((1 : ℝ) / (wordCost w : ℝ)) =
          ((1 + qs' i : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, mul_one_div_cancel hkR.ne', Real.rpow_one]
      linarith
    have h2y : (X : ℝ) ^ ((1 : ℝ) / (wordCost w : ℝ)) < 2 / y := lt_trans hX_rpow hq_bound
    have hmul : y * (X : ℝ) ^ ((1 : ℝ) / (wordCost w : ℝ)) < 2 := by
      have := (lt_div_iff₀ hy0).1 h2y; linarith
    dsimp [δ]
    rw [neg_div, Real.rpow_neg hXpos.le]
    have hpos_rpow : 0 < (X : ℝ) ^ ((1 : ℝ) / (wordCost w : ℝ)) := Real.rpow_pos_of_pos hXpos _
    rw [show 2 * ((X : ℝ) ^ ((1 : ℝ) / (wordCost w : ℝ)))⁻¹ =
        2 / (X : ℝ) ^ ((1 : ℝ) / (wordCost w : ℝ)) by ring]
    exact (lt_div_iff₀ hpos_rpow).2 hmul
  exact Set.mem_biUnion hu ⟨hsJ, y, hev, hy0, hy_lt_δ⟩

/-! ## Sum of crossing measures over words of cost `k` -/

def smallSet (u : Word) (δ : ℝ) : Set ℝ :=
  {s : ℝ | s ∈ Jstar ∧ ∃ h, evalWord u s = some h ∧ 0 < h ∧ h < δ}

noncomputable def divVol (w : Word) (δ : ℝ) : ℝ≥0∞ :=
  ((divisorWords w).map (fun u => volume (smallSet u δ))).sum

noncomputable def sumDivVol (ws : List Word) (δ : ℝ) : ℝ≥0∞ :=
  (ws.map (fun w => divVol w δ)).sum

noncomputable def sumSmallVol (ws : List Word) (δ : ℝ) : ℝ≥0∞ :=
  (ws.map (fun w => volume (smallSet w δ))).sum

lemma sumDivVol_append (ws₁ ws₂ : List Word) (δ : ℝ) :
    sumDivVol (ws₁ ++ ws₂) δ = sumDivVol ws₁ δ + sumDivVol ws₂ δ := by
  simp [sumDivVol]

lemma sumSmallVol_append (ws₁ ws₂ : List Word) (δ : ℝ) :
    sumSmallVol (ws₁ ++ ws₂) δ = sumSmallVol ws₁ δ + sumSmallVol ws₂ δ := by
  simp [sumSmallVol]

lemma sumSmallVol_map_A_le (k : ℕ) (δ : ℝ) :
    sumSmallVol ((wordsOfCost k).map (· ++ [.A])) δ ≤ sumSmallVol (wordsOfCost (k + 1)) δ := by
  cases k with
  | zero =>
    simp [wordsOfCost, sumSmallVol]
  | succ k' =>
    cases k' with
    | zero =>
      simp only [wordsOfCost, sumSmallVol_append]
      exact le_trans le_add_self le_self_add
    | succ k'' =>
      simp only [wordsOfCost, sumSmallVol_append]
      exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))

lemma sumSmallVol_map_B_le (k : ℕ) (δ : ℝ) :
    sumSmallVol ((wordsOfCost k).map (· ++ [.B])) δ ≤ sumSmallVol (wordsOfCost (k + 1)) δ := by
  cases k with
  | zero =>
    simp [wordsOfCost, sumSmallVol]
  | succ k' =>
    cases k' with
    | zero =>
      simp only [wordsOfCost, sumSmallVol_append]
      exact le_add_self
    | succ k'' =>
      simp only [wordsOfCost, sumSmallVol_append]
      exact le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))

lemma sumDivVol_map_A (ws : List Word) (δ : ℝ) :
    sumDivVol (ws.map (· ++ [.A])) δ = sumDivVol ws δ + sumSmallVol ws δ := by
  induction ws with
  | nil => simp [sumDivVol, sumSmallVol]
  | cons w ws ih =>
    simp only [List.map_cons, sumDivVol, sumSmallVol, List.sum_cons,
      divVol, divisorWords_append_singleton, List.map_append, List.sum_append,
      List.map_nil, List.sum_nil, add_zero] at ih ⊢
    rw [ih]; ring

lemma sumDivVol_map_B (ws : List Word) (δ : ℝ) :
    sumDivVol (ws.map (· ++ [.B])) δ = sumDivVol ws δ + sumSmallVol ws δ := by
  induction ws with
  | nil => simp [sumDivVol, sumSmallVol]
  | cons w ws ih =>
    simp only [List.map_cons, sumDivVol, sumSmallVol, List.sum_cons,
      divVol, divisorWords_append_singleton, List.map_append, List.sum_append,
      List.map_nil, List.sum_nil, add_zero] at ih ⊢
    rw [ih]; ring

lemma sumDivVol_map_C (ws : List Word) (δ : ℝ) :
    sumDivVol (ws.map (· ++ [.C])) δ =
      sumDivVol ws δ + sumSmallVol ws δ + sumSmallVol (ws.map (· ++ [.A])) δ := by
  induction ws with
  | nil => simp [sumDivVol, sumSmallVol]
  | cons w ws ih =>
    simp only [List.map_cons, sumDivVol, sumSmallVol, List.sum_cons,
      divVol, divisorWords_append_singleton, List.map_append, List.sum_append,
      List.map_nil, List.sum_nil, add_zero] at ih ⊢
    rw [ih]; ring

lemma sumDivVol_map_D (ws : List Word) (δ : ℝ) :
    sumDivVol (ws.map (· ++ [.D])) δ =
      sumDivVol ws δ + sumSmallVol ws δ + sumSmallVol (ws.map (· ++ [.B])) δ := by
  induction ws with
  | nil => simp [sumDivVol, sumSmallVol]
  | cons w ws ih =>
    simp only [List.map_cons, sumDivVol, sumSmallVol, List.sum_cons,
      divVol, divisorWords_append_singleton, List.map_append, List.sum_append,
      List.map_nil, List.sum_nil, add_zero] at ih ⊢
    rw [ih]; ring

lemma sumDivVol_map_E (ws : List Word) (δ : ℝ) :
    sumDivVol (ws.map (· ++ [.E])) δ =
      sumDivVol ws δ + sumSmallVol ws δ + sumSmallVol (ws.map (· ++ [.A])) δ := by
  induction ws with
  | nil => simp [sumDivVol, sumSmallVol]
  | cons w ws ih =>
    simp only [List.map_cons, sumDivVol, sumSmallVol, List.sum_cons,
      divVol, divisorWords_append_singleton, List.map_append, List.sum_append,
      List.map_nil, List.sum_nil, add_zero] at ih ⊢
    rw [ih]; ring

lemma sumDivVol_map_F (ws : List Word) (δ : ℝ) :
    sumDivVol (ws.map (· ++ [.F])) δ =
      sumDivVol ws δ + sumSmallVol ws δ + sumSmallVol (ws.map (· ++ [.B])) δ := by
  induction ws with
  | nil => simp [sumDivVol, sumSmallVol]
  | cons w ws ih =>
    simp only [List.map_cons, sumDivVol, sumSmallVol, List.sum_cons,
      divVol, divisorWords_append_singleton, List.map_append, List.sum_append,
      List.map_nil, List.sum_nil, add_zero] at ih ⊢
    rw [ih]; ring

/-- **Master Divisor-Volume Recurrence:**
`sumDivVol (wordsOfCost k) δ ≤ 35^k * √δ` for EVERY `k : ℕ` and `δ > 0`. -/
theorem sumDivVol_wordsOfCost_le : ∀ k : ℕ, ∀ {δ : ℝ}, 0 < δ →
    sumDivVol (wordsOfCost k) δ ≤ (35 : ℝ≥0∞) ^ k * ENNReal.ofReal (Real.sqrt δ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro δ hδ
    have hF : ∀ r, sumSmallVol (wordsOfCost r) δ ≤ (35 : ℝ≥0∞) ^ r * ENNReal.ofReal (Real.sqrt δ) :=
      fun r => sixMove_measure_bound r hδ
    match k with
    | 0 =>
      simp [wordsOfCost, sumDivVol, divVol, divisorWords, divisorWordsRev]
    | 1 =>
      have h0 := hF 0
      simp only [wordsOfCost, sumDivVol, divVol, divisorWords, divisorWordsRev,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, pow_one]
      simp only [wordsOfCost, sumSmallVol, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, pow_zero, one_mul] at h0
      calc volume (smallSet [] δ) + volume (smallSet [] δ)
          ≤ ENNReal.ofReal (Real.sqrt δ) + ENNReal.ofReal (Real.sqrt δ) := by gcongr
        _ = 2 * ENNReal.ofReal (Real.sqrt δ) := by ring
        _ ≤ 35 * ENNReal.ofReal (Real.sqrt δ) := by gcongr; norm_num
    | 2 =>
      have hS1 := ih 1 (by omega) hδ
      have hF0 := hF 0
      have hF1 := hF 1
      have hCD : sumDivVol [[.C], [.D]] δ ≤ 2 * sumSmallVol (wordsOfCost 0) δ + sumSmallVol (wordsOfCost 1) δ := by
        simp only [sumDivVol, divVol, divisorWords, divisorWordsRev, wordsOfCost, sumSmallVol,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
        ring_nf; exact le_rfl
      simp only [wordsOfCost, sumDivVol_append, sumDivVol_map_A, sumDivVol_map_B]
      calc sumDivVol [[.C], [.D]] δ + (sumDivVol (wordsOfCost 1) δ + sumSmallVol (wordsOfCost 1) δ) +
            (sumDivVol (wordsOfCost 1) δ + sumSmallVol (wordsOfCost 1) δ)
          ≤ (2 * sumSmallVol (wordsOfCost 0) δ + sumSmallVol (wordsOfCost 1) δ) +
              (sumDivVol (wordsOfCost 1) δ + sumSmallVol (wordsOfCost 1) δ) +
              (sumDivVol (wordsOfCost 1) δ + sumSmallVol (wordsOfCost 1) δ) := by gcongr
        _ = 2 * sumSmallVol (wordsOfCost 0) δ + 3 * sumSmallVol (wordsOfCost 1) δ + 2 * sumDivVol (wordsOfCost 1) δ := by
            ring
        _ ≤ 2 * ((35 : ℝ≥0∞) ^ 0 * ENNReal.ofReal (Real.sqrt δ)) +
              3 * ((35 : ℝ≥0∞) ^ 1 * ENNReal.ofReal (Real.sqrt δ)) +
              2 * ((35 : ℝ≥0∞) ^ 1 * ENNReal.ofReal (Real.sqrt δ)) := by gcongr
        _ = (2 + 3 * 35 + 2 * 35) * ENNReal.ofReal (Real.sqrt δ) := by ring
        _ ≤ (35 : ℝ≥0∞) ^ 2 * ENNReal.ofReal (Real.sqrt δ) := by gcongr; norm_num
    | k + 3 =>
      have hS2 := ih (k + 2) (by omega) hδ
      have hS1 := ih (k + 1) (by omega) hδ
      have hS0 := ih k (by omega) hδ
      have hF2 := hF (k + 2)
      have hF1 := hF (k + 1)
      have hF0 := hF k
      have hmA1 := sumSmallVol_map_A_le (k + 1) δ
      have hmB1 := sumSmallVol_map_B_le (k + 1) δ
      have hmA0 := sumSmallVol_map_A_le k δ
      have hmB0 := sumSmallVol_map_B_le k δ
      simp only [wordsOfCost, sumDivVol_append, sumDivVol_map_A, sumDivVol_map_B,
        sumDivVol_map_C, sumDivVol_map_D, sumDivVol_map_E, sumDivVol_map_F]
      calc (sumDivVol (wordsOfCost (k + 2)) δ + sumSmallVol (wordsOfCost (k + 2)) δ) +
            (sumDivVol (wordsOfCost (k + 2)) δ + sumSmallVol (wordsOfCost (k + 2)) δ) +
            (sumDivVol (wordsOfCost (k + 1)) δ + sumSmallVol (wordsOfCost (k + 1)) δ +
              sumSmallVol ((wordsOfCost (k + 1)).map (· ++ [.A])) δ) +
            (sumDivVol (wordsOfCost (k + 1)) δ + sumSmallVol (wordsOfCost (k + 1)) δ +
              sumSmallVol ((wordsOfCost (k + 1)).map (· ++ [.B])) δ) +
            (sumDivVol (wordsOfCost k) δ + sumSmallVol (wordsOfCost k) δ +
              sumSmallVol ((wordsOfCost k).map (· ++ [.A])) δ) +
            (sumDivVol (wordsOfCost k) δ + sumSmallVol (wordsOfCost k) δ +
              sumSmallVol ((wordsOfCost k).map (· ++ [.B])) δ)
          ≤ (sumDivVol (wordsOfCost (k + 2)) δ + sumSmallVol (wordsOfCost (k + 2)) δ) +
            (sumDivVol (wordsOfCost (k + 2)) δ + sumSmallVol (wordsOfCost (k + 2)) δ) +
            (sumDivVol (wordsOfCost (k + 1)) δ + sumSmallVol (wordsOfCost (k + 1)) δ +
              sumSmallVol (wordsOfCost (k + 2)) δ) +
            (sumDivVol (wordsOfCost (k + 1)) δ + sumSmallVol (wordsOfCost (k + 1)) δ +
              sumSmallVol (wordsOfCost (k + 2)) δ) +
            (sumDivVol (wordsOfCost k) δ + sumSmallVol (wordsOfCost k) δ +
              sumSmallVol (wordsOfCost (k + 1)) δ) +
            (sumDivVol (wordsOfCost k) δ + sumSmallVol (wordsOfCost k) δ +
              sumSmallVol (wordsOfCost (k + 1)) δ) := by gcongr
        _ = 2 * sumDivVol (wordsOfCost (k + 2)) δ + 2 * sumDivVol (wordsOfCost (k + 1)) δ +
            2 * sumDivVol (wordsOfCost k) δ + 4 * sumSmallVol (wordsOfCost (k + 2)) δ +
            4 * sumSmallVol (wordsOfCost (k + 1)) δ + 2 * sumSmallVol (wordsOfCost k) δ := by ring
        _ ≤ 2 * ((35 : ℝ≥0∞) ^ (k + 2) * ENNReal.ofReal (Real.sqrt δ)) +
            2 * ((35 : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (Real.sqrt δ)) +
            2 * ((35 : ℝ≥0∞) ^ k * ENNReal.ofReal (Real.sqrt δ)) +
            4 * ((35 : ℝ≥0∞) ^ (k + 2) * ENNReal.ofReal (Real.sqrt δ)) +
            4 * ((35 : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (Real.sqrt δ)) +
            2 * ((35 : ℝ≥0∞) ^ k * ENNReal.ofReal (Real.sqrt δ)) := by gcongr
        _ = ((6 * 35 ^ 2 + 6 * 35 + 4 : ℝ≥0∞)) * ((35 : ℝ≥0∞) ^ k * ENNReal.ofReal (Real.sqrt δ)) := by ring
        _ ≤ (35 ^ 3 : ℝ≥0∞) * ((35 : ℝ≥0∞) ^ k * ENNReal.ofReal (Real.sqrt δ)) := by gcongr; norm_num
        _ = (35 : ℝ≥0∞) ^ (k + 3) * ENNReal.ofReal (Real.sqrt δ) := by ring

/-- Crossing volume bound for a single word `w` (`wordCost w ≥ 1`). -/
lemma volume_crossing_le_divVol (w : Word) {X : ℕ} (hX : 1 ≤ X) (hk : 1 ≤ wordCost w) :
    volume (Jstar ∩ realCrossingEvent (schemeOfWord w) X) ≤
      divVol w (2 * (X : ℝ) ^ (-(1 : ℝ) / (wordCost w : ℝ))) := by
  refine le_trans (measure_mono (realCrossingEvent_schemeOfWord_subset w hX hk)) ?_
  unfold divVol
  set δ := 2 * (X : ℝ) ^ (-(1 : ℝ) / (wordCost w : ℝ))
  have hlist : ∀ (us : List Word),
      volume (⋃ u ∈ us, smallSet u δ) ≤ (us.map (fun u => volume (smallSet u δ))).sum := by
    intro us
    induction us with
    | nil => simp
    | cons u us ih =>
      have hset : (⋃ x ∈ (u :: us), smallSet x δ) = smallSet u δ ∪ ⋃ x ∈ us, smallSet x δ := by
        ext t; simp
      rw [hset]
      simp only [List.map_cons, List.sum_cons]
      exact le_trans (measure_union_le _ _) (add_le_add_right ih _)
  exact hlist (divisorWords w)

/-! ## Integer grids and finite sets of targets -/

def JstarPair : Fin 2 → Set ℝ
  | ⟨0, _⟩ => Set.Icc (4 / 11 : ℝ) (3 / 7)
  | ⟨1, _⟩ => Set.Icc (4 / 7 : ℝ) (3 / 4)

lemma iUnion_JstarPair : (⋃ u : Fin 2, JstarPair u) = Jstar := by
  ext t
  simp only [Set.mem_iUnion, Jstar]
  constructor
  · rintro ⟨u, hu⟩
    fin_cases u
    · exact Or.inl hu
    · exact Or.inr hu
  · rintro (h | h)
    · exact ⟨⟨0, by omega⟩, h⟩
    · exact ⟨⟨1, by omega⟩, h⟩

lemma JstarPair_convex : ∀ u : Fin 2, Convex ℝ (JstarPair u) := by
  intro u; fin_cases u <;> exact convex_Icc _ _

lemma JstarPair_sub : ∀ u : Fin 2, JstarPair u ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro u; fin_cases u <;> intro t ⟨h1, h2⟩ <;> constructor <;> linarith

lemma JstarPair_disj : Pairwise (fun u v : Fin 2 => Disjoint (JstarPair u) (JstarPair v)) := by
  intro u v huv
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · rw [Set.disjoint_left]; intro t ⟨_, h2⟩ ⟨h3, _⟩; linarith
  · rw [Set.disjoint_left]; intro t ⟨h1, _⟩ ⟨_, h4⟩; linarith
  · exact absurd rfl huv

lemma ENNReal.list_sum_ne_top {α : Type*} (L : List α) (f : α → ℝ≥0∞) (hfin : ∀ x ∈ L, f x ≠ ⊤) :
    (L.map f).sum ≠ ⊤ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ENNReal.add_ne_top.2 ⟨hfin a (by simp), ih (fun x hx => hfin x (by simp [hx]))⟩

/-- Helper: `toReal` commutes with finite `List.sum` when every element is `< ⊤`. -/
lemma ENNReal.toReal_list_sum {α : Type*} (L : List α) (f : α → ℝ≥0∞) (hfin : ∀ x ∈ L, f x ≠ ⊤) :
    (L.map (fun x => (f x).toReal)).sum = ((L.map f).sum).toReal := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : f a ≠ ⊤ := hfin a (by simp)
    have hL : ∀ x ∈ L, f x ≠ ⊤ := fun x hx => hfin x (by simp [hx])
    have hL_sum : (L.map f).sum ≠ ⊤ := ENNReal.list_sum_ne_top L f hL
    simp only [List.map_cons, List.sum_cons]
    rw [ENNReal.toReal_add ha hL_sum, ih hL]

/-- Fixed-cost `j ≥ 1` finite-`p` bound over all six-move words of primitive cost `j`. -/
theorem sixMove_fixed_cost_bound {p j X : ℕ} (hp : 0 < p)
    {T : Finset ℕ} (hT : ∀ t ∈ T, 0 < t ∧ t < p) (hj : 1 ≤ j) (hX : 1 ≤ X) :
    (((Finset.Ioo 1 p).filter (fun (b : ℕ) =>
        ((b : ℝ) / p) ∈ Jstar ∧ ∃ w ∈ wordsOfCost j, producesIn T (schemeOfWord w) p b)).card : ℝ)
      ≤ (p : ℝ) * ((35 : ℝ) ^ j * Real.sqrt (2 * (X : ℝ) ^ (-(1 : ℝ) / (j : ℝ))))
        + (2 + T.card : ℝ) * (j : ℝ) * (3 : ℝ) ^ j * ((smallTuples j X).card : ℝ) := by
  set δ : ℝ := 2 * (X : ℝ) ^ (-(1 : ℝ) / (j : ℝ))
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  let ws : List Word := wordsOfCost j
  have hcard_list :
      (((Finset.Ioo 1 p).filter (fun (b : ℕ) =>
          ((b : ℝ) / p) ∈ Jstar ∧ ∃ w ∈ ws, producesIn T (schemeOfWord w) p b)).card : ℝ) ≤
      (ws.map (fun w =>
        (((Finset.Ioo 1 p).filter (fun (b : ℕ) =>
          ((b : ℝ) / p) ∈ Jstar ∧ producesIn T (schemeOfWord w) p b)).card : ℝ))).sum := by
    have hgen : ∀ (L : List Word),
        (((Finset.Ioo 1 p).filter (fun (b : ℕ) =>
          ((b : ℝ) / p) ∈ Jstar ∧ ∃ w ∈ L, producesIn T (schemeOfWord w) p b)).card : ℝ) ≤
        (L.map (fun w =>
          (((Finset.Ioo 1 p).filter (fun (b : ℕ) =>
            ((b : ℝ) / p) ∈ Jstar ∧ producesIn T (schemeOfWord w) p b)).card : ℝ))).sum := by
      intro L
      induction L with
      | nil => simp
      | cons w L ih =>
        have hsub :
            (Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Jstar ∧ ∃ u ∈ w :: L, producesIn T (schemeOfWord u) p b) ⊆
            (Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Jstar ∧ producesIn T (schemeOfWord w) p b) ∪
            (Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Jstar ∧ ∃ u ∈ L, producesIn T (schemeOfWord u) p b) := by
          intro b hb
          rcases Finset.mem_filter.1 hb with ⟨hbI, hbJ, u, hu, hprod⟩
          rw [Finset.mem_union]
          rcases List.mem_cons.1 hu with rfl | huL
          · exact Or.inl (Finset.mem_filter.2 ⟨hbI, hbJ, hprod⟩)
          · exact Or.inr (Finset.mem_filter.2 ⟨hbI, hbJ, u, huL, hprod⟩)
        have h1 : (((Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Jstar ∧
              ∃ u ∈ w :: L, producesIn T (schemeOfWord u) p b)).card : ℝ) ≤
            (((Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Jstar ∧ producesIn T (schemeOfWord w) p b)).card : ℝ) +
            (((Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Jstar ∧
              ∃ u ∈ L, producesIn T (schemeOfWord u) p b)).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        simp only [List.map_cons, List.sum_cons]
        linarith
    exact hgen ws
  have hterm : ∀ w ∈ ws,
      (((Finset.Ioo 1 p).filter (fun (b : ℕ) =>
        ((b : ℝ) / p) ∈ Jstar ∧ producesIn T (schemeOfWord w) p b)).card : ℝ) ≤
      (p : ℝ) * (volume (Jstar ∩ realCrossingEvent (schemeOfWord w) X)).toReal +
        (2 + T.card : ℝ) * (j : ℝ) * ((smallTuples j X).card : ℝ) := by
    intro w hw
    have hwcost : wordCost w = j := (mem_wordsOfCost_iff j w).1 hw
    have htr := quotient_transfer (schemeCast hwcost (schemeOfWord w)) hp hX hT
      JstarPair JstarPair_convex JstarPair_sub JstarPair_disj
    dsimp only at htr
    rw [iUnion_JstarPair, realCrossingEvent_cast] at htr
    have hfilt : (Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Jstar ∧
          producesIn T (schemeCast hwcost (schemeOfWord w)) p b) =
        (Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Jstar ∧
          producesIn T (schemeOfWord w) p b) := by
      ext b; simp [producesIn_cast]
    rw [hfilt] at htr
    simpa [Nat.cast_ofNat] using htr
  have hlist_sum : ∀ (L : List Word), (∀ w ∈ L, w ∈ ws) →
      (L.map (fun w =>
        (((Finset.Ioo 1 p).filter (fun (b : ℕ) =>
          ((b : ℝ) / p) ∈ Jstar ∧ producesIn T (schemeOfWord w) p b)).card : ℝ))).sum ≤
      (p : ℝ) * (L.map (fun w => (volume (Jstar ∩ realCrossingEvent (schemeOfWord w) X)).toReal)).sum +
        (L.length : ℝ) * ((2 + T.card : ℝ) * (j : ℝ) * ((smallTuples j X).card : ℝ)) := by
    intro L hL
    induction L with
    | nil => simp
    | cons w L ih =>
      have hw := hterm w (hL w (by simp))
      have hih := ih (fun u hu => hL u (by simp [hu]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have hmain1 := le_trans hcard_list (hlist_sum ws fun _ h => h)
  have hvol_sum :
      (ws.map (fun w => (volume (Jstar ∩ realCrossingEvent (schemeOfWord w) X)).toReal)).sum ≤
      (35 : ℝ) ^ j * Real.sqrt δ := by
    have hfin : ∀ w ∈ ws, volume (Jstar ∩ realCrossingEvent (schemeOfWord w) X) ≠ ⊤ := by
      intro w _
      have h1 : volume (Jstar ∩ realCrossingEvent (schemeOfWord w) X) ≤ volume (Set.Ioo (0 : ℝ) 1) :=
        measure_mono (Set.inter_subset_right.trans fun _ hs => hs.1)
      rw [Real.volume_Ioo] at h1
      exact ne_top_of_le_ne_top (by simp) h1
    rw [ENNReal.toReal_list_sum ws (fun w => volume (Jstar ∩ realCrossingEvent (schemeOfWord w) X)) hfin]
    have hsum_le_div :
        (ws.map (fun w => volume (Jstar ∩ realCrossingEvent (schemeOfWord w) X))).sum ≤
        sumDivVol ws δ := by
      have hgen : ∀ (L : List Word), (∀ w ∈ L, wordCost w = j) →
          (L.map (fun w => volume (Jstar ∩ realCrossingEvent (schemeOfWord w) X))).sum ≤
          sumDivVol L δ := by
        intro L hL
        induction L with
        | nil => simp [sumDivVol]
        | cons w L ih =>
          have hw := hL w (by simp)
          simp only [List.map_cons, List.sum_cons, sumDivVol]
          gcongr
          · have h1 := volume_crossing_le_divVol w hX (by omega)
            have hδeq : 2 * (X : ℝ) ^ (-(1 : ℝ) / (wordCost w : ℝ)) = δ := by rw [hw]
            rw [hδeq] at h1; exact h1
          · exact ih (fun u hu => hL u (by simp [hu]))
      exact hgen ws fun w hw => (mem_wordsOfCost_iff j w).1 hw
    have hbound := le_trans hsum_le_div (sumDivVol_wordsOfCost_le j hδpos)
    have hfin_rhs : (35 : ℝ≥0∞) ^ j * ENNReal.ofReal (Real.sqrt δ) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) ENNReal.ofReal_ne_top
    refine le_trans (ENNReal.toReal_mono hfin_rhs hbound) ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    simp
  have hlen : (ws.length : ℝ) ≤ (3 : ℝ) ^ j := by exact_mod_cast length_wordsOfCost_le j
  have hmul_p : (p : ℝ) * (ws.map (fun w => (volume (Jstar ∩ realCrossingEvent (schemeOfWord w) X)).toReal)).sum ≤
      (p : ℝ) * ((35 : ℝ) ^ j * Real.sqrt δ) :=
    mul_le_mul_of_nonneg_left hvol_sum (Nat.cast_nonneg p)
  have hmul_len : (ws.length : ℝ) * ((2 + T.card : ℝ) * (j : ℝ) * ((smallTuples j X).card : ℝ)) ≤
      (3 : ℝ) ^ j * ((2 + T.card : ℝ) * (j : ℝ) * ((smallTuples j X).card : ℝ)) :=
    mul_le_mul_of_nonneg_right hlen (by positivity)
  linarith

/-- Finite grid bound, summed over the words of cost at most `k`. -/
theorem sixMove_finite_bound {p k X : ℕ} (hp : 0 < p)
    {T : Finset ℕ} (hT : ∀ t ∈ T, 0 < t ∧ t < p) (hk : 1 ≤ k) (hX : 2 ≤ X) :
    (((Finset.Ioo 1 p).filter (fun (b : ℕ) =>
        ((b : ℝ) / p) ∈ Jstar ∧
        ∃ w : Word, 1 ≤ wordCost w ∧ wordCost w ≤ k ∧ producesIn T (schemeOfWord w) p b)).card : ℝ)
      ≤ (p : ℝ) * ((k : ℝ) * Real.sqrt 2 * (35 : ℝ) ^ k * (X : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))))
        + (2 + T.card : ℝ) * (k : ℝ) ^ 2 * (3 : ℝ) ^ k * (X : ℝ) * (Real.exp 1 * (1 + Real.log X / k)) ^ k := by
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hsub :
      (Finset.Ioo 1 p).filter (fun (b : ℕ) =>
        ((b : ℝ) / p) ∈ Jstar ∧
        ∃ w : Word, 1 ≤ wordCost w ∧ wordCost w ≤ k ∧ producesIn T (schemeOfWord w) p b)
      ⊆ (Finset.Icc 1 k).biUnion (fun j =>
          (Finset.Ioo 1 p).filter (fun (b : ℕ) =>
            ((b : ℝ) / p) ∈ Jstar ∧ ∃ w ∈ wordsOfCost j, producesIn T (schemeOfWord w) p b)) := by
    intro b hb
    rcases Finset.mem_filter.1 hb with ⟨hbI, hbJ, w, hw1, hwk, hprod⟩
    exact Finset.mem_biUnion.2 ⟨wordCost w, Finset.mem_Icc.2 ⟨hw1, hwk⟩,
      Finset.mem_filter.2 ⟨hbI, hbJ, w, (mem_wordsOfCost_iff _ w).2 rfl, hprod⟩⟩
  have hcard_sum :
      (((Finset.Ioo 1 p).filter (fun (b : ℕ) =>
        ((b : ℝ) / p) ∈ Jstar ∧
        ∃ w : Word, 1 ≤ wordCost w ∧ wordCost w ≤ k ∧ producesIn T (schemeOfWord w) p b)).card : ℝ)
      ≤ ∑ j ∈ Finset.Icc 1 k,
          (((Finset.Ioo 1 p).filter (fun (b : ℕ) =>
            ((b : ℝ) / p) ∈ Jstar ∧ ∃ w ∈ wordsOfCost j, producesIn T (schemeOfWord w) p b)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hterm : ∀ j ∈ Finset.Icc 1 k,
      (((Finset.Ioo 1 p).filter (fun (b : ℕ) =>
        ((b : ℝ) / p) ∈ Jstar ∧ ∃ w ∈ wordsOfCost j, producesIn T (schemeOfWord w) p b)).card : ℝ)
      ≤ (p : ℝ) * (Real.sqrt 2 * (35 : ℝ) ^ k * (X : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))))
        + (2 + T.card : ℝ) * (k : ℝ) * (3 : ℝ) ^ k * ((smallTuples k X).card : ℝ) := by
    intro j hj
    rcases Finset.mem_Icc.1 hj with ⟨hj1, hjk⟩
    have hfix := sixMove_fixed_cost_bound hp hT hj1 hX1
    have hjR_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hjR_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    have hsq_eq : Real.sqrt (2 * (X : ℝ) ^ (-(1 : ℝ) / (j : ℝ))) =
        Real.sqrt 2 * (X : ℝ) ^ (-(1 : ℝ) / (2 * (j : ℝ))) := by
      rw [Real.sqrt_mul (by norm_num)]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]
      congr 1; ring
    have hexp_le : -(1 : ℝ) / (2 * (j : ℝ)) ≤ -(1 : ℝ) / (2 * (k : ℝ)) := by
      have h1 : 1 / (2 * (k : ℝ)) ≤ 1 / (2 * (j : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      simp only [neg_div]; linarith
    have hrpow_le : (X : ℝ) ^ (-(1 : ℝ) / (2 * (j : ℝ))) ≤ (X : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hXge1 hexp_le
    have h35_le : (35 : ℝ) ^ j ≤ (35 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hjk
    have h3_le : (3 : ℝ) ^ j ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hjk
    have hst_le : ((smallTuples j X).card : ℝ) ≤ ((smallTuples k X).card : ℝ) := by
      exact_mod_cast card_smallTuples_mono hjk
    have hcont : (35 : ℝ) ^ j * Real.sqrt (2 * (X : ℝ) ^ (-(1 : ℝ) / (j : ℝ))) ≤
        Real.sqrt 2 * (35 : ℝ) ^ k * (X : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) := by
      rw [hsq_eq]
      calc (35 : ℝ) ^ j * (Real.sqrt 2 * (X : ℝ) ^ (-(1 : ℝ) / (2 * (j : ℝ))))
          = Real.sqrt 2 * ((35 : ℝ) ^ j * (X : ℝ) ^ (-(1 : ℝ) / (2 * (j : ℝ)))) := by ring
        _ ≤ Real.sqrt 2 * ((35 : ℝ) ^ k * (X : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) := by
            gcongr
        _ = Real.sqrt 2 * (35 : ℝ) ^ k * (X : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))) := by ring
    have hdisc : (2 + T.card : ℝ) * (j : ℝ) * (3 : ℝ) ^ j * ((smallTuples j X).card : ℝ) ≤
        (2 + T.card : ℝ) * (k : ℝ) * (3 : ℝ) ^ k * ((smallTuples k X).card : ℝ) := by
      gcongr
    have hpcont : (p : ℝ) * ((35 : ℝ) ^ j * Real.sqrt (2 * (X : ℝ) ^ (-(1 : ℝ) / (j : ℝ)))) ≤
        (p : ℝ) * (Real.sqrt 2 * (35 : ℝ) ^ k * (X : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ)))) :=
      mul_le_mul_of_nonneg_left hcont (Nat.cast_nonneg p)
    linarith
  have hsum_le := le_trans hcard_sum (Finset.sum_le_sum hterm)
  rw [Finset.sum_const] at hsum_le
  have hcard_Icc : (Finset.Icc 1 k).card = k := by rw [Nat.card_Icc]; omega
  rw [hcard_Icc, nsmul_eq_mul] at hsum_le
  have hrankin := card_smallTuples_rankin hk hX
  have hdisc_mul : (k : ℝ) * ((2 + T.card : ℝ) * (k : ℝ) * (3 : ℝ) ^ k * ((smallTuples k X).card : ℝ)) ≤
      (2 + T.card : ℝ) * (k : ℝ) ^ 2 * (3 : ℝ) ^ k * (X : ℝ) * (Real.exp 1 * (1 + Real.log X / k)) ^ k := by
    calc (k : ℝ) * ((2 + T.card : ℝ) * (k : ℝ) * (3 : ℝ) ^ k * ((smallTuples k X).card : ℝ))
        = ((2 + T.card : ℝ) * (k : ℝ) ^ 2 * (3 : ℝ) ^ k) * ((smallTuples k X).card : ℝ) := by ring
      _ ≤ ((2 + T.card : ℝ) * (k : ℝ) ^ 2 * (3 : ℝ) ^ k) * ((X : ℝ) * (Real.exp 1 * (1 + Real.log X / k)) ^ k) :=
          mul_le_mul_of_nonneg_left hrankin (by positivity)
      _ = (2 + T.card : ℝ) * (k : ℝ) ^ 2 * (3 : ℝ) ^ k * (X : ℝ) * (Real.exp 1 * (1 + Real.log X / k)) ^ k := by ring
  calc _ ≤ (k : ℝ) * ((p : ℝ) * (Real.sqrt 2 * (35 : ℝ) ^ k * (X : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))))
            + (2 + T.card : ℝ) * (k : ℝ) * (3 : ℝ) ^ k * ((smallTuples k X).card : ℝ)) := hsum_le
    _ = (p : ℝ) * ((k : ℝ) * Real.sqrt 2 * (35 : ℝ) ^ k * (X : ℝ) ^ (-(1 : ℝ) / (2 * (k : ℝ))))
        + (k : ℝ) * ((2 + T.card : ℝ) * (k : ℝ) * (3 : ℝ) ^ k * ((smallTuples k X).card : ℝ)) := by ring
    _ ≤ _ := by linarith

/-- Lower bound on the number of `b ∈ Ioo 1 p` with `b / p ∈ J*`: for `p ≥ 100`,
at least `p / 5` integers `b ∈ Ioo 1 p` satisfy `b / p ∈ J*`. -/
lemma card_Jstar_points_ge {p : ℕ} (hp : 100 ≤ p) :
    (p : ℝ) / 5 ≤ (((Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Jstar)).card : ℝ) := by
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hsub_count : ∀ {a c : ℝ}, 0 < a → a < c → c < 1 →
      (c - a) * (p : ℝ) - 2 ≤
        (((Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Set.Icc a c)).card : ℝ) := by
    intro a c ha hac hc1
    set lo : ℕ := Nat.ceil (a * (p : ℝ))
    set hi : ℕ := Nat.floor (c * (p : ℝ))
    have hcp_nn : 0 ≤ c * (p : ℝ) := mul_nonneg (by linarith) hppos.le
    have hap_nn : 0 ≤ a * (p : ℝ) := mul_nonneg ha.le hppos.le
    have hsub : Finset.Icc (max 2 lo) hi ⊆
        (Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Set.Icc a c) := by
      intro b hb
      rcases Finset.mem_Icc.1 hb with ⟨hblo, hbhi⟩
      have hb2 : 2 ≤ b := le_trans (le_max_left 2 lo) hblo
      have hb_lo : lo ≤ b := le_trans (le_max_right 2 lo) hblo
      have hlo_ge : a * (p : ℝ) ≤ (b : ℝ) :=
        le_trans (Nat.le_ceil (a * (p : ℝ))) (by exact_mod_cast hb_lo)
      have hhi_le : (b : ℝ) ≤ c * (p : ℝ) :=
        le_trans (by exact_mod_cast hbhi) (Nat.floor_le hcp_nn)
      have hbp : b < p := by
        have : (b : ℝ) < (p : ℝ) := by nlinarith
        exact_mod_cast this
      refine Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨by omega, hbp⟩, ?_, ?_⟩
      · exact (le_div_iff₀ hppos).2 hlo_ge
      · exact (div_le_iff₀ hppos).2 hhi_le
    have hcard_ge : hi + 1 - max 2 lo ≤
        ((Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Set.Icc a c)).card := by
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    have hhi_gt : c * (p : ℝ) - 1 < (hi : ℝ) := by
      have := Nat.lt_floor_add_one (c * (p : ℝ)); linarith
    have hlo_lt : (lo : ℝ) < a * (p : ℝ) + 1 := Nat.ceil_lt_add_one hap_nn
    have hmax_le : ((max 2 lo : ℕ) : ℝ) ≤ max (2 : ℝ) (a * (p : ℝ) + 1) := by
      rw [Nat.cast_max]; simp only [Nat.cast_ofNat]; exact max_le_max_left 2 hlo_lt.le
    by_cases hle : max 2 lo ≤ hi
    · have h1 : (hi : ℝ) + 1 - ((max 2 lo : ℕ) : ℝ) ≤
          (((Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Set.Icc a c)).card : ℝ) := by
        have hcast : ((hi + 1 - max 2 lo : ℕ) : ℝ) = (hi : ℝ) + 1 - ((max 2 lo : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        rw [← hcast]; exact_mod_cast hcard_ge
      by_cases ha2 : (2 : ℝ) ≤ a * (p : ℝ) + 1
      · rw [max_eq_right ha2] at hmax_le; linarith
      · push Not at ha2; rw [max_eq_left ha2.le] at hmax_le; linarith
    · push Not at hle
      have hnonneg : (0 : ℝ) ≤ (((Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Set.Icc a c)).card : ℝ) :=
        Nat.cast_nonneg _
      have hmax_gt : (hi : ℝ) + 1 ≤ ((max 2 lo : ℕ) : ℝ) := by
        have : hi + 1 ≤ max 2 lo := by omega
        exact_mod_cast this
      by_cases ha2 : (2 : ℝ) ≤ a * (p : ℝ) + 1
      · rw [max_eq_right ha2] at hmax_le; linarith
      · push Not at ha2; rw [max_eq_left ha2.le] at hmax_le; linarith
  have h1 := hsub_count (a := 4 / 11) (c := 3 / 7) (by norm_num) (by norm_num) (by norm_num)
  have h2 := hsub_count (a := 4 / 7) (c := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hdisj : Disjoint
      ((Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Set.Icc (4 / 11 : ℝ) (3 / 7)))
      ((Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Set.Icc (4 / 7 : ℝ) (3 / 4))) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    have h1' := (Finset.mem_filter.1 hb1).2.2
    have h2' := (Finset.mem_filter.1 hb2).2.1
    linarith
  have hunion :
      (Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Set.Icc (4 / 11 : ℝ) (3 / 7)) ∪
      (Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Set.Icc (4 / 7 : ℝ) (3 / 4)) =
      (Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Jstar) := by
    ext b; simp [Jstar, and_or_left]
  have hcard_eq :
      (((Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Jstar)).card : ℝ) =
      (((Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Set.Icc (4 / 11 : ℝ) (3 / 7))).card : ℝ) +
      (((Finset.Ioo 1 p).filter (fun (b : ℕ) => ((b : ℝ) / p) ∈ Set.Icc (4 / 7 : ℝ) (3 / 4))).card : ℝ) := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have hp100 : (100 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [hcard_eq]
  linarith

end ShortGCD.Modulus.Grid
