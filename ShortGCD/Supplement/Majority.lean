module

public import Mathlib

@[expose] public section

/-! # Finite tests, majority branches and discrete moments

A finite tree need only distinguish a chosen set of inputs from their doubles.
For a set of coprime pairs this is necessary for a correct coprimeness test.
All registers persist. The arithmetic here is total, with `x % 0 = x` and
out-of-range reads equal to zero. The packed graphs used in the obstruction
have in-range references and strictly positive divisors on their hits.
-/

namespace ShortGCD.Moments

open Finset

/-- Remainders are appended. The two tests and the Boolean return use no calls. -/
inductive DetTree where
  | leaf (ans : Bool) : DetTree
  | rem (i j : ℕ) (next : DetTree) : DetTree
  | testEq0 (i : ℕ) (onTrue onFalse : DetTree) : DetTree
  | testEq1 (i : ℕ) (onTrue onFalse : DetTree) : DetTree
  deriving Repr

def DetTree.eval : DetTree → List ℕ → Bool
  | .leaf ans, _ => ans
  | .rem i j next, regs => next.eval (regs ++ [regs.getD i 0 % regs.getD j 0])
  | .testEq0 i onTrue onFalse, regs =>
      if regs.getD i 0 = 0 then onTrue.eval regs else onFalse.eval regs
  | .testEq1 i onTrue onFalse, regs =>
      if regs.getD i 0 = 1 then onTrue.eval regs else onFalse.eval regs

def DetTree.remCalls : DetTree → List ℕ → ℕ
  | .leaf _, _ => 0
  | .rem i j next, regs => 1 + next.remCalls (regs ++ [regs.getD i 0 % regs.getD j 0])
  | .testEq0 i onTrue onFalse, regs =>
      if regs.getD i 0 = 0 then onTrue.remCalls regs else onFalse.remCalls regs
  | .testEq1 i onTrue onFalse, regs =>
      if regs.getD i 0 = 1 then onTrue.remCalls regs else onFalse.remCalls regs

def DetTree.hitsOne : DetTree → List ℕ → Prop
  | .leaf _, regs => 1 ∈ regs
  | .rem i j next, regs =>
      1 ∈ regs ∨ next.hitsOne (regs ++ [regs.getD i 0 % regs.getD j 0])
  | .testEq0 i onTrue onFalse, regs =>
      1 ∈ regs ∨ if regs.getD i 0 = 0 then onTrue.hitsOne regs else onFalse.hitsOne regs
  | .testEq1 i onTrue onFalse, regs =>
      1 ∈ regs ∨ if regs.getD i 0 = 1 then onTrue.hitsOne regs else onFalse.hitsOne regs

/-- The finite correctness condition at the inputs used in the argument. -/
def DetTree.Separates (t : DetTree) (W : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ W, t.eval [p.1,p.2] ≠ t.eval [2*p.1,2*p.2]

private lemma getD_map_mul (regs : List ℕ) (d i : ℕ) :
    (regs.map (d * ·)).getD i 0 = d * regs.getD i 0 := by
  induction regs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih i

private lemma getD_mem_of_ne_zero {regs : List ℕ} {i : ℕ} (h : regs.getD i 0 ≠ 0) :
    regs.getD i 0 ∈ regs := by
  by_cases hi : i < regs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)] at h
    exact absurd rfl h

/-- If the original computation never contains one then scaling cannot change its tests. -/
theorem evalTree_scale_eq (t : DetTree) (regs : List ℕ) {d : ℕ} (hd : 2 ≤ d)
    (hno1 : ¬ t.hitsOne regs) :
    t.eval (regs.map (d * ·)) = t.eval regs := by
  induction t generalizing regs with
  | leaf ans => rfl
  | rem i j next ih =>
    simp only [DetTree.hitsOne, not_or] at hno1
    simp only [DetTree.eval]
    have hmod : (regs.map (d * ·)).getD i 0 % (regs.map (d * ·)).getD j 0 =
        d * (regs.getD i 0 % regs.getD j 0) := by
      rw [getD_map_mul, getD_map_mul, Nat.mul_mod_mul_left]
    rw [hmod]
    have hmap : regs.map (d * ·) ++ [d * (regs.getD i 0 % regs.getD j 0)] =
        (regs ++ [regs.getD i 0 % regs.getD j 0]).map (d * ·) := by simp
    rw [hmap]
    exact ih _ hno1.2
  | testEq0 i onTrue onFalse ihT ihF =>
    simp only [DetTree.hitsOne, not_or] at hno1
    simp only [DetTree.eval, getD_map_mul]
    have hd0 : d ≠ 0 := by omega
    by_cases h0 : regs.getD i 0 = 0
    · simp only [h0, mul_zero, ↓reduceIte]
      simp only [h0, ↓reduceIte] at hno1
      exact ihT regs hno1.2
    · have hm0 : d * regs.getD i 0 ≠ 0 := mul_ne_zero hd0 h0
      simp only [hm0, h0, ↓reduceIte]
      simp only [h0, ↓reduceIte] at hno1
      exact ihF regs hno1.2
  | testEq1 i onTrue onFalse ihT ihF =>
    simp only [DetTree.hitsOne, not_or] at hno1
    have h1 : regs.getD i 0 ≠ 1 := by
      intro heq
      have hmem : 1 ∈ regs := heq ▸ getD_mem_of_ne_zero (by omega)
      exact hno1.1 hmem
    have hm1 : d * regs.getD i 0 ≠ 1 := by
      intro heq
      have hd1 : d = 1 := Nat.eq_one_of_mul_eq_one_right heq
      omega
    simp only [DetTree.eval, getD_map_mul, hm1, h1, ↓reduceIte]
    simp only [h1, ↓reduceIte] at hno1
    exact ihF regs hno1.2

theorem separates_hit {t : DetTree} {W : Finset (ℕ × ℕ)} (hsep : t.Separates W)
    {p : ℕ × ℕ} (hp : p ∈ W) : t.hitsOne [p.1,p.2] := by
  by_contra h
  exact hsep p hp (evalTree_scale_eq t _ (d := 2) le_rfl h).symm

/-- Operand pairs in chronological order, with oldest register first. -/
abbrev Scheme := List (ℕ × ℕ)

def execScheme : Scheme → List ℕ → List ℕ
  | [], regs => regs
  | (i, j) :: rest, regs => execScheme rest (regs ++ [regs.getD i 0 % regs.getD j 0])

lemma execScheme_append (S₁ S₂ : Scheme) (regs : List ℕ) :
    execScheme (S₁ ++ S₂) regs = execScheme S₂ (execScheme S₁ regs) := by
  induction S₁ generalizing regs with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk i j => exact ih _

lemma mem_execScheme_of_mem (S : Scheme) {regs : List ℕ} {x : ℕ} (hx : x ∈ regs) :
    x ∈ execScheme S regs := by
  induction S generalizing regs with
  | nil => exact hx
  | cons p rest ih =>
    cases p with
    | mk i j => exact ih (List.mem_append_left _ hx)

/-- Each register has the same zero test on all inputs still in play. -/
def UniformZeroSign (W : Finset (ℕ × ℕ)) (S : Scheme) : Prop :=
  ∀ r : ℕ, (∀ p ∈ W, (execScheme S [p.1, p.2]).getD r 0 = 0) ∨
           (∀ p ∈ W, (execScheme S [p.1, p.2]).getD r 0 ≠ 0)

private lemma uniformZeroSign_subset {W' W : Finset (ℕ × ℕ)} {S : Scheme}
    (hsub : W' ⊆ W) (hu : UniformZeroSign W S) : UniformZeroSign W' S := by
  intro r
  rcases hu r with h0 | h1
  · exact Or.inl fun p hp => h0 p (hsub hp)
  · exact Or.inr fun p hp => h1 p (hsub hp)

lemma execScheme_length (S : Scheme) (regs : List ℕ) :
    (execScheme S regs).length = regs.length + S.length := by
  induction S generalizing regs with
  | nil => simp [execScheme]
  | cons p rest ih =>
    cases p with
    | mk i j =>
      simp only [execScheme, ih, List.length_append, List.length_cons, List.length_nil]
      omega

lemma getD_append_single (l : List ℕ) (v r : ℕ) :
    (l ++ [v]).getD r 0 = if r < l.length then l.getD r 0 else if r = l.length then v else 0 := by
  by_cases hlt : r < l.length
  · simp only [hlt, ↓reduceIte]
    have hlt' : r < (l ++ [v]).length := by simp; omega
    rw [List.getD_eq_getElem _ _ hlt', List.getD_eq_getElem _ _ hlt, List.getElem_append_left hlt]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : r = l.length
    · subst heq
      simp only [↓reduceIte]
      have hlt' : l.length < (l ++ [v]).length := by simp
      rw [List.getD_eq_getElem _ _ hlt']
      simp
    · simp only [heq, ↓reduceIte]
      have hge : (l ++ [v]).length ≤ r := by simp; omega
      rw [List.getD_eq_default _ _ hge]

private lemma uniformZeroSign_snoc {W' W : Finset (ℕ × ℕ)} {S : Scheme} {i j : ℕ}
    (hsub : W' ⊆ W) (hu : UniformZeroSign W S)
    (hnew : (∀ p ∈ W', (execScheme S [p.1, p.2]).getD i 0 % (execScheme S [p.1, p.2]).getD j 0 = 0) ∨
            (∀ p ∈ W', (execScheme S [p.1, p.2]).getD i 0 % (execScheme S [p.1, p.2]).getD j 0 ≠ 0)) :
    UniformZeroSign W' (S ++ [(i, j)]) := by
  intro r
  have hlen : ∀ p : ℕ × ℕ, (execScheme S [p.1, p.2]).length = 2 + S.length := fun p =>
    execScheme_length S [p.1, p.2]
  have hstep : ∀ p : ℕ × ℕ,
      (execScheme (S ++ [(i, j)]) [p.1, p.2]).getD r 0 =
        if r < 2 + S.length then (execScheme S [p.1, p.2]).getD r 0
        else if r = 2 + S.length then
          (execScheme S [p.1, p.2]).getD i 0 % (execScheme S [p.1, p.2]).getD j 0
        else 0 := by
    intro p
    rw [execScheme_append]
    simp only [execScheme]
    rw [getD_append_single, hlen p]
  by_cases hlt : r < 2 + S.length
  · rcases hu r with h0 | h1
    · left; intro p hp; simp only [hstep p, hlt, ↓reduceIte]; exact h0 p (hsub hp)
    · right; intro p hp; simp only [hstep p, hlt, ↓reduceIte]; exact h1 p (hsub hp)
  · by_cases heq : r = 2 + S.length
    · rcases hnew with h0 | h1
      · left; intro p hp; rw [hstep p]; simp only [heq, lt_self_iff_false, ↓reduceIte]; exact h0 p hp
      · right; intro p hp; rw [hstep p]; simp only [heq, lt_self_iff_false, ↓reduceIte]; exact h1 p hp
    · left; intro p hp; rw [hstep p]; simp only [hlt, heq, ↓reduceIte]

/-- Charge a factor of two when a new value is appended. A positive one-test
needs no split since that input already has the required hit. -/
theorem majority_adversary_aux (t : DetTree) (S : Scheme) (W : Finset (ℕ × ℕ)) (k : ℕ)
    (hu : UniformZeroSign W S)
    (hinv : ∀ p ∈ W, 1 ∈ execScheme S [p.1, p.2] ∨
      (t.remCalls (execScheme S [p.1, p.2]) ≤ k ∧ t.hitsOne (execScheme S [p.1, p.2]))) :
    ∃ (S' : Scheme) (W' : Finset (ℕ × ℕ)),
      S'.length ≤ k ∧ W' ⊆ W ∧
      W.card ≤ 2 ^ S'.length * W'.card ∧
      ∀ p ∈ W', 1 ∈ execScheme (S ++ S') [p.1, p.2] := by
  induction t generalizing S W k with
  | leaf ans =>
    refine ⟨[], W, by simp, Subset.rfl, by simp, fun p hp => ?_⟩
    rcases hinv p hp with h1 | ⟨_, hhit⟩
    · simpa using h1
    · simpa [DetTree.hitsOne] using hhit
  | rem i j next ih =>
    by_cases hne : ∃ p ∈ W, 1 ∉ execScheme S [p.1, p.2]
    · obtain ⟨p0, hp0, hnot1⟩ := hne
      have hk1 : 1 ≤ k := by
        rcases hinv p0 hp0 with h1 | ⟨hrc, _⟩
        · exact absurd h1 hnot1
        · simp only [DetTree.remCalls] at hrc; omega
      -- Split W into those where the new remainder is 0 vs > 0, and pick the larger half.
      let f : ℕ × ℕ → ℕ := fun p =>
        (execScheme S [p.1, p.2]).getD i 0 % (execScheme S [p.1, p.2]).getD j 0
      let W0 := W.filter (fun p => f p = 0)
      let W1 := W.filter (fun p => f p ≠ 0)
      have hpart : W.card = W0.card + W1.card := by
        have := Finset.card_filter_add_card_filter_not (s := W) (p := fun p => f p = 0)
        simpa [W0, W1] using this.symm
      -- Pick W_next ∈ {W0, W1} of size ≥ W.card / 2
      have hchoose : ∃ Wnext : Finset (ℕ × ℕ),
          Wnext ⊆ W ∧ W.card ≤ 2 * Wnext.card ∧
          ((∀ p ∈ Wnext, f p = 0) ∨ (∀ p ∈ Wnext, f p ≠ 0)) := by
        by_cases hle : W1.card ≤ W0.card
        · exact ⟨W0, filter_subset _ _, by omega, Or.inl fun p hp => (mem_filter.mp hp).2⟩
        · exact ⟨W1, filter_subset _ _, by omega, Or.inr fun p hp => (mem_filter.mp hp).2⟩
      obtain ⟨Wnext, hsub, hcard, hsign⟩ := hchoose
      have hu' : UniformZeroSign Wnext (S ++ [(i, j)]) :=
        uniformZeroSign_snoc hsub hu hsign
      have hinv' : ∀ p ∈ Wnext, 1 ∈ execScheme (S ++ [(i, j)]) [p.1, p.2] ∨
          (next.remCalls (execScheme (S ++ [(i, j)]) [p.1, p.2]) ≤ k - 1 ∧
           next.hitsOne (execScheme (S ++ [(i, j)]) [p.1, p.2])) := by
        intro p hp
        rcases hinv p (hsub hp) with h1 | ⟨hrc, hhit⟩
        · left; rw [execScheme_append]; exact mem_execScheme_of_mem _ h1
        · simp only [DetTree.remCalls, DetTree.hitsOne] at hrc hhit
          rcases hhit with h1 | hhit'
          · left; rw [execScheme_append]; exact mem_execScheme_of_mem _ h1
          · right
            rw [execScheme_append]
            simp only [execScheme]
            exact ⟨by omega, hhit'⟩
      obtain ⟨S', W', hlen', hsub', hcard', hhit'⟩ := ih (S ++ [(i, j)]) Wnext (k - 1) hu' hinv'
      refine ⟨(i, j) :: S', W', by simp; omega, hsub'.trans hsub, ?_, ?_⟩
      · calc W.card ≤ 2 * Wnext.card := hcard
          _ ≤ 2 * (2 ^ S'.length * W'.card) := Nat.mul_le_mul_left 2 hcard'
          _ = 2 ^ ((i, j) :: S').length * W'.card := by simp only [List.length_cons, pow_succ]; ring
      · intro p hp
        have := hhit' p hp
        simpa [List.append_assoc] using this
    · -- Every p ∈ W already hit 1 in S.
      push Not at hne
      exact ⟨[], W, by simp, Subset.rfl, by simp, fun p hp => by simpa using hne p hp⟩
  | testEq0 i onTrue onFalse ihT ihF =>
    rcases hu i with h0 | h1
    · refine ihT S W k hu fun p hp => ?_
      rcases hinv p hp with hhit1 | ⟨hrc, hhit⟩
      · exact Or.inl hhit1
      · simp only [DetTree.remCalls, DetTree.hitsOne, h0 p hp, ↓reduceIte] at hrc hhit
        rcases hhit with h1' | hhit'
        · exact Or.inl h1'
        · exact Or.inr ⟨hrc, hhit'⟩
    · refine ihF S W k hu fun p hp => ?_
      rcases hinv p hp with hhit1 | ⟨hrc, hhit⟩
      · exact Or.inl hhit1
      · simp only [DetTree.remCalls, DetTree.hitsOne, h1 p hp, ↓reduceIte] at hrc hhit
        rcases hhit with h1' | hhit'
        · exact Or.inl h1'
        · exact Or.inr ⟨hrc, hhit'⟩
  | testEq1 i onTrue onFalse ihT ihF =>
    -- Follow `onFalse` since any pair with register i equal to 1 has already succeeded.
    refine ihF S W k hu fun p hp => ?_
    rcases hinv p hp with hhit1 | ⟨hrc, hhit⟩
    · exact Or.inl hhit1
    · by_cases heq1 : (execScheme S [p.1, p.2]).getD i 0 = 1
      · left
        exact heq1 ▸ getD_mem_of_ne_zero (by omega)
      · simp only [DetTree.remCalls, DetTree.hitsOne, heq1, ↓reduceIte] at hrc hhit
        rcases hhit with h1' | hhit'
        · exact Or.inl h1'
        · exact Or.inr ⟨hrc, hhit'⟩

/-- One fixed list of instructions hits one on a fraction at least `2^(-length)`. -/
theorem finite_majority_adversary {t : DetTree} (W₀ : Finset (ℕ × ℕ)) (k : ℕ)
    (hsep : t.Separates W₀)
    (hW₀ : ∀ p ∈ W₀, 2 ≤ p.2 ∧ p.2 < p.1)
    (hcalls : ∀ p ∈ W₀, t.remCalls [p.1, p.2] ≤ k) :
    ∃ (S : Scheme) (W : Finset (ℕ × ℕ)),
      S.length ≤ k ∧ W ⊆ W₀ ∧
      W₀.card ≤ 2 ^ S.length * W.card ∧
      ∀ p ∈ W, 1 ∈ execScheme S [p.1, p.2] := by
  have hu0 : UniformZeroSign W₀ [] := by
    intro r
    match r with
    | 0 => right; intro p hp; have := hW₀ p hp; simp [execScheme]; omega
    | 1 => right; intro p hp; have := hW₀ p hp; simp [execScheme]; omega
    | r + 2 => left; intro p _; simp [execScheme]
  have hinv0 : ∀ p ∈ W₀, 1 ∈ execScheme [] [p.1, p.2] ∨
      (t.remCalls (execScheme [] [p.1, p.2]) ≤ k ∧ t.hitsOne (execScheme [] [p.1, p.2])) := by
    intro p hp
    right
    exact ⟨hcalls p hp, separates_hit hsep hp⟩
  simpa using majority_adversary_aux t [] W₀ k hu0 hinv0

/-- Totalized value of register `m`, with the two inputs at positions zero and one. -/
def regVal (S : Scheme) (a b m : ℕ) : ℕ :=
  (execScheme S [a, b]).getD m 0

lemma hit_one_exists_reg {S : Scheme} {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h1 : 1 ∈ execScheme S [a, b]) :
    ∃ m ∈ Finset.Ico 2 (2 + S.length), regVal S a b m = 1 := by
  rw [List.mem_iff_getElem] at h1
  obtain ⟨m, hm, hval⟩ := h1
  have hlen : (execScheme S [a, b]).length = 2 + S.length := execScheme_length S [a, b]
  have hm2 : 2 ≤ m := by
    by_contra hlt
    push Not at hlt
    have hpref : ∀ idx < 2, (execScheme S [a, b]).getD idx 0 = ([a, b] : List ℕ).getD idx 0 := by
      clear hm hval hlen hlt m
      intro idx hidx
      suffices h : ∀ (T : Scheme) (l : List ℕ), idx < l.length →
          (execScheme T l).getD idx 0 = l.getD idx 0 by
        exact h S [a, b] (by simpa using hidx)
      intro T
      induction T with
      | nil => intro l _; rfl
      | cons p rest ih =>
        intro l hl
        cases p with
        | mk i j =>
          simp only [execScheme]
          rw [ih (l ++ [l.getD i 0 % l.getD j 0]) (by simp; omega)]
          simp only [getD_append_single, hl, ↓reduceIte]
    have hget : (execScheme S [a, b]).getD m 0 = 1 := by
      rw [List.getD_eq_getElem _ _ hm]; exact hval
    rw [hpref m hlt] at hget
    interval_cases m <;> simp at hget <;> omega
  refine ⟨m, Finset.mem_Ico.mpr ⟨hm2, by omega⟩, ?_⟩
  unfold regVal
  rw [List.getD_eq_getElem _ _ hm]
  exact hval

/-- A sufficiently small sum of hit counts forces a long branch. -/
theorem hit_one_bound_implies_exceeds_k {W₀ : Finset (ℕ × ℕ)} {k : ℕ}
    (hW₀ : ∀ p ∈ W₀, 2 ≤ p.2 ∧ p.2 < p.1)
    (hbound : ∀ S : Scheme, S.length ≤ k →
      2 ^ k * (Finset.Ico 2 (2 + S.length)).sum
        (fun m => (W₀.filter (fun p => regVal S p.1 p.2 m = 1)).card) < W₀.card)
    {t : DetTree} (hsep : t.Separates W₀) :
    ∃ p ∈ W₀, k < t.remCalls [p.1, p.2] := by
  by_contra hall
  push Not at hall
  obtain ⟨S, W, hlen, hsub, hcard, hhit⟩ := finite_majority_adversary W₀ k hsep hW₀ hall
  have hcover : W ⊆ (Finset.Ico 2 (2 + S.length)).biUnion
      (fun m => W₀.filter (fun p => regVal S p.1 p.2 m = 1)) := by
    intro p hp
    obtain ⟨hb, hba⟩ := hW₀ p (hsub hp)
    obtain ⟨m, hm, hval⟩ := hit_one_exists_reg (by omega) hb (hhit p hp)
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨hsub hp, hval⟩⟩
  have hWle : W.card ≤ (Finset.Ico 2 (2 + S.length)).sum
      (fun m => (W₀.filter (fun p => regVal S p.1 p.2 m = 1)).card) :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hpow : 2 ^ S.length ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hlen
  have hge : W₀.card ≤ 2 ^ k * (Finset.Ico 2 (2 + S.length)).sum
      (fun m => (W₀.filter (fun p => regVal S p.1 p.2 m = 1)).card) := by
    calc W₀.card ≤ 2 ^ S.length * W.card := hcard
      _ ≤ 2 ^ k * W.card := Nat.mul_le_mul_right _ hpow
      _ ≤ 2 ^ k * _ := Nat.mul_le_mul_left _ hWle
  exact absurd (hbound S hlen) (Nat.not_lt.mpr hge)

/-- On a hit the moment summand is at least `M^σ`. -/
theorem markov_hit_one_of_nvm {W₀ : Finset (ℕ × ℕ)} {S : Scheme} {m M : ℕ} {σ C : ℝ}
    (hM : 0 < M) (hσ : 0 ≤ σ)
    (haM : ∀ p ∈ W₀, M ≤ p.1)
    (hnvm : (W₀.sum fun p =>
      if regVal S p.1 p.2 m = 0 then (0 : ℝ)
      else ((p.1 : ℝ) / (regVal S p.1 p.2 m : ℝ)) ^ σ) ≤ C * (W₀.card : ℝ)) :
    ((W₀.filter (fun p => regVal S p.1 p.2 m = 1)).card : ℝ) * (M : ℝ) ^ σ ≤
      C * (W₀.card : ℝ) := by
  have hstep1 : ((W₀.filter (fun p => regVal S p.1 p.2 m = 1)).card : ℝ) * (M : ℝ) ^ σ =
      (W₀.filter (fun p => regVal S p.1 p.2 m = 1)).sum (fun _ => (M : ℝ) ^ σ) := by
    simp
  rw [hstep1]
  refine le_trans ?_ hnvm
  have hle_filter : (W₀.filter (fun p => regVal S p.1 p.2 m = 1)).sum (fun _ => (M : ℝ) ^ σ) ≤
      (W₀.filter (fun p => regVal S p.1 p.2 m = 1)).sum (fun p =>
        if regVal S p.1 p.2 m = 0 then (0 : ℝ)
        else ((p.1 : ℝ) / (regVal S p.1 p.2 m : ℝ)) ^ σ) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hv1 : regVal S p.1 p.2 m = 1 := (Finset.mem_filter.mp hp).2
    have hpW : p ∈ W₀ := (Finset.mem_filter.mp hp).1
    simp only [hv1, one_ne_zero, ↓reduceIte, Nat.cast_one, div_one]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast haM p hpW) hσ
  refine le_trans hle_filter ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ => ?_
  split_ifs
  · exact le_rfl
  · positivity

/-- A conditional decision lower bound. See `Obstruction.lean` for the limitations
of the moment hypothesis even when the input distribution can be chosen. -/
theorem nvm_implies_tree_exceeds_k {W₀ : Finset (ℕ × ℕ)} {k M : ℕ} {σ B : ℝ}
    (hne : W₀.Nonempty) (hM : 0 < M) (hσ : 0 ≤ σ)
    (hW₀ : ∀ p ∈ W₀, 2 ≤ p.2 ∧ p.2 < p.1)
    (haM : ∀ p ∈ W₀, M ≤ p.1)
    (hnvm : ∀ (S : Scheme), S.length ≤ k → ∀ m ∈ Finset.Ico 2 (2 + S.length),
      (W₀.sum fun p =>
        if regVal S p.1 p.2 m = 0 then (0 : ℝ)
        else ((p.1 : ℝ) / (regVal S p.1 p.2 m : ℝ)) ^ σ) ≤ B ^ k * (W₀.card : ℝ))
    (hgap : (2 : ℝ) ^ k * (k : ℝ) * B ^ k < (M : ℝ) ^ σ)
    {t : DetTree} (hsep : t.Separates W₀) :
    ∃ p ∈ W₀, k < t.remCalls [p.1, p.2] := by
  refine hit_one_bound_implies_exceeds_k hW₀ ?_ hsep
  intro S hlen
  by_cases hS0 : S.length = 0
  · simp [hS0, hne.card_pos]
  · have hMpos : (0 : ℝ) < (M : ℝ) ^ σ := Real.rpow_pos_of_pos (by exact_mod_cast hM) σ
    have hWpos : (0 : ℝ) < (W₀.card : ℝ) := by exact_mod_cast hne.card_pos
    have hsum_real : ((Finset.Ico 2 (2 + S.length)).sum
        (fun m => ((W₀.filter (fun p => regVal S p.1 p.2 m = 1)).card : ℝ))) * (M : ℝ) ^ σ ≤
        (S.length : ℝ) * (B ^ k * (W₀.card : ℝ)) := by
      rw [Finset.sum_mul]
      calc (Finset.Ico 2 (2 + S.length)).sum
            (fun m => ((W₀.filter (fun p => regVal S p.1 p.2 m = 1)).card : ℝ) * (M : ℝ) ^ σ)
          ≤ (Finset.Ico 2 (2 + S.length)).sum (fun _ => B ^ k * (W₀.card : ℝ)) :=
            Finset.sum_le_sum fun m hm => markov_hit_one_of_nvm hM hσ haM (hnvm S hlen m hm)
        _ = (S.length : ℝ) * (B ^ k * (W₀.card : ℝ)) := by simp
    have hSlen_real : (S.length : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlen
    have hBk_nn : 0 ≤ B ^ k := by
      have h2mem : 2 ∈ Finset.Ico 2 (2 + S.length) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      have h0le : (0 : ℝ) ≤ B ^ k * (W₀.card : ℝ) := by
        refine le_trans ?_ (hnvm S hlen 2 h2mem)
        refine Finset.sum_nonneg fun p _ => ?_
        split_ifs
        · exact le_rfl
        · positivity
      exact nonneg_of_mul_nonneg_left h0le hWpos
    have hreal : ((2 ^ k * (Finset.Ico 2 (2 + S.length)).sum
        (fun m => (W₀.filter (fun p => regVal S p.1 p.2 m = 1)).card) : ℕ) : ℝ) * (M : ℝ) ^ σ <
        (W₀.card : ℝ) * (M : ℝ) ^ σ := by
      push_cast
      calc (2 : ℝ) ^ k * ((Finset.Ico 2 (2 + S.length)).sum
              (fun m => ((W₀.filter (fun p => regVal S p.1 p.2 m = 1)).card : ℝ))) * (M : ℝ) ^ σ
          = (2 : ℝ) ^ k * (((Finset.Ico 2 (2 + S.length)).sum
              (fun m => ((W₀.filter (fun p => regVal S p.1 p.2 m = 1)).card : ℝ))) * (M : ℝ) ^ σ) := by
            ring
        _ ≤ (2 : ℝ) ^ k * ((S.length : ℝ) * (B ^ k * (W₀.card : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_real (by positivity)
        _ ≤ (2 : ℝ) ^ k * ((k : ℝ) * (B ^ k * (W₀.card : ℝ))) := by
            gcongr
        _ = ((2 : ℝ) ^ k * (k : ℝ) * B ^ k) * (W₀.card : ℝ) := by ring
        _ < (M : ℝ) ^ σ * (W₀.card : ℝ) := mul_lt_mul_of_pos_right hgap hWpos
        _ = (W₀.card : ℝ) * (M : ℝ) ^ σ := by ring
    exact_mod_cast lt_of_mul_lt_mul_right hreal hMpos.le

def pierceIter (a b : ℕ) : ℕ → ℕ
  | 0 => b
  | i + 1 => a % pierceIter a b i

def pierceLcm (k : ℕ) : ℕ :=
  (Finset.Icc 3 (k + 2)).lcm id

lemma pierceLcm_pos (k : ℕ) (_hk : 1 ≤ k) : 0 < pierceLcm k := by
  unfold pierceLcm
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  obtain ⟨x, hx, hx0⟩ := h0
  simp only [Finset.mem_Icc, id_eq] at hx hx0
  omega

lemma dvd_pierceLcm {k m : ℕ} (hm1 : 3 ≤ m) (hm2 : m ≤ k + 2) : m ∣ pierceLcm k := by
  unfold pierceLcm
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hm1, hm2⟩)

/-- On this coprime input the next `k` Pierce steps decrement the smaller argument. -/
theorem pierce_lcm_witness (k : ℕ) (hk : 1 ≤ k) :
    Nat.Coprime (pierceLcm k - 1) (k + 2) ∧
    ∀ i ≤ k, pierceIter (pierceLcm k - 1) (k + 2) i = k + 2 - i ∧
             2 ≤ pierceIter (pierceLcm k - 1) (k + 2) i := by
  have hLpos : 0 < pierceLcm k := pierceLcm_pos k hk
  have hdvd_b : (k + 2) ∣ pierceLcm k := dvd_pierceLcm (by omega) le_rfl
  constructor
  · -- gcd(L - 1, k + 2) = 1 since (k + 2) ∣ L
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg1 : Nat.gcd (pierceLcm k - 1) (k + 2) ∣ pierceLcm k :=
      (Nat.gcd_dvd_right _ _).trans hdvd_b
    have hg2 : Nat.gcd (pierceLcm k - 1) (k + 2) ∣ pierceLcm k - 1 :=
      Nat.gcd_dvd_left _ _
    have hg_sub : Nat.gcd (pierceLcm k - 1) (k + 2) ∣ pierceLcm k - (pierceLcm k - 1) :=
      Nat.dvd_sub hg1 hg2
    have h1 : pierceLcm k - (pierceLcm k - 1) = 1 := by omega
    rw [h1] at hg_sub
    exact Nat.eq_one_of_dvd_one hg_sub
  · intro i hi
    induction i with
    | zero =>
      simp [pierceIter]
    | succ i ih =>
      obtain ⟨heq, _⟩ := ih (by omega)
      have hm3 : 3 ≤ k + 2 - i := by omega
      have hmk : k + 2 - i ≤ k + 2 := by omega
      have hdvd : (k + 2 - i) ∣ pierceLcm k := dvd_pierceLcm hm3 hmk
      obtain ⟨q, hq⟩ := hdvd
      have hqpos : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq
        omega
      have hsub : pierceLcm k - 1 = (k + 2 - i) * (q - 1) + (k + 2 - (i + 1)) := by
        have hmul : (k + 2 - i) * q = (k + 2 - i) * (q - 1) + (k + 2 - i) := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega]
          rw [mul_add, mul_one]
        omega
      have hmod : (pierceLcm k - 1) % (k + 2 - i) = k + 2 - (i + 1) := by
        rw [hsub, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [pierceIter, heq, hmod, true_and]
      omega

end ShortGCD.Moments
