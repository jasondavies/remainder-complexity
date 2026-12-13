module

public import ShortGCD.Deterministic.Rate

@[expose] public section

/-! # The deterministic Main Conjecture

A single deterministic register program computes gcd with a uniform
sublogarithmic bound on the number of instructions. In particular,
it violates the proposed lower bound on remainder calls in
Moschovakis, *Abstract Recursion and Intrinsic Complexity*, p. 2.

The vocabulary is given in `RegisterProgram`. The `All` predicate
counts every instruction and rules out undefined operations and
divergence. The first two registers contain the operands. Their order
does not matter and the other registers can have arbitrary contents.
-/

noncomputable section

namespace ShortGCD.Deterministic

open Register Filter
open FixedRegister (reduced)

variable {k : ℕ} {P : Program k} {ε : ℝ}

namespace Efficient

theorem real (h : Efficient P) (he : 0 < ε) :
    ∃ C : ℕ, ∀ a b : ℕ, 0 < a → 0 < b →
      (time P a b:ℝ) ≤ ε*Real.logb 2 (reduced a b)+C := by
  obtain ⟨p,hp⟩ := exists_nat_gt (1/ε)
  have hε : 1 ≤ ε*p := by linarith [(div_lt_iff₀ he).mp hp]
  obtain ⟨C,hC⟩ := h.bound p
  refine ⟨C,?_⟩
  intro a b ha hb
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity)
    (show (2:ℝ)^(p*(time P a b-C)) ≤ reduced a b by exact_mod_cast hC a b ha hb)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one,Nat.cast_mul] at hlog
  have ht : (time P a b:ℝ) ≤ ↑(time P a b-C:ℕ)+(C:ℝ) := by
    exact_mod_cast (show time P a b ≤ time P a b-C+C by omega)
  apply ht.trans
  refine add_le_add ?_ le_rfl
  exact le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hε)
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog he.le)

/-- Uniform even when the other operand is larger. -/
theorem uniform (h : Efficient P) (he : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, ∀ b : ℕ, 0 < b →
      (time P a b:ℝ) < ε*Real.logb 2 a := by
  obtain ⟨C,hC⟩ := h.real (half_pos he)
  obtain ⟨K,hK⟩ := exists_nat_gt ((C:ℝ)/(ε/2))
  filter_upwards [eventually_ge_atTop (2^K : ℕ)] with a ha
  intro b hb
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hv : 0 < (reduced a b:ℝ) := by exact_mod_cast reduced_pos hp hb
  have hu : reduced a b ≤ a := (Nat.div_le_self _ _).trans (min_le_left _ _)
  have h₁ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hv (Nat.cast_le.mpr hu)
  have h₂ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity)
    (show (2:ℝ)^K ≤ a by exact_mod_cast ha)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at h₂
  have h₃ := (div_lt_iff₀ (half_pos he)).mp (hK.trans_le h₂)
  linarith [hC a b hp hb, mul_le_mul_of_nonneg_left h₁ (half_pos he).le]

theorem finite (h : Efficient P) (he : 0 < ε) :
    {x : ℕ × ℕ | x.1 > x.2 ∧ x.2 ≥ 1 ∧
      (time P x.1 x.2:ℝ) ≥ ε*Real.logb 2 x.1}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.uniform he)
  refine (Finset.range N ×ˢ Finset.range N).finite_toSet.subset ?_
  rintro ⟨a,b⟩ ⟨hab,hb,hc⟩
  have ha : a < N := lt_of_not_ge (fun hh => hc.not_gt (hN a hh b hb))
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha,Finset.mem_range.mpr (hab.trans ha)⟩

end Efficient

/-- **A deterministic counterexample.** One fixed finite program, with
all instructions charged, works for every logarithmic coefficient.
The set of exceptions is finite even when equality is counted. -/
theorem counterexample :
    ∃ k ≥ 2, ∃ P : Program k, P.Deterministic ∧
      (∀ a b (v : ℕ → ℕ), v 0 = a → v 1 = b →
        All P.line (Nat.gcd a b) (time P a b) (0,fun i => v i.val)) ∧
      (∀ a b, ∃ c, P.Returns (TailProgram.inputs k a b) c (Nat.gcd a b)) ∧
      (∀ a b c z, P.Returns (TailProgram.inputs k a b) c z →
        z = Nat.gcd a b ∧ c ≤ time P a b) ∧
      (∃ L : ℕ, ∀ a b, time P a b ≤ L*(TotalGuess.divisions (max a b) (min a b)+1)) ∧
      (∀ p : ℕ, ∃ C : ℕ, ∀ a b : ℕ, 0 < a → 0 < b →
        2^(p*(time P a b-C)) ≤ min a b / Nat.gcd a b) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ a b : ℕ, 0 < a → 0 < b →
        (time P a b:ℝ) ≤ ε*Real.logb 2 (reduced a b)+C) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℕ in atTop, ∀ b : ℕ, 0 < b →
        (time P a b:ℝ) < ε*Real.logb 2 a) ∧
      (∀ r : ℝ, 0 < r → {x : ℕ × ℕ | x.1 > x.2 ∧ x.2 ≥ 1 ∧
        (time P x.1 x.2:ℝ) ≥ r*Real.logb 2 x.1}.Finite) := by
  obtain ⟨k,hk,P,hP,h⟩ := program_exists
  exact ⟨k,hk,P,hP,h.total,fun a b => (h.total a b).standard.exists,
    fun a b _ _ => (h.total a b).standard.correct,h.linear,h.bound,
    fun _ he => h.real he,fun _ he => h.uniform he,fun _ he => h.finite he⟩

/-- Moschovakis's proposed lower bound restricted to deterministic
register programs. Correctness is required only on positive inputs.
The claimed large costs count remainder calls alone. -/
def MainConjecture :=
  ∀ k ≥ 2, ∀ P : Program k, P.Deterministic →
    (∀ a b, 0 < a → 0 < b →
      (∃ c, P.Returns (TailProgram.inputs k a b) c (Nat.gcd a b)) ∧
      ∀ c z, P.Returns (TailProgram.inputs k a b) c z → z = Nat.gcd a b) →
    ∃ r : ℝ, 0 < r ∧
      {x : ℕ × ℕ | x.1 > x.2 ∧ x.2 ≥ 1 ∧
        ∃ c, P.Returns (TailProgram.inputs k x.1 x.2) c (Nat.gcd x.1 x.2) ∧
          (c:ℝ) > r*Real.logb 2 x.1}.Infinite

theorem not_main_conjecture : ¬MainConjecture := by
  obtain ⟨k,hk,P,hP,_,ht,hc,_,_,_,_,hf⟩ := counterexample
  intro h
  obtain ⟨r,hr,hi⟩ := h k hk P hP
    (fun a b _ _ => ⟨ht a b,fun c z e => (hc a b c z e).1⟩)
  apply hi
  refine (hf r hr).subset ?_
  rintro ⟨a,b⟩ ⟨hab,hb,c,e,hc'⟩
  exact ⟨hab,hb,hc'.le.trans (Nat.cast_le.mpr (hc a b c _ e).2)⟩

end ShortGCD.Deterministic
