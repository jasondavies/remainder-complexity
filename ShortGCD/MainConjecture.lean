module

public import ShortGCD.FixedLimit
public import ShortGCD.WordRate

@[expose] public section

/-! # A single finite nondeterministic algorithm with sublogarithmic cost

This addresses the Main Conjecture in the Introduction of Moschovakis,
*Abstract Recursion and Intrinsic Complexity*, with the nondeterministic
minimum-convergent-cost convention. It makes no claim about the
deterministic restriction. The algorithm is the finite source from
`TailSource` and its tail-recursive compilation from `TailRecursive`.
-/

noncomputable section

namespace ShortGCD.FixedRegister

open Filter TailRecursive Recursive

/-- One source, with the register count chosen before the rate. -/
theorem one_program :
    ∃ W : ℕ, (∀ a b c z, TailSource.Executes W a b c z → z = Nat.gcd a b) ∧
      (∀ a b, ∃ c, TailSource.Executes W a b c (Nat.gcd a b)) ∧
      Sublogarithmic W :=
  one_source_of_block Pulses.blocks

/-- Minimum number of remainder calls on any halting computation
of the compiled program. The nonemptiness proof is separate. -/
def calls (W a b : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ z, Machine.Steps (bodies W) (start W a b) c (halt W z)}

variable {W a b c z : ℕ}

theorem calls_le (h : TailSource.Executes W a b c z) : calls W a b ≤ c :=
  Nat.sInf_le ⟨z,(executes_iff_steps W a b c z).mp h⟩

theorem calls_attained (h : ∃ c, TailSource.Executes W a b c (Nat.gcd a b)) :
    Machine.Steps (bodies W) (start W a b) (calls W a b) (halt W (Nat.gcd a b)) := by
  obtain ⟨c,hc⟩ := h
  have hn : {k : ℕ | ∃ y, Machine.Steps (bodies W) (start W a b) k (halt W y)}.Nonempty :=
    ⟨c,_,(executes_iff_steps ..).mp hc⟩
  obtain ⟨y,hy⟩ : ∃ y, Machine.Steps (bodies W) (start W a b) (calls W a b) (halt W y) :=
    Nat.sInf_mem hn
  rwa [steps_correct hy] at hy

/-- The asymptotic estimate applies to the actual minimum in the
recursive machine. -/
theorem uniform (h : Sublogarithmic W) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, ∀ b : ℕ, 0 < b → b ≤ a →
      (calls W a b:ℝ) < ε*Real.logb 2 a := by
  filter_upwards [h ε he] with a ha
  intro b hb hl
  obtain ⟨c,hc,hl'⟩ := ha b hb hl
  exact lt_of_le_of_lt (Nat.cast_le.mpr (calls_le hc)) hl'

theorem finite_exceptions (h : Sublogarithmic W) {r : ℝ} (hr : 0 < r) :
    {p : ℕ × ℕ | p.1 > p.2 ∧ p.2 ≥ 1 ∧
      (calls W p.1 p.2:ℝ) ≥ r*Real.logb 2 p.1}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform h hr)
  refine (Finset.range N ×ˢ Finset.range N).finite_toSet.subset ?_
  rintro ⟨a,b⟩ ⟨hab,hb,hc⟩
  have ha : a < N := lt_of_not_ge (fun hh => hc.not_gt (hN a hh b hb hab.le))
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha,Finset.mem_range.mpr (hab.trans ha)⟩

/-- **Counterexample under minimum convergent cost.** A single finite
tail-recursive program. Every halting run is correct, the least cost is
attained on every input, and the proposed logarithmic lower bound has
only finitely many witnesses for every positive coefficient. -/
theorem counterexample :
    ∃ W : ℕ, (∀ f, (bodies W f).Finite) ∧ IsTailRecursive (bodies W) (head W) ∧
      (∀ a b c z, Machine.Steps (bodies W) (start W a b) c (halt W z) → z = Nat.gcd a b) ∧
      (∀ a b, Machine.Steps (bodies W) (start W a b) (calls W a b) (halt W (Nat.gcd a b))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℕ in atTop, ∀ b : ℕ, 0 < b → b ≤ a →
        (calls W a b:ℝ) < ε*Real.logb 2 a) ∧
      (∀ r : ℝ, 0 < r → {p : ℕ × ℕ | p.1 > p.2 ∧ p.2 ≥ 1 ∧
        (calls W p.1 p.2:ℝ) ≥ r*Real.logb 2 p.1}.Finite) := by
  obtain ⟨W,_,ht,h⟩ := one_program
  exact ⟨W,bodies_finite W,program_tailRecursive W,fun _ _ _ _ => steps_correct,
    fun a b => calls_attained (ht a b),fun _ hr => uniform h hr,
    fun _ hr => finite_exceptions h hr⟩

end ShortGCD.FixedRegister
