module

public import ShortGCD.MainConjecture

@[expose] public section

/-! # A bound in terms of the smaller reduced input

Here the rate estimate is exponential and entirely in natural numbers.
It applies to the same program at all rates. In particular one can let
either input or their common factor grow without affecting the estimate
if the smaller reduced input stays bounded.
-/

noncomputable section

namespace ShortGCD.FixedRegister

open TailRecursive Recursive Filter

set_option exponentiation.threshold 512

/-- Real paths, with space for initialization and the rational neighborhoods. -/
def pathWidth : ℕ := 22+2+Pulses.fullWidth+3

/-- The main loop also keeps two copies of the original inputs.
The verifier has two separate input registers. -/
def workRegisters : ℕ := pathWidth+2

theorem width_ge : 3 ≤ pathWidth := by unfold pathWidth; omega

theorem width_bound : 2+workRegisters ≤ 2^454 := by decide

theorem pair_rates (p : ℕ) : ∃ R, 0 < R ∧ PairEfficient pathWidth p R := by
  apply compactness width_ge
  intro t ht hi
  unfold pathWidth
  rcases initialization t ht hi with h|h
  · exact (h p).width (by omega)
  · exact (h.efficient ht.2.le (Pulses.blocks p)).width (by omega)

def reduced (a b : ℕ) := min a b / Nat.gcd a b

def ReducedBound (W : ℕ) : Prop :=
  ∀ p : ℕ, ∃ C : ℕ, ∀ a b : ℕ, 0 < a → 0 < b →
    2^(p*(calls W a b-C)) ≤ reduced a b

theorem bound_of_pairs {w : ℕ} (hw : 3 ≤ w)
    (h : ∀ p : ℕ, ∃ R, 0 < R ∧ PairEfficient w p R) : ReducedBound (w+2) := by
  intro p
  obtain ⟨R,hR,hp⟩ := h p
  refine ⟨2*R^2+2,?_⟩
  intro a b ha hb
  obtain ⟨k,c,hc,hs,hk⟩ := executes_bound hw hR hp ha hb
  have h₁ := calls_le hc
  exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left p (by omega))).trans hk

theorem ReducedBound.real {W : ℕ} (h : ReducedBound W) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℕ, ∀ a b : ℕ, 0 < a → 0 < b →
      (calls W a b:ℝ) ≤ ε*Real.logb 2 (reduced a b)+C := by
  obtain ⟨p,hp⟩ := exists_nat_gt (1/ε)
  have hε : 1 ≤ ε*p := by linarith [(div_lt_iff₀ he).mp hp]
  obtain ⟨C,hC⟩ := h p
  refine ⟨C,?_⟩
  intro a b ha hb
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity)
    (show (2:ℝ)^(p*(calls W a b-C)) ≤ reduced a b by exact_mod_cast hC a b ha hb)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one,Nat.cast_mul] at hlog
  have ht : (calls W a b:ℝ) ≤ ↑(calls W a b-C:ℕ)+(C:ℝ) := by
    exact_mod_cast (show calls W a b ≤ calls W a b-C+C by omega)
  apply ht.trans
  refine add_le_add ?_ le_rfl
  exact le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hε)
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog he.le)


/-- Uniform transfer from real paths. There are five extra work registers
and two for verification. The rate does not affect this width. -/
theorem transfer {w : ℕ}
    (h : ∀ t : ℝ, t ∈ Set.Ioo (0:ℝ) 1 → Irrational t → UnboundedRate w t) :
    let W := w+3+2
    2+W = w+7 ∧
    (∀ a b c z, TailSource.Executes W a b c z → z = Nat.gcd a b) ∧
    (∀ a b, TailSource.Executes W a b (calls W a b) (Nat.gcd a b)) ∧
    ReducedBound W ∧ Sublogarithmic W := by
  refine ⟨by omega,fun _ _ _ _ => TailSource.executes_correct,?_,?_,sublogarithmic_of_reals h⟩
  · exact fun a b => (executes_iff_steps ..).mpr
      (calls_attained (TailSource.executes_total (by omega) a b))
  · refine bound_of_pairs (by omega) ?_
    intro p
    exact compactness (by omega) p (fun t ht hi => (h t ht hi p).width (by omega))

/-- A numerical bound on register count and a scale-invariant bound
on cost. In both estimates W is independent of the rate. -/
theorem reduced_counterexample :
    ∃ W : ℕ, 2 ≤ W ∧ 2+W ≤ 2^454 ∧
      (∀ a b c z, TailSource.Executes W a b c z → z = Nat.gcd a b) ∧
      (∀ a b, TailSource.Executes W a b (calls W a b) (Nat.gcd a b)) ∧
      ReducedBound W ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ a b : ℕ, 0 < a → 0 < b →
        (calls W a b:ℝ) ≤ ε*Real.logb 2 (reduced a b)+C) ∧
      Sublogarithmic W := by
  have hr := bound_of_pairs width_ge pair_rates
  refine ⟨workRegisters,by unfold workRegisters; omega,width_bound,
    fun _ _ _ _ => TailSource.executes_correct,?_,hr,fun _ he => hr.real he,
    sublogarithmic_of_pairs width_ge pair_rates⟩
  exact fun a b => (executes_iff_steps ..).mpr
    (calls_attained (TailSource.executes_total (by unfold workRegisters; omega) a b))

/-- An explicit witness for the counterexample, on the recursive machine.
The bound on both stacks applies even to prefixes of nonterminating runs. -/
theorem fixed_algorithm :
    let W := workRegisters
    2+W ≤ 2^454 ∧ (∀ f, (bodies W f).Finite) ∧ IsTailRecursive (bodies W) (head W) ∧
      (∀ a b k t, Machine.Steps (bodies W) (start W a b) k t →
        t.control.length+t.values.length ≤ 2*W+8) ∧
      (∀ a b c z, Machine.Steps (bodies W) (start W a b) c (halt W z) →
        z = Nat.gcd a b ∧ calls W a b ≤ c) ∧
      (∀ a b, Machine.Steps (bodies W) (start W a b) (calls W a b) (halt W (Nat.gcd a b))) ∧
      ReducedBound W ∧
      (∀ r : ℝ, 0 < r → {p : ℕ × ℕ | p.1 > p.2 ∧ p.2 ≥ 1 ∧
        (calls W p.1 p.2:ℝ) ≥ r*Real.logb 2 p.1}.Finite) := by
  have hw : 2 ≤ workRegisters := by unfold workRegisters; omega
  exact ⟨width_bound, bodies_finite _, program_tailRecursive _, fun _ _ _ _ => stacks_bounded,
    fun _ _ _ _ h => ⟨steps_correct h,calls_le ((executes_iff_steps ..).mpr h)⟩,
    fun a b => calls_attained (TailSource.executes_total hw a b), bound_of_pairs width_ge pair_rates,
    fun _ hr => finite_exceptions (sublogarithmic_of_pairs width_ge pair_rates) hr⟩

end ShortGCD.FixedRegister
