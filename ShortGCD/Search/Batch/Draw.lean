module

public import ShortGCD.Search.Tape.Experiment

@[expose] public section

/-! # Finite distributions on tapes
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Batch

open Query Function

open MeasureTheory

variable {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
  {s : Finset α} {f : α → ℝ}

/-- A finite distribution for choosing one deterministic procedure. -/
def draw (s : Finset α) (f : α → ℝ) : Measure α :=
  ∑ i ∈ s, ENNReal.ofReal (f i) • Measure.dirac i

lemma draw_prob (hf : ∀ i ∈ s, 0 ≤ f i) (he : ∑ i ∈ s, f i = 1) :
    IsProbabilityMeasure (draw s f) := by
  constructor
  rw [draw,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply,Set.indicator_of_mem (Set.mem_univ _),
    Pi.one_apply,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hf,he,ENNReal.ofReal_one]

lemma draw_sum (hf : ∀ i ∈ s, 0 ≤ f i) (r : α → ℝ) :
    (∫ i, r i ∂draw s f) = ∑ i ∈ s, f i*r i := by
  rw [draw,integral_finsetSum_measure]
  · apply sum_congr rfl
    intro i hi
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hf _ hi),smul_eq_mul]
  intro i _
  exact (integrable_dirac (enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top

lemma draw_event [Countable α] (hf : ∀ i ∈ s, 0 ≤ f i) (E : Set α) :
    (draw s f).real E = ∑ i ∈ s.filter (· ∈ E), f i := by
  rw [← integral_indicator_one (μ:=draw s f) (Set.to_countable E).measurableSet,draw_sum hf]
  simp [sum_filter,Set.indicator]

end Batch

end ShortGCD.Search
