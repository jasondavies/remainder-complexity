module

public import ShortGCD.Search.Tape.Price

@[expose] public section

/-! # Expected cost on a common measurable tape space
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Tape

open Query

open MeasureTheory

variable {w h T g u : ℕ} {F : ∀ d, Chart T d g}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ}

lemma Run.cap {P : Policy w} {t v n : ℕ} {s : Store} (r : Run P T t v n s) : t ≤ T := by
  induction r with
  | cut e => exact e.symm.le
  | give h _ e => omega
  | ask _ _ _ ih => exact ih

/-- Only the output events and the costs seen on the hard family
need be measurable. No countability assumption on the tapes is used. -/
structure Experiment (Ω : Type*) [MeasurableSpace Ω] (w h : ℕ)
    (F : ∀ d, Chart T d g) where
  policy : Ω → Policy w
  time : Ω → ℕ → ℕ
  answer : Ω → ℕ → ℕ
  run : ∀ x, Costs (policy x) h F (time x) (answer x)
  measured : ∀ i ∈ level h, Measurable fun x => (time x i : ℝ)
  event : ∀ i ∈ level h, MeasurableSet {x | answer x i = g}

namespace Experiment

variable (E : Experiment Ω w h F)

def solved (x : Ω) : ℝ := (hits h g (E.answer x)).card

def allTime (x : Ω) : ℝ := ∑ i ∈ level h, (E.time x i : ℝ)

def reliable (μ : Measure Ω) (p : ℝ) := ∀ i ∈ level h, p ≤ μ.real {x | E.answer x i = g}

def success (i : ℕ) : Ω → ℝ := {x | E.answer x i = g}.indicator 1

lemma decompose (x : Ω) : E.solved x = ∑ i ∈ level h, E.success i x := by
  simp only [solved,success,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply,success_sum]

variable [IsProbabilityMeasure μ]

lemma bounded (i : ℕ) (hi : i ∈ level h) :
    Integrable (fun x => (E.time x i : ℝ)) μ := by
  apply Integrable.of_bound (E.measured i hi).aestronglyMeasurable (T:ℝ)
  refine Filter.Eventually.of_forall ?_
  intro x
  simpa using (show (E.time x i:ℝ) ≤ (T:ℝ) by exact_mod_cast (E.run x i hi).cap)

lemma time_integrable : Integrable E.allTime μ :=
  integrable_finsetSum _ (f:=fun i x => (E.time x i : ℝ)) fun i hi => E.bounded i hi

lemma event_integrable (i : ℕ) (hi : i ∈ level h) :
    Integrable (E.success i) μ :=
  (integrable_const (1:ℝ)).indicator (E.event i hi)

lemma solved_integrable : Integrable E.solved μ := by
  rw [show E.solved = _ from funext E.decompose]
  exact integrable_finsetSum _ fun i hi => E.event_integrable i hi

lemma mean_solved (hp : E.reliable μ p) :
    (level h).card * p ≤ ∫ x, E.solved x ∂μ := by
  simp only [E.decompose]
  rw [integral_finsetSum _ E.event_integrable]
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => (hp i hi).trans_eq (integral_indicator_one (E.event i hi)).symm

theorem expected (hh : 2 ≤ h) (hw : w ≤ 1) (ht : horizon w h ≤ T)
    (hp : E.reliable μ p) :
    ∃ i ∈ level h, p * price w h ≤ 2 * ∫ x, (E.time x i : ℝ) ∂μ := by
  have hs : (∫ x, E.solved x * price w h ∂μ) ≤ ∫ x, 2 * E.allTime x ∂μ :=
    integral_mono (E.solved_integrable.mul_const _) (E.time_integrable.const_mul _)
      fun x => (E.run x).expected hh hw ht
  rw [integral_mul_const,integral_const_mul] at hs
  have he := (mul_le_mul_of_nonneg_right (E.mean_solved hp) (price_pos hh hw).le).trans hs
  unfold allTime at he
  rw [integral_finsetSum _ (f:=fun i x => (E.time x i:ℝ)) E.bounded,
    mul_sum,mul_assoc,← nsmul_eq_mul,← sum_const] at he
  by_contra! hb
  exact he.not_gt (sum_lt_sum_of_nonempty (card_pos.mp (positive h)) hb)

theorem budget (hh : 2 ≤ h) (hw : w ≤ 1) (ht : horizon w h ≤ T)
    (hp : E.reliable μ p) (hp' : 0 < p)
    (hu : ∀ x, ∀ i ∈ level h, E.time x i ≤ u) :
    ↑(h-1:ℕ) + (w+1:ℝ) * (level h).card * p ≤ (u:ℝ) + w := by
  have hm := E.mean_solved hp
  have ha : h-1 ≤ u+w := by
    by_contra! he
    have hs (x) : E.solved x = 0 := by
      have hd : hits h g (E.answer x) = ∅ := by
        by_contra h0
        have := (E.run x).budget (by omega) hw ht (nonempty_iff_ne_empty.mpr h0) (hu x)
        unfold gate at this
        omega
      simp [solved,hd]
    simp only [hs,integral_zero] at hm
    exact hm.not_gt (mul_pos (by exact_mod_cast positive h) hp')
  have hs : (∫ x, (↑(h-1:ℕ) + (w+1:ℝ)*E.solved x) ∂μ) ≤ ∫ _ : Ω, (u:ℝ) + w ∂μ :=
    integral_mono ((integrable_const _).add (E.solved_integrable.const_mul _))
      (integrable_const _) fun x => (E.run x).limit (by omega) hw ht (hu x) ha
  rw [integral_add (integrable_const _) (E.solved_integrable.const_mul _),
    integral_const,integral_const_mul,integral_const] at hs
  simp only [probReal_univ,one_smul] at hs
  rw [mul_assoc]
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hm (by positivity)) _) hs

end Experiment

end Tape

end ShortGCD.Search
