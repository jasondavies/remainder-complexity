module

public import ShortGCD.Search.Batch.Correspondence

@[expose] public section

/-! # The expected and hard-budget optimization problems
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Batch

open Query Function

open MeasureTheory
open Tape

variable {w h n : ℕ} {p K : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {A : Ω → Policy w}

def succeeds (A : Ω → Policy w) (a b : ℕ) :=
  {x | ∃ c, Ends (A x) 0 (init a b) c (a.gcd b)}

def Correct (μ : Measure Ω) (h : ℕ) (p : ℝ) (A : Ω → Policy w) :=
  ∀ a b : ℕ, 0 < b → b < a → G a b ≤ h →
    MeasurableSet (succeeds A a b) ∧ p ≤ μ.real (succeeds A a b)

/-- An upper bound on the expected number of calls is the same
as a common bound on all truncated expectations. The success event
requires a genuine return, with no truncation. -/
def Average (w h : ℕ) (p K : ℝ) :=
  0 ≤ K ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (A : Ω → Policy w),
    IsProbabilityMeasure μ ∧ Measured A ∧ Correct μ h p A ∧
    ∀ a b : ℕ, 0 < b → b < a → G a b ≤ h → ∀ T : ℕ,
      (∫ x, ((trial (A x) T a b).1 : ℝ) ∂μ) ≤ K

/-- A hard budget requires a legal return on every tape, including
those of probability zero. -/
def Strict (w h : ℕ) (p : ℝ) (n : ℕ) :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (A : Ω → Policy w),
    IsProbabilityMeasure μ ∧ Measured A ∧ Correct μ h p A ∧
    ∀ a b : ℕ, 0 < b → b < a → G a b ≤ h → ∀ x, ∃ c z, Ends (A x) 0 (init a b) c z ∧ c ≤ n

def average (w h : ℕ) (p : ℝ) := sInf {K | Average w h p K}
def strict (w h : ℕ) (p : ℝ) := sInf {n | Strict w h p n}

lemma Correct.capped [IsProbabilityMeasure μ] (hr : Correct μ h p A) : meets A μ p 0 h 1 := by
  intro a b he
  refine (hr a b he.1 he.2.1 he.2.2.2.le).2.trans (measureReal_mono ?_)
  rintro x ⟨c,hc⟩
  change (trial (A x) (horizon w h) a b).2 = 1
  simp [trial,hc.observe_eq,he.2.2.1]

theorem Average.lower (ha : Average w h p K) (hw : w ≤ 1) (hh : 2 ≤ h) :
    p * price w h ≤ 2*K := by
  obtain ⟨_,Ω,s,μ,A,hμ,hm,hr,hk⟩ := ha
  obtain ⟨a,b,he,hg⟩ := random_lower A hm hw hh Nat.one_pos hr.capped
  exact hg.trans (mul_le_mul_of_nonneg_left (hk a b he.1 he.2.1 he.2.2.2.le _) (by norm_num))

theorem Strict.lower (ha : Strict w h p n) (hw : w ≤ 1) (hh : 2 ≤ h) (hp : 0 < p) :
    ↑(h-1:ℕ) + (w+1:ℝ) * (level h).card * p ≤ (n:ℝ)+w := by
  obtain ⟨Ω,s,μ,A,hμ,hm,hr,hk⟩ := ha
  apply hard_budget A hm hw hh Nat.one_pos hr.capped hp
  intro x a b he
  obtain ⟨c,z,hc,hl⟩ := hk a b he.1 he.2.1 he.2.2.2.le x
  simp only [trial,hc.observe_eq,zero_add]
  exact (min_le_left ..).trans hl

lemma measured [Countable Ω] [MeasurableSingletonClass Ω] (A : Ω → Policy w) : Measured A :=
  ⟨fun _ _ _ => measurable_of_countable _, fun _ _ _ => (Set.to_countable _).measurableSet⟩

end Batch

end ShortGCD.Search
