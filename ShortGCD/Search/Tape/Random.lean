module

public import ShortGCD.Search.Tape.Experiment

@[expose] public section

/-! # Randomized lower bounds on inputs of fixed generation cost and gcd
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Tape

open Query

open MeasureTheory

/-- At the deadline the run gets the true answer for free. This
relaxation also permits runs that never return in the original model. -/
def observe {w : ℕ} (P : Policy w) (g : ℕ) : ℕ → ℕ → Store → ℕ × ℕ
  | 0,n,_ => (n,g)
  | fuel+1,n,s =>
    match P.choose n s with
    | .give i => (n,s i)
    | .ask i j => observe P g fuel (n+1) (push s n i j)

variable {w h T g n i j : ℕ} {P : Policy w} {s : Store}

lemma observe_run (P : Policy w) (g m : ℕ) (hn : m+n = T) :
    Run P T (observe P g m n s).1 (observe P g m n s).2 n s := by
  induction m generalizing n s with
  | zero =>
    simp only [zero_add] at hn
    subst n
    exact .cut rfl
  | succ m ih =>
    rw [observe]
    cases he : P.choose n s with
    | give i => exact .give (by omega) he rfl rfl
    | ask i j => exact .ask (by omega) he (ih (by omega))

def trial (P : Policy w) (T a b : ℕ) :=
  observe P (Nat.gcd a b) T 0 (init a b)

variable {Ω : Type*} [MeasurableSpace Ω] (A : Ω → Policy w)

/-- Measurability of finite observations of the time and correctness.
We make no finiteness assumption on the program or the tape. -/
structure Measured : Prop where
  time : ∀ T a b, Measurable fun x => ((trial (A x) T a b).1:ℝ)
  event : ∀ T a b, MeasurableSet {x | (trial (A x) T a b).2 = Nat.gcd a b}

def onTables (hm : Measured A) (F : ∀ d, Chart T d g) (h : ℕ) : Experiment Ω w h F where
  policy := A
  time x i := (trial (A x) T ((F i).val 0) ((F i).val 1)).1
  answer x i := (trial (A x) T ((F i).val 0) ((F i).val 1)).2
  run x i _ := observe_run _ _ T (add_zero T)
  measured i _ := hm.time ..
  event i _ := by
    simpa only [(F i).gcd] using hm.event T ((F i).val 0) ((F i).val 1)

def promised (B h g a b : ℕ) :=
  B < b ∧ b < a ∧ Nat.gcd a b = g ∧ G a b = h

lemma tables (hh : 0 < h) (ht : h ≤ T) (hg : 0 < g) (B : ℕ) :
    ∃ F : ∀ d, Chart T d g, ∀ i ∈ level h, promised B h g ((F i).val 0) ((F i).val 1) := by
  choose F hF using fun d => chart T d B hg
  refine ⟨F,fun i hi => ⟨hF i,(F i).input_lt,(F i).gcd,?_⟩⟩
  obtain ⟨V,hv,he⟩ := mem_level.mp hi
  rw [exact_cost (F i) (level_gt hi hh) hv (by omega),he]
  omega

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ} {B u : ℕ}

/-- Grant every tape success once it has made the full number of
queries. Only the probability of a correct answer by this convention
on inputs of cost exactly h is used. -/
def meets (μ : Measure Ω) (p : ℝ) (B h g : ℕ) : Prop :=
  ∀ a b, promised B h g a b →
    p ≤ μ.real {x | (trial (A x) (horizon w h) a b).2 = g}

theorem random_lower (hm : Measured A) (hw : w ≤ 1) (hh : 2 ≤ h) (hg : 0 < g)
    (hp : meets A μ p B h g) :
    ∃ a b, promised B h g a b ∧
      p * price w h ≤ 2 * ∫ x, ((trial (A x) (horizon w h) a b).1 : ℝ) ∂μ := by
  obtain ⟨F,hF⟩ := tables (by omega : 0 < h) (horizon_le h w) hg B
  let E := onTables A hm F h
  have hr : E.reliable μ p := fun i hi => hp _ _ (hF i hi)
  obtain ⟨i,hi,he⟩ := E.expected hh hw le_rfl hr
  exact ⟨_,_,hF i hi,he⟩

theorem hard_budget (hm : Measured A) (hw : w ≤ 1) (hh : 2 ≤ h) (hg : 0 < g)
    (hp : meets A μ p B h g) (hp' : 0 < p)
    (hb : ∀ x a b, promised B h g a b → (trial (A x) (horizon w h) a b).1 ≤ u) :
    ↑(h-1:ℕ) + (w+1:ℝ) * (level h).card * p ≤ (u:ℝ) + w := by
  obtain ⟨F,hF⟩ := tables (by omega : 0 < h) (horizon_le h w) hg B
  let E := onTables A hm F h
  have hr : E.reliable μ p := fun i hi => hp _ _ (hF i hi)
  exact E.budget hh hw le_rfl hr hp' (fun x i hi => hb x _ _ (hF i hi))

theorem certain (P : Policy w) (hw : w ≤ 1) (hh : 0 < h) (hg : 0 < g)
    (hb : ∀ a b, promised B h g a b →
      (trial P (horizon w h) a b).2 = g ∧ (trial P (horizon w h) a b).1 ≤ u) :
    horizon w h ≤ u+w := by
  obtain ⟨F,hF⟩ := tables hh (horizon_le h w) hg B
  let z (i) := trial P (horizon w h) ((F i).val 0) ((F i).val 1)
  have hr : Costs P h F (fun i => (z i).1) (fun i => (z i).2) :=
    fun i _ => observe_run _ _ _ (add_zero _)
  exact hr.all hh hw le_rfl (fun i hi => (hb _ _ (hF i hi)).1)
    (fun i hi => (hb _ _ (hF i hi)).2)

end Tape

end ShortGCD.Search
