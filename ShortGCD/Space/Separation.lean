module

public import ShortGCD.Space.Iteration

@[expose] public section

/-! # Recursion exceeds tail recursion in the pointed Euclidean structure

A single binary function works for all bounds on the parameter values
and all finite iterations of explicit terms, even with order. A second
witness always selects one of its inputs. The Boolean test making this
selection already separates recursion from iteration.
-/

namespace ShortGCD.Space

variable {a b c d k B n A : ℕ}

/-- The characteristic function of the separating test. -/
def indicator (a b : ℕ) : ℕ := if bit a b then 1 else 0

/-- On arbitrarily large ordered coprime inputs the proposed algorithm
fails to return the correct value. -/
def Hard (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ {B n}, ∀ p : Iteration B n, ∀ A : ℕ,
    ∃ a b : ℕ, b < a ∧ A < b ∧ Nat.Coprime a b ∧ ¬p.Returns a b (f a b)

theorem Hard.not_tail {f : ℕ → ℕ → ℕ} (hf : Hard f) : ¬Tail f := by
  rintro ⟨_,_,p,hp⟩
  obtain ⟨a,b,_,_,_,h⟩ := hf p 0
  exact h (hp a b)

theorem hard : Hard separate := by
  intro B n p A
  obtain ⟨a,b,hab,hb,hc,hu⟩ := inaccessible p.width B A
  refine ⟨a,b,hab,hb,hc,fun he => ?_⟩
  have h := (he.transport (Agreement.refl B p.width a b) le_rfl).1
  exact hu _ h (Finset.mem_singleton_self _)

lemma hard_of_disagree {f : ℕ → ℕ → ℕ}
    (hf : ∀ {B k a b c d}, ∀ R : Agreement B k a b c d,
      b < a → bit a b = false → bit c d = true → ¬R.rel (f a b) (f c d)) :
    Hard f := by
  intro B n p A
  obtain ⟨a,b,c,d,hb,hab,hd,hcd,hc,he,⟨R⟩,hu,hv⟩ :=
    twins (B+A) (Nat.zero_lt_two.trans_le p.two)
  let S := R.restrict (Nat.le_add_right B A)
  by_cases ht : p.Returns a b (f a b)
  · obtain ⟨_,_,hx,hr⟩ := ht.transport S le_rfl
    refine ⟨c,d,hcd,by omega,he,fun hy => ?_⟩
    exact hf S hab hu hv ((hx.unique hy) ▸ hr)
  exact ⟨a,b,hab,by omega,hc,ht⟩

theorem hard_indicator : Hard indicator := by
  apply hard_of_disagree
  intro B k a b c d R _ ha hc
  simp only [indicator,ha,hc,Bool.false_eq_true,ite_false,ite_true]
  intro h
  exact Nat.one_ne_zero ((R.zero h).mp rfl)

theorem hard_pick : Hard pick := by
  apply hard_of_disagree
  intro B k a b c d R hl ha hc
  simp only [pick,ha,hc,Bool.false_eq_true,ite_false,ite_true]
  intro h
  exact hl.ne ((R.eq h R.first).mpr rfl)

namespace Program

/-- Composing the binary function with a guarded remainder and a zero
test yields the Boolean answer. -/
def probe : Term 2 := safe (.var 0) head

def chooseInput : Term 2 := .iteZero probe (.var 0) (.var 1)

lemma probe_total (a b : ℕ) : Returns ![a,b] probe (a % separate a b) :=
  mod (read _ 0) (total a b)

theorem pick_total (a b : ℕ) : Returns ![a,b] chooseInput (pick a b) := by
  have ht := probe_total a b
  rcases (a % separate a b).eq_zero_or_pos with he|he
  · rw [pick,bit,ite_eq_left (decide_eq_true he)]
    exact yes ht he (read _ 0)
  rw [pick,bit,ite_eq_right (by simpa using he.ne')]
  exact no ht he (read _ 1)

end Program

/-- One deterministic recursive equation, with four arguments.
The language on this side has no constants and only a zero test. -/
def Single (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ body : Program.Term 4, ∃ head : Program.Term 2, ∀ a b z : ℕ,
    (∃ t, Recursive.Eval (fun _ => {body}) ![a,b] head t z) ↔ z = f a b

theorem single_of_total {f : ℕ → ℕ → ℕ} (e : Program.Term 2)
    (h : ∀ a b, Program.Returns ![a,b] e (f a b)) : Single f := by
  refine ⟨Program.body,e,fun a b z => ⟨fun he => Program.Returns.unique he (h a b),?_⟩⟩
  rintro rfl
  exact h a b

/-- Negative answer to Moschovakis, Problem x2G.6. -/
theorem separation : Single separate ∧ ¬Tail separate :=
  ⟨single_of_total Program.head Program.total,hard.not_tail⟩

/-- The same conclusion holds for a function always returning an input. -/
theorem selection : Single pick ∧ (∀ a b, pick a b = a ∨ pick a b = b) ∧ ¬Tail pick :=
  ⟨single_of_total Program.chooseInput Program.pick_total,pick_inputs,hard_pick.not_tail⟩

/-- A zero test on the result of a single recursive program separates
Boolean computation as well. Output is coded by 1 for true and 0 for false. -/
theorem boolean :
    (∃ e : Program.Term 2, ∀ a b, ∃ x, Program.Returns ![a,b] e x ∧ bit a b = decide (x=0)) ∧
    ¬Tail indicator :=
  ⟨⟨Program.probe,fun a b => ⟨_,Program.probe_total a b,rfl⟩⟩,hard_indicator.not_tail⟩

end ShortGCD.Space
