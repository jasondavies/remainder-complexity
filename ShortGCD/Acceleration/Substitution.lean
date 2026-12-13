module

public import ShortGCD.Acceleration.Operands

@[expose] public section

/-! # Separating available expressions from additional remainder calls
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {C n N d j i t x y z a b q H : ℕ}
variable {u v : ℤ × ℤ}

variable {T : Finset ℕ} {f : Formula} {F P M : ℕ → Formula}

/-- A description of the initial values and their actual computations. -/
structure Available (e : ℕ → ℕ) (n d : ℕ) (T : Finset ℕ) (F : ℕ → Formula) : Prop where
  legal : ∀ x ∈ T, Formula.Legal e n d (F x)
  run : ∀ x ∈ T, (F x).run e = x

namespace Formula

theorem Legal.mono (h : Legal e n d f) (ht : d ≤ t) : Legal e n t f := by
  induction h generalizing t with
  | leaf h => exact .leaf h
  | rem _ _ hp ha hb =>
    cases t with
    | zero => omega
    | succ t => exact .rem (ha (by omega)) (hb (by omega)) hp

/-- Each leaf is labelled by the available value that it requests. -/
inductive Over (T : Finset ℕ) : ℕ → Formula → Prop
  | leaf {x t : ℕ} (h : x ∈ T) : Over T t (.leaf x)
  | rem {t : ℕ} {f g : Formula} (hf : Over T t f) (hg : Over T t g)
      (hp : 0 < g.run id) : Over T (t+1) (.rem f g)

def plug (F : ℕ → Formula) : Formula → Formula
  | .leaf x => F x
  | .rem f g => .rem (plug F f) (plug F g)

theorem Over.expand (h : Over T t f) (a : Available e n d T F) :
    Legal e n (d+t) (plug F f) ∧ (plug F f).run e = f.run id := by
  induction h with
  | leaf hx => exact ⟨(a.legal _ hx).mono (Nat.le_add_right ..),a.run _ hx⟩
  | @rem t f g _ _ hp hf hg =>
    obtain ⟨ha,he⟩ := hf
    obtain ⟨hb,hh⟩ := hg
    exact ⟨.rem ha hb (by rwa [hh]),by rw [plug,run,he,hh,run]⟩

theorem Over.bill (h : Over T t f) : f.gates+1 = f.leaves ∧ f.leaves ≤ 2^t := by
  induction h with
  | leaf h => exact ⟨rfl,Nat.one_le_pow _ _ (by decide)⟩
  | rem _ _ _ h₁ h₂ =>
    rw [gates,leaves,pow_succ]
    omega

theorem over_of_get (h : Get (· ∈ T) t x) : ∃ f : Formula, Over T t f ∧ f.run id = x := by
  induction h with
  | leaf h => exact ⟨.leaf _,.leaf h,rfl⟩
  | reduce _ _ h h₁ h₂ =>
    obtain ⟨f,hf,rfl⟩ := h₁
    obtain ⟨g,hg,rfl⟩ := h₂
    exact ⟨.rem f g,.rem hf hg h,rfl⟩

theorem choose_over {I : Finset ℕ} {v : ℕ → ℕ}
    (h : ∀ k ∈ I, Get (· ∈ T) t (v k)) :
    ∃ P : ℕ → Formula, ∀ k ∈ I, Over T t (P k) ∧ (P k).run id = v k := by
  have he (k : ℕ) : ∃ f : Formula, k ∈ I → Over T t f ∧ f.run id = v k := by
    by_cases hk : k ∈ I
    · obtain ⟨f,hf⟩ := over_of_get (h k hk)
      exact ⟨f,fun _ => hf⟩
    · exact ⟨.leaf 0,fun h => (hk h).elim⟩
  exact Classical.axiomOfChoice he

end Formula

def additional (H : ℕ) := (H+(H+1))*2^(H+5)

/-- Count only the new trees. Their expansions on the original Euclidean
pair record exactly which two rows are asserted to be independent. -/
def FromSet (e : ℕ → ℕ) (n d H : ℕ) (T : Finset ℕ) (F : ℕ → Formula) : Prop :=
  ∃ x y P M, 0 < y ∧ y < x ∧
    (∀ k ∈ Icc 1 H, Formula.Over T (H+5) (P k)) ∧
    (∀ k ∈ Icc 0 H, Formula.Over T (H+5) (M k)) ∧
    Recipe e n (d+(H+5)) H x y (Formula.plug F ∘ P) (Formula.plug F ∘ M) ∧
    total Formula.leaves H P M ≤ additional H ∧
    total Formula.gates H P M ≤ additional H

theorem new_bill (hp : ∀ k ∈ Icc 1 H, Formula.Over T (H+5) (P k))
    (hm : ∀ k ∈ Icc 0 H, Formula.Over T (H+5) (M k))
    {c : Formula → ℕ} (hc : ∀ f, Formula.Over T (H+5) f → c f ≤ 2^(H+5)) :
    total c H P M ≤ additional H := by
  have h₁ := sum_le_sum (s:=Icc 1 H) (fun i hi => hc (P i) (hp i hi))
  have h₂ := sum_le_sum (s:=Icc 0 H) (fun i hi => hc (M i) (hm i hi))
  apply (Nat.add_le_add h₁ h₂).trans
  simp [sum_const,Nat.card_Icc,additional,add_mul]

end ShortGCD.Acceleration.Formal
