module

public import ShortGCD.Acceleration.Packet.Attach

@[expose] public section

/-! # Computing a fixed family of linear combinations of all initial coefficients
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset Deterministic
open scoped Classical

open Binary Deterministic.Words

variable {ι : Type} [Finite ι]

/-- Entries may repeat, and the empty linear combination is zero. -/
def linear (s : Specs) (c : List (ℕ × Port)) : ℕ :=
  (c.map fun p => p.1 * target s p.2).sum

theorem linear_form {s : ℕ → Specs} (h : Metadata speed s) (c : List (ℕ × Port)) :
    Word speed (fun d => linear (s d) c) := by
  induction c with
  | nil => exact Word.const _ 0
  | cons a c ih =>
    simp only [linear,List.map_cons,List.sum_cons]
    exact ((h.target_word a.2).times a.1).add ih

theorem initial_value (u : Start) (i : SlotName) :
    u.value i = target u.P.toSpecs (.inl i)*u.x + if i = centerSlot then u.y else 0 := by
  rcases i with a|b|(_|_) <;> simp [Start.value,centerSlot,target,Specs.initial]

def extended (s : ℕ → Specs) (c : ι → List (ℕ × Port)) :=
  Binary.Encoding.tuple (fun i : Port ⊕ ι => fun d =>
    Sum.elim (target (s d)) (fun r => linear (s d) (c r)) i)

theorem parameters (c : ι → List (ℕ × Port)) :
    ∃ (s : ℕ → Specs) (m : Binary.Routine speed.input.shape (extended s c).shape) (C : ℕ),
      ∀ d, (s d).d = d ∧ (2^60 ≤ d → (s d).Valid) ∧ (s d).n ≤ 2^(C*(d+1)) ∧
      m.Runs (speed.input.store d) (2^(C*(d+1))) ((extended s c).store d) := by
  obtain ⟨s,hs,he⟩ := setup
  have ho : Fast speed (extended s c) := by
    unfold extended
    apply Fast.tuple
    rintro (i|i)
    · exact (hs.target_word i).runs
    exact (linear_form hs (c i)).runs
  obtain ⟨m,t,ht,hm⟩ := ho
  obtain ⟨C,hC⟩ := ht.add hs.n.bound
  refine ⟨s,m,C,fun d => ⟨(he d).1,(he d).2,?_,(hm d).mono ?_⟩⟩
  · exact (Nat.le_add_left ..).trans (hC d)
  · exact (Nat.le_add_right ..).trans (hC d)

end ShortGCD.Acceleration.Formal
