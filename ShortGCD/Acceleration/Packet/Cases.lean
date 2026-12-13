module

public import ShortGCD.Deterministic.Expr

@[expose] public section

/-! # Finite choices inside a circuit

Tests for membership in a finite cover suffice to combine circuits
proved correct on the individual pieces. Pieces may overlap.
-/

noncomputable section

namespace ShortGCD.Acceleration.Packet

open Deterministic
open scoped Classical

variable {I X : Type} [Finite I] {A : Encoding X}

theorem read_cover {k : Kind} {p : I → X → Prop} {f : X → Val k}
    (ht : ∀ i, Test A (p i)) (hall : ∀ a, ∃ i, p i a)
    (h : ∀ i, Read (A.restrict (p i)) (fun a => f a.val)) : Read A f := by
  let _ := Fintype.ofFinite I
  have extend (s : Finset I) :
      ∃ g, Read (k:=k) A g ∧ ∀ a, (∃ i ∈ s, p i a) → g a = f a := by
    induction s using Finset.induction_on with
    | empty =>
      cases k
      · exact ⟨_,Datum.zero A,by simp⟩
      · exact ⟨_,Count.const A 0,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨g,hg,he⟩ := ih
      obtain ⟨e,he'⟩ := h i
      have hr : Read (k:=k) A (fun a => e.eval (A.store a)) := ⟨e,fun _ => rfl⟩
      refine ⟨_,(ht i).choose hr hg,fun a ha => ?_⟩
      split
      · exact he' ⟨a,by assumption⟩
      · apply he
        obtain ⟨j,hj,hp⟩ := ha
        rcases Finset.mem_insert.mp hj with rfl|hj
        · contradiction
        · exact ⟨j,hj,hp⟩
  obtain ⟨_,hg,he⟩ := extend Finset.univ
  exact hg.congr fun a => he a (by simpa using hall a)

theorem natural_cover {p : I → X → Prop} {f : X → ℕ}
    (ht : ∀ i, Test A (p i)) (hall : ∀ a, ∃ i, p i a)
    (h : ∀ i, Natural (A.restrict (p i)) (fun a => f a.val)) : Natural A f :=
  read_cover ht hall h

theorem all_tests {p : I → X → Prop} (h : ∀ i, Test A (p i)) :
    Test A (fun a => ∀ i, p i a) := by
  let _ := Fintype.ofFinite I
  have check (s : Finset I) : Test A (fun a => ∀ i ∈ s, p i a) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,Count.const _ 0,by simp⟩
    | insert i s _ ih => exact ((h i).and ih).congr fun a => by simp
  exact (check Finset.univ).congr fun a => by simp

theorem test_pattern {p : X → I → Prop} (h : ∀ i, Test A (fun a => p a i)) (b : I → Prop) :
    Test A (fun a => p a = b) := by
  apply Test.congr (p:=fun a => ∀ i, p a i ↔ b i) _ (fun a => by simp [funext_iff])
  apply all_tests (p:=fun i a => p a i ↔ b i)
  intro i
  by_cases hb : b i
  · exact (h i).congr fun _ => by simp [hb]
  · exact (h i).not.congr fun _ => by simp [hb]

theorem determined {p : X → I → Prop} (h : ∀ i, Test A (fun a => p a i))
    (q : (I → Prop) → Prop) : Test A (fun a => q (p a)) := by
  apply Test.of_count
  refine read_cover (p:=fun b a => p a = b) (test_pattern h) (fun a => ⟨_,rfl⟩) ?_
  intro b
  exact (Count.const _ (if q b then 0 else 1)).congr fun a => by simp [a.property]

end ShortGCD.Acceleration.Packet
