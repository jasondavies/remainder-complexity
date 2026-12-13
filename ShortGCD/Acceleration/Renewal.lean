module

public import ShortGCD.Acceleration.Packet.Driver

@[expose] public section

/-! # Uniform contraction with simultaneous scaled outputs
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset Deterministic
open scoped Classical


open Packet

variable {X : Type} {A : Encoding X} {L : ℕ} {p : X → Pair}

/-- The choice of the two determinant-one rows depends only on the
unscaled list. All scaled copies, even if they have different factors
at each input, use this same next pair. -/
theorem renewal (hL : 0 < L) (h : Visible L A p) :
    Test A (fun x => (p x).first L = 0) ∧
    Natural (A.restrict fun x => (p x).first L = 0) (fun x => (p x.val).gcd) ∧
    (∀ x, ((p x).next L).gcd = (p x).gcd) ∧
    (∀ x : Live L p, cut L * ((p x.val).next L).x ≤ (p x.val).x) ∧
    Expanded L (A.pull (Subtype.val : Live L p → X)) (fun x => (p x.val).next L)
      (fun _ => 1) ∧
    ∀ a : X → ℕ, (∀ x, 0 < a x) → Present L A p a →
      Expanded L (A.pull (Subtype.val : Live L p → X)) (fun x => (p x.val).next L)
        (fun x => a x.val) := by
  refine ⟨h.done,?_,fun x => (p x).next_gcd L,?_,?_,?_⟩
  · exact (h.pull (Maps.pull A Subtype.val)).answer fun x => x.property
  · intro x
    rw [Pair.next,dite_eq_left x.property]
    exact (p x.val).good L
  · exact h.expand hL (fun _ => Nat.one_pos) (h.seal h.present)
  · exact fun _ ha hm => h.expand hL ha (h.seal hm)

variable {T : Binary.Shape}

/-- The final encoding allows a finite remainder circuit to stop with
the gcd or to read every output as a multiplier of one common new list.
All tests and reads are from the computed encoding. -/
def Supplies (L : ℕ) (E : Encoding X) (p r : X → Pair) (v : X → Binary.Env T) :=
  Test E (fun x => (r x).first L = 0) ∧
  Natural (E.restrict fun x => (r x).first L = 0) (fun x => (p x.val).gcd) ∧
  (∀ x, ((r x).next L).gcd = (p x).gcd ∧ ((r x).next L).x ≤ (p x).x) ∧
  Visible L E (fun x => (r x).next L) ∧
  ∀ i : T.slot, Present L (E.pull (Subtype.val : Live L r → X))
    (fun x => (r x.val).next L) (fun x => v x.val i)

theorem simulate_routine (m : Binary.Routine InputShape T) :
    ∃ L, 65 ≤ L ∧
      ∀ {X : Type} {A : Encoding X} {p : X → Pair} {d t : X → ℕ},
      Visible L A p → Count A d → Count A t →
      ∃ (E : Encoding X) (r : X → Pair), Computed A (fun x => d x+t x) E ∧
        Supplies L E p r (fun x => m.read ((Driver.tick m)^[t x] (Driver.boot m (d x)))) := by
  obtain ⟨L,hL,hf,o,ho⟩ := Driver.compile m
  refine ⟨L,hL,?_⟩
  intro X A p d t hp hd ht
  obtain ⟨u,hu,he⟩ := hf hp hd ht
  let E := (Bank.view L m.frame).pull u
  let r (x : X) := (u x).pair
  have hr : Visible L E r := (Bank.visible L m.frame).pull (.pull _ _)
  have hL' : 0 < L := by omega
  obtain ⟨hdone,hg,hnext,_⟩ := renewal hL' hr
  refine ⟨E,r,hu,hdone,?_,?_,hr.advance hL',?_⟩
  · exact hg.congr fun x => congrArg Nat.cast (he x.val).2.1
  · intro x
    exact ⟨(hnext x).trans (he x).2.1,((r x).next_le L).trans (he x).2.2⟩
  · intro i
    let v : Live L r → Live L (Bank.pair (B:=m.frame)) := fun x => ⟨u x.val,x.property⟩
    let U := (Bank.view L m.frame).pull (Subtype.val : Live L (Bank.pair (B:=m.frame)) → Bank _)
    have h₁ := (o.read L ho i).pull (Maps.pull U v)
    exact h₁.congr fun x => congrFun (congrArg m.read (he x.val).1) i

end ShortGCD.Acceleration.Formal
