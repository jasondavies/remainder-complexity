module

public import ShortGCD.Acceleration.Packet.Driver
public import ShortGCD.Acceleration.Packet.Attach

@[expose] public section

/-! # Single-exponential setup by remainders and zero tests

All the arithmetic on integers, including the construction of the
table, is now simulated on the original model. A unary counter
specifies the common running time.
-/

noncomputable section

namespace ShortGCD.Acceleration.Packet

open Deterministic Deterministic.Words
open scoped Classical

variable {X : Type} {A : Encoding X} {L : ℕ}

structure Result where
  quick : ℕ
  cells : SlotName → ℕ

namespace Result

def view : Encoding Result :=
  .mkPair (fun (i : Option SlotName) (v : Result) => match i with
    | none => (v.quick:ℝ)
    | some j => (v.cells j:ℝ)) (J:=Empty) Empty.elim

def stop (g : ℕ) : Result := ⟨g,fun _ => 0⟩
def start (u : Start) : Result := ⟨0,u.value⟩

theorem quick_read : Natural view quick := Datum.input none

theorem read (i : SlotName) : Natural view (fun v => v.cells i) := Datum.input (some i)

theorem maps {v : X → Result} (hq : Natural A (fun x => (v x).quick))
    (hc : ∀ i, Natural A (fun x => (v x).cells i)) : Maps A view v := by
  apply Maps.tuple _ (fun i => i.elim)
  rintro (_|i)
  · exact hq
  · exact hc i

def correct (r : Result) (p : Pair) (d t : ℕ) :=
  r.quick = p.gcd ∨
  ∃ u : Start, r = start u ∧ u.P.d = d ∧ u.P.n ≤ t ∧ u.x ≤ p.x ∧ u.x.gcd u.y = p.gcd

end Result

def extract (L : ℕ) (P : Package) (p : Pair) :=
  if p.first L = 0 then Result.stop p.gcd else Result.start (beginWords P (p.next L))

theorem end_maps {p : X → Pair} {P : X → Package}
    (hp : Visible L A p)
    (h : ∀ i : Binary.Port,
      Present L (A.pull (Subtype.val : Live L p → X)) (fun x => (p x.val).next L)
        (fun x => Binary.target (P x.val).toSpecs i)) :
    Maps A Result.view (fun x => extract L (P x) (p x)) := by
  apply hp.live.maps
  · have hs (i : SlotName) := installed (P:=fun x : Live L p => P x.val) h i
    have hh : Maps (A.pull (Subtype.val : Live L p → X)) Result.view
        (fun x => Result.start (beginWords (P x.val) ((p x.val).next L))) :=
      Result.maps (Natural.zero _) hs
    exact hh.congr fun x => by simp [extract,x.property.ne']
  · have hf (x : {x // ¬0 < (p x).first L}) : (p x.val).first L = 0 :=
      Nat.eq_zero_of_not_pos x.property
    have hg := (hp.pull (Maps.pull A Subtype.val)).answer hf
    have hh : Maps (A.restrict (fun x => ¬0 < (p x).first L)) Result.view
        (fun x => Result.stop (p x.val).gcd) :=
      Result.maps hg (fun _ => Natural.zero _)
    exact hh.congr fun x => by simp [extract,hf x]

def fuel (C d : ℕ) := 2^(C*(d+1))

def Prepares (L C : ℕ) :=
  ∀ {X : Type} {A : Encoding X} {p : X → Pair} {d : X → ℕ},
    Visible L A p → Count A d → Count A (fun x => fuel C (d x)) →
    (∀ x, 2^60 ≤ d x) →
    ∃ v : X → Result, Computed A (fun x => d x+fuel C (d x)) (Result.view.pull v) ∧
      ∀ x, (v x).correct (p x) (d x) (fuel C (d x))

/-- A single program starts from a fixed arithmetic progression and a
unary speed. Its output is a gcd or all the slots of a valid start for
the word engine, with the same gcd and no larger first coordinate. -/
theorem prepare : ∃ L C, 65 ≤ L ∧ Prepares L C := by
  obtain ⟨s,m,C,hm⟩ := Binary.machine
  obtain ⟨L,hL,hf,o,ho⟩ := Driver.compile m
  refine ⟨L,C,hL,?_⟩
  intro X A p d hp hd ht hh
  obtain ⟨u,hu,he⟩ := hf hp hd ht
  let P (x : X) : Package := ⟨s (d x),(hm (d x)).2.1 (hh x)⟩
  let r (x : X) := (u x).pair
  let E := (Bank.view L m.frame).pull u
  have hr : Visible L E r := (Bank.visible L m.frame).pull (.pull _ _)
  have hv (x : X) : m.read (u x).state = (Binary.outputs s).store (d x) := by
    rw [(he x).1]
    exact Driver.result m (hm (d x)).2.2.2
  have hyp (i : Binary.Port) :
      Present L (E.pull (Subtype.val : Live L r → X)) (fun x => (r x.val).next L)
        (fun x => Binary.target (P x.val).toSpecs i) := by
    let v : Live L r → Live L (Bank.pair (B:=m.frame)) := fun x => ⟨u x.val,x.property⟩
    let U := (Bank.view L m.frame).pull (Subtype.val : Live L (Bank.pair (B:=m.frame)) → Bank _)
    have h₁ := (o.read L ho i).pull (Maps.pull U v)
    exact h₁.congr fun x => congrFun (hv x.val) i
  refine ⟨_,hu.seq ((end_maps hr hyp).calculates _),fun x => ?_⟩
  dsimp only [extract]
  obtain ⟨_,hg,hx⟩ := he x
  split
  · exact Or.inl hg
  · exact Or.inr ⟨_,rfl,(hm (d x)).1,(hm (d x)).2.2.1,((r x).next_le L).trans hx,
      ((r x).next_gcd L).trans hg⟩

end ShortGCD.Acceleration.Packet
