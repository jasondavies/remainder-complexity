module

public import ShortGCD.Acceleration.Local.Trees
public import ShortGCD.Deterministic.Guard
public import ShortGCD.Acceleration.Packet.Prepare

@[expose] public section

/-! # Extending a local computation to arbitrary inputs

A computation on the promised inputs has a single exponential
deadline. Stop its simulation at this deadline on every input.
The tentative contents are still natural numbers since all data
registers start with natural numbers and the instructions preserve
this condition. The floor function below records that fact in the
semantics and requires no instruction.
-/

noncomputable section

namespace ShortGCD.Acceleration.Local

open Deterministic Deterministic.Words
open Packet (Result)
open scoped Classical

variable {X : Type}

def context (w : X → Level) : Domain X := ⟨Level.input.pull w,fun x => (w x).r⟩

theorem access (w : X → Level) : Access (context w) w :=
  Access.read_input.pull (u:=w) ⟨Maps.pull _ _,fun _ => rfl⟩

namespace Timeout

theorem integral (w : Level) : Multiples 1 (Level.input.store w) := by
  intro i
  rcases i with (i|i)|i|i
  · exact ⟨w.a,one_dvd _,rfl⟩
  · exact ⟨w.b,one_dvd _,rfl⟩
  · exact ⟨w.z,one_dvd _,rfl⟩
  · exact Empty.elim i

variable (m : Routine Level.input.shape Result.view.shape) (C : ℕ)

def time (w : Level) := 2^(C*(w.r+1))
def state (w : Level) := m.atTime (Level.input.store w) (time C w)
def raw (w : Level) (i : Option SlotName) : ℝ := m.read (state m C w) Kind.data i

def data (w : Level) : Result :=
  ⟨⌊raw m C w none⌋₊,fun i => ⌊raw m C w (some i)⌋₊⟩

theorem recover (w : Level) (i : Option SlotName) :
    raw m C w i = ↑⌊raw m C w i⌋₊ := by
  have h : Multiple 1 (raw m C w i) :=
    m.atTime_preserves (integral w) _ i
  obtain ⟨n,_,he⟩ := h
  simp [he]

theorem agrees {w : Level} {v : Result}
    (h : m.Runs (Level.input.store w) (time C w) (Result.view.store v)) :
    data m C w = v := by
  have eq (i : Option SlotName) : raw m C w i = Result.view.store v Kind.data i :=
    congrFun (congrFun (h.success le_rfl).2 Kind.data) i
  have hq : raw m C w none = (v.quick : ℝ) := eq none
  have hc (i : SlotName) : raw m C w (some i) = (v.cells i : ℝ) := eq (some i)
  simp [data,hq,hc]

theorem bounded : Fast Level.context (Result.view.pull (data m C)) := by
  have hr : Counter Level.context Level.context.level := Access.read_input.r
  have ht : Counter Level.context (time C) := hr.scale C
  have hs : Fast Level.context (m.frame.pull (state m C)) :=
    ((Fast.self _).pair ht.reads).seq ht.limit
      (m.capture (Maps.left _ _).store ((Count.unary _).comp (.right _ _)))
  have hd (i : Option SlotName) : Datum (m.frame.pull (state m C)) (fun w => raw m C w i) :=
    ((Read.get (.plain Result.view.shape) (k:=Kind.data) i).comp m.out).pull _
  have hn (i : Option SlotName) :
      Natural (m.frame.pull (state m C)) (fun w => ⌊raw m C w i⌋₊) :=
    (hd i).congr fun w => recover m C w i
  exact hs.after (Result.maps (v:=data m C) (hn none) (fun i => hn (some i)))

end Timeout

theorem extend {w : X → Level} {v : X → Result}
    (h : Fast (context w) (Result.view.pull v)) :
    ∃ u : Level → Result, Fast Level.context (Result.view.pull u) ∧ ∀ x, u (w x) = v x := by
  obtain ⟨m,C,hm⟩ := h.run
  exact ⟨_,Timeout.bounded m C,fun x => Timeout.agrees m C (hm x)⟩

end ShortGCD.Acceleration.Local
