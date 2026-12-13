module

public import ShortGCD.Acceleration.Renewal

@[expose] public section

/-! # Finite control programs and their simulation by remainder circuits
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset Deterministic
open scoped Classical


open Binary (Circuit)

variable {Q : Type} [Finite Q] {R : Binary.Shape}

/-- A finite control label specifies simultaneous assignments and a
branch on an expression in the old registers. A single assignment
uses identity wires everywhere else. For a pure branch all the
assignments are identity wires. A halt freezes the entire state. -/
structure Machine (Q : Type) (R : Binary.Shape) where
  entry : Q
  input : R.slot
  stop : Q → Prop
  assign : Q → Circuit R R
  test : Q → Binary.Expr R
  yes : Q → Q
  no : Q → Q

namespace Machine

abbrev State (Q : Type) (R : Binary.Shape) := Q × Binary.Env R

def flags (Q : Type) [Finite Q] : Binary.Encoding Q :=
  .tuple (fun i q => if q = i then 0 else 1)

def frame (Q : Type) [Finite Q] (R : Binary.Shape) := (flags Q).prod (.plain R)

theorem control (q : Q) :
    Binary.Test (frame Q R) (fun s => s.1 = q) :=
  Binary.Test.of_flag (Binary.Read.get (frame Q R) (.inl q))

/-- Compile a finite dispatch by nesting the tests of control flags. -/
theorem dispatch {f : Q → State Q R → ℕ}
    (h : ∀ q, Binary.Read (frame Q R) (f q)) :
    Binary.Read (frame Q R) (fun s => f s.1 s) := by
  let _ := Fintype.ofFinite Q
  have aux (S : Finset Q) : ∃ g : State Q R → ℕ, Binary.Read (frame Q R) g ∧
      ∀ s : State Q R, s.1 ∈ S → g s = f s.1 s := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_,Binary.Read.const _ 0,by simp⟩
    | insert q S _ ih =>
      obtain ⟨g,hg,he⟩ := ih
      refine ⟨_,(control q).choose (h q) hg,fun s hs => ?_⟩
      by_cases hh : s.1 = q
      · simp [hh]
      rw [ite_eq_right hh]
      exact he s ((mem_insert.mp hs).resolve_left hh)
  obtain ⟨g,hg,he⟩ := aux univ
  exact hg.congr fun s => he s (mem_univ _)

variable (m : Machine Q R)

def boot (d : ℕ) : State Q R :=
  (m.entry,fun i => if i = m.input then d else 0)

def jump (q : Q) (s : State Q R) : State Q R :=
  (if (m.test q).eval s.2 = 0 then m.yes q else m.no q,
   (m.assign q).eval s.2)

def step (s : State Q R) := m.jump s.1 s

def tick (s : State Q R) := if m.stop s.1 then s else m.step s

def values (d t : ℕ) := (m.tick^[t] (m.boot d)).2

theorem initial :
    Binary.Maps (.plain Packet.InputShape) (frame Q R) (fun u => m.boot (u ())) := by
  rintro (q|i)
  · exact Binary.Read.const _ (if m.entry = q then 0 else 1)
  · change Binary.Read (.plain Packet.InputShape) (fun u => if i = m.input then u () else 0)
    by_cases h : i = m.input
    · simp only [ite_eq_left h]
      exact Binary.Read.get (.plain Packet.InputShape) ()
    · simp only [ite_eq_right h]
      exact Binary.Read.const _ _

theorem maps_jump (q : Q) : Binary.Maps (frame Q R) (frame Q R) (m.jump q) := by
  have hrs := Binary.Maps.snd (flags Q) (.plain R)
  rintro (k|i)
  · have ht : Binary.Read (.plain R) (fun v => (m.test q).eval v) := ⟨_,fun _ => rfl⟩
    exact ((ht.comp hrs).eq_zero.choose
      (.const _ (if m.yes q = k then 0 else 1))
      (.const _ (if m.no q = k then 0 else 1))).congr fun s => by
        change (if (m.test q).eval s.2 = 0 then _ else _) =
          if (if (m.test q).eval s.2 = 0 then m.yes q else m.no q) = k then 0 else 1
        split <;> rfl
  · exact ((m.assign q).maps.comp hrs) i

theorem maps_step : Binary.Maps (frame Q R) (frame Q R) m.step :=
  fun i => dispatch (f:=fun q s => (frame Q R).store (m.jump q s) i)
    (fun q => m.maps_jump q i)

theorem test_stop : Binary.Test (frame Q R) (fun s => m.stop s.1) :=
  Binary.Test.of_flag <| dispatch (f:=fun q _ => if m.stop q then 0 else 1)
    (fun _ => Binary.Read.const _ _)

def routine : Binary.Routine Packet.InputShape R where
  State := State Q R
  frame := frame Q R
  boot u := m.boot (u ())
  next := m.step
  halt s := m.stop s.1
  read := Prod.snd
  init := m.initial
  step := m.maps_step
  test := m.test_stop
  out := Binary.Maps.snd _ _

/-- The bound is independent of the execution path and of all register values.
The same remainder calculation returns every register as a multiplier. -/
theorem simulate :
    ∃ L, 65 ≤ L ∧
      ∀ {X : Type} {A : Encoding X} {p : X → Packet.Pair} {d t : X → ℕ},
      Packet.Visible L A p → Count A d → Count A t →
      ∃ (E : Encoding X) (r : X → Packet.Pair), Computed A (fun x => d x+t x) E ∧
        Supplies L E p r (fun x => m.values (d x) (t x)) :=
  simulate_routine m.routine

end Machine

end ShortGCD.Acceleration.Formal
