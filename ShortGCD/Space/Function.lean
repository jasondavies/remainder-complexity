module

public import ShortGCD.Recursive
public import ShortGCD.TransitionCount

@[expose] public section

/-! # A total binary function defined by nested recursion

Two ordinary divisions advance a clock. Each tick branches the data
pair `(x,y)` at `x % y`, and combines the return values by another
remainder. The clock and the data both come from the two inputs.
The actual program contains no numerical constants or one-tests.
Every partial remainder is guarded at zero.
-/

namespace ShortGCD.Space

def clock (u v : ℕ) : ℕ :=
  if _h : v = 0 ∨ u%v = 0 then 0 else clock (u%v) (v%(u%v))+1
termination_by v
decreasing_by
  have hp : 0 < v := by omega
  have hu : 0 < u%v := by omega
  exact (Nat.mod_lt _ hu).trans (Nat.mod_lt _ hp)

def combine : ℕ → ℕ → ℕ → ℕ
  | 0,x,y => x%y
  | n+1,x,y => (combine n x (x%y)) % (combine n y (x%y))

def value (x y u v : ℕ) := combine (clock u v) x y

/-- The function witnessing separation. -/
def separate (a b : ℕ) := value a b (a%b) (b%(a%b))

namespace Program

open Recursive

abbrev ar : Unit → ℕ := fun _ => 4
abbrev Term (n : ℕ) := Expr ar n

def safe {n} (x y : Term n) : Term n := .iteZero y x (.rem x y)

def invoke {n} (x y u v : Term n) : Term n := .app () ![x,y,u,v]

def body : Term 4 :=
  let x : Term 4 := .var 0
  let y : Term 4 := .var 1
  let u : Term 4 := .var 2
  let v : Term 4 := .var 3
  let z := safe x y
  let r := safe u v
  let s := safe v r
  .iteZero v z (.iteZero r z (safe (invoke x z r s) (invoke y z r s)))

def head : Term 2 :=
  let a : Term 2 := .var 0
  let b : Term 2 := .var 1
  let r := safe a b
  invoke a b r (safe b r)

def bodies (_ : Unit) : Set (Term 4) := {body}

variable {n x y u v z : ℕ} {r : Fin n → ℕ} {a b c d : Term n}

def Returns (r : Fin n → ℕ) (e : Term n) (x : ℕ) := ∃ k, Eval bodies r e k x

lemma read (r : Fin n → ℕ) (i : Fin n) : Returns r (.var i) (r i) :=
  ⟨_,.var ..⟩

lemma mod (ha : Returns r a x) (hb : Returns r b y) : Returns r (safe a b) (x%y) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  rcases y.eq_zero_or_pos with rfl|hp
  · rw [Nat.mod_zero]
    exact ⟨_,.zero hj hi⟩
  exact ⟨_,.pos hj hp (.rem hi hj hp)⟩

lemma call (ha : Returns r a x) (hb : Returns r b y) (hc : Returns r c u) (hd : Returns r d v)
    (he : Returns ![x,y,u,v] body z) : Returns r (invoke a b c d) z := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc
  obtain ⟨l,hl⟩ := hd
  obtain ⟨m,hm⟩ := he
  refine ⟨_,.call (B := bodies) (f := ()) (args := ![a,b,c,d])
    (costs := ![i,j,k,l]) (values := ![x,y,u,v]) ?_ (by exact Set.mem_singleton _) hm⟩
  intro t
  fin_cases t
  · exact hi
  · exact hj
  · exact hk
  · exact hl

lemma yes (ha : Returns r a x) (h : x = 0) (hb : Returns r b y) :
    Returns r (.iteZero a b c) y := by
  subst x
  obtain ⟨_,hi⟩ := ha
  obtain ⟨_,hj⟩ := hb
  exact ⟨_,.zero hi hj⟩

lemma no (ha : Returns r a x) (h : 0 < x) (hc : Returns r c y) :
    Returns r (.iteZero a b c) y := by
  obtain ⟨_,hi⟩ := ha
  obtain ⟨_,hj⟩ := hc
  exact ⟨_,.pos hi h hj⟩

lemma loop (x y u v : ℕ) : Returns ![x,y,u,v] body (value x y u v) := by
  let r := ![x,y,u,v]
  have hx : Returns r (.var 0) x := read r 0
  have hy : Returns r (.var 1) y := read r 1
  have hu : Returns r (.var 2) u := read r 2
  have hv : Returns r (.var 3) v := read r 3
  have hz := mod hx hy
  have hr := mod hu hv
  have hs := mod hv hr
  rw [value,clock]
  rcases v.eq_zero_or_pos with he|hp
  · rw [dite_eq_left (Or.inl he)]
    exact yes hv he hz
  rcases (u%v).eq_zero_or_pos with he|hq
  · rw [dite_eq_left (Or.inr he)]
    exact no hv hp (yes hr he hz)
  rw [dite_eq_right (show ¬(v=0 ∨ u%v=0) by omega),combine]
  exact no hv hp (no hr hq (mod
    (call hx hz hr hs (loop x (x%y) (u%v) (v%(u%v))))
    (call hy hz hr hs (loop y (x%y) (u%v) (v%(u%v))))))
termination_by v
decreasing_by all_goals exact (Nat.mod_lt _ hq).trans (Nat.mod_lt _ hp)

theorem total (x y : ℕ) : Returns ![x,y] head (separate x y) := by
  have hx : Returns ![x,y] (.var 0) x := read _ 0
  have hy : Returns ![x,y] (.var 1) y := read _ 1
  have hr := mod hx hy
  exact call hx hy hr (mod hy hr) (loop ..)

lemma Returns.unique (h : Returns r a x) (h' : Returns r a y) : x = y := by
  obtain ⟨_,he⟩ := h
  obtain ⟨_,ht⟩ := h'
  obtain ⟨_,h₁⟩ := Machine.Timed.of_steps (Machine.eval_iff_steps.mp he)
  obtain ⟨_,h₂⟩ := Machine.Timed.of_steps (Machine.eval_iff_steps.mp ht)
  obtain ⟨_,_,_,_,h⟩ := h₁.complete (fun _ => ⟨_,rfl⟩) rfl h₂
  cases h with
  | refl => rfl
  | cons step _ => exact (step.control_ne_nil rfl).elim

theorem unique (x y z k : ℕ) (he : Eval bodies ![x,y] head k z) : z = separate x y := by
  exact Returns.unique ⟨k,he⟩ (total x y)

end Program

end ShortGCD.Space
