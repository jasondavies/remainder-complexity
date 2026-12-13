module

public import ShortGCD.Acceleration.Binary.Expr

@[expose] public section

/-! # Programs over integer circuits

The sequential composition charges one transition for each loop
back edge. All register sets and all circuits are fixed independently
of the speed parameter.
-/

noncomputable section

namespace ShortGCD.Acceleration.Binary

open Encoding (plain)
open scoped Classical

variable {S T U : Shape} {X Y Z W : Type}
variable {A : Encoding X}

/-- All fields of a routine act on arbitrary stores, including stores
outside any invariant used to prove its specification. -/
structure Routine (S T : Shape) where
  State : Type
  frame : Encoding State
  boot : Env S → State
  next : State → State
  halt : State → Prop
  read : State → Env T
  init : Maps (plain S) frame boot
  step : Maps frame frame next
  test : Test frame halt
  out : Maps frame (plain T) read

namespace Routine

/-- Completion by a given number of transitions from an internal state. -/
inductive Done (m : Routine S T) : m.State → ℕ → Env T → Prop
  | stop {s n v} (h : m.halt s) (he : m.read s = v) : Done m s n v
  | more {s n v} (h : ¬m.halt s) (hn : Done m (m.next s) n v) : Done m s (n+1) v

def Runs (m : Routine S T) (u : Env S) (n : ℕ) (v : Env T) := m.Done (m.boot u) n v

variable {m : Routine S T} {s : m.State} {n l : ℕ} {u : Env S} {v : Env T}

theorem Done.mono (h : m.Done s n v) (hl : n ≤ l) : m.Done s l v := by
  induction h generalizing l with
  | stop h he => exact .stop h he
  | more h _ ih =>
    cases l
    · omega
    · exact .more h (ih (by omega))

theorem Runs.mono (h : m.Runs u n v) (hl : n ≤ l) : m.Runs u l v := Done.mono h hl

def apply (f : Env S → Env T) (hf : Maps (plain S) (plain T) f) : Routine S T where
  State := Env S
  frame := plain S
  boot := id
  next := id
  halt := fun _ => True
  read := f
  init := .id _
  step := .id _
  test := ⟨_,Read.const _ 0,fun _ => by simp⟩
  out := hf

variable (m) (p : Routine T U)

/-- While the first routine is active we maintain the second in the
start state corresponding to the current output of the first. -/
def seq : Routine S U where
  State := m.State × p.State
  frame := m.frame.prod p.frame
  boot := fun u => (m.boot u,p.boot (m.read (m.boot u)))
  next := fun s => if m.halt s.1 then (s.1,p.next s.2)
    else (m.next s.1,p.boot (m.read (m.next s.1)))
  halt := fun s => m.halt s.1 ∧ p.halt s.2
  read := fun s => p.read s.2
  init := m.init.pair (p.init.comp (m.out.comp m.init))
  step := by
    have h₁ := Maps.fst m.frame p.frame
    have h₂ := Maps.snd m.frame p.frame
    exact Maps.choose (m.test.comp h₁) (h₁.pair (p.step.comp h₂))
      ((m.step.comp h₁).pair (p.init.comp (m.out.comp (m.step.comp h₁))))
  test := (m.test.comp (.fst _ _)).and (p.test.comp (.snd _ _))
  out := p.out.comp (.snd _ _)

variable {m p} {w : Env U}

theorem Done.second {s' : p.State} (hs : m.halt s) (hp : p.Done s' l w) :
    (m.seq p).Done (s,s') l w := by
  induction hp with
  | stop h he => exact .stop ⟨hs,h⟩ he
  | more h _ ih =>
    refine .more (fun h' => h h'.2) ?_
    change (m.seq p).Done (if m.halt s then _ else _) _ _
    erw [ite_eq_left hs]
    exact ih

theorem Done.seq (hm : m.Done s n v) (hp : p.Runs v l w) :
    (m.seq p).Done (s,p.boot (m.read s)) (n+l) w := by
  induction hm with
  | stop h he =>
    rw [he]
    exact Done.second h (hp.mono (Nat.le_add_left _ _))
  | @more s n _ h _ ih =>
    rw [Nat.succ_add]
    refine .more (fun h' => h h'.1) ?_
    change (m.seq p).Done (if m.halt s then _ else _) _ _
    erw [ite_eq_right h]
    exact ih hp

theorem Runs.seq (hm : m.Runs u n v) (hp : p.Runs v l w) :
    (m.seq p).Runs u (n+l) w := Done.seq hm hp


end Routine

def first (S T : Shape) (u : Env (S.join T)) : Env S := fun i => u (.inl i)
def second (S T : Shape) (u : Env (S.join T)) : Env T := fun i => u (.inr i)
def combine (u : Env S) (v : Env T) : Env (S.join T) := Sum.elim u v

theorem Maps.first (S T : Shape) : Maps (plain (S.join T)) (plain S) (Binary.first S T) :=
  fun i => Read.get (plain (S.join T)) (Sum.inl i)

theorem Maps.second (S T : Shape) : Maps (plain (S.join T)) (plain T) (Binary.second S T) :=
  fun i => Read.get (plain (S.join T)) (Sum.inr i)

theorem Maps.combine {u : X → Env S} {v : X → Env T} (hu : Maps A (plain S) u)
    (hv : Maps A (plain T) v) : Maps A (plain (S.join T)) (fun x => combine (u x) (v x)) :=
  hu.pair hv

namespace Routine

def keep (m : Routine S T) (U : Shape) : Routine (S.join U) (T.join U) where
  State := m.State × Env U
  frame := m.frame.prod (plain U)
  boot := fun u => (m.boot (first _ _ u),second _ _ u)
  next := fun s => (m.next s.1,s.2)
  halt := fun s => m.halt s.1
  read := fun s => combine (m.read s.1) s.2
  init := (m.init.comp (.first S U)).pair (.second S U)
  step := (m.step.comp (.fst _ _)).pair (.snd _ _)
  test := m.test.comp (.fst _ _)
  out := (m.out.comp (.fst _ _)).combine (.snd _ _)

theorem Done.keep {m : Routine S T} {s : m.State} {n : ℕ} {v : Env T} (w : Env U)
    (h : m.Done s n v) : (m.keep U).Done (s,w) n (combine v w) := by
  induction h with
  | stop h he => exact .stop h (congrArg (fun y => combine y w) he)
  | more h _ ih => exact .more h ih

end Routine

namespace Routine

variable (m : Routine S S) (q : Env S → Prop)

def loop (hq : Test (plain S) q) : Routine S S where
  State := Env S × m.State
  frame := (plain S).prod m.frame
  boot := fun u => (u,m.boot u)
  next := fun s => if m.halt s.2 then (m.read s.2,m.boot (m.read s.2)) else (s.1,m.next s.2)
  halt := fun s => q s.1
  read := Prod.fst
  init := (Maps.id _).pair m.init
  step := Maps.choose (m.test.comp (.snd _ _))
    ((m.out.pair (m.init.comp m.out)).comp (.snd _ _))
    ((Maps.fst _ _).pair (m.step.comp (.snd _ _)))
  test := hq.comp (.fst _ _)
  out := .fst _ _

variable {m q} (hq : Test (plain S) q) {u v w : Env S} {n l : ℕ} {s : m.State}

theorem Done.loop (hm : m.Done s n v) (hu : ¬q u) (hr : (m.loop q hq).Runs v l w) :
    (m.loop q hq).Done (u,s) (n+1+l) w := by
  induction hm with
  | stop h he =>
    rw [Nat.succ_add]
    refine .more hu ?_
    change (m.loop q hq).Done (if m.halt _ then _ else _) _ _
    erw [ite_eq_left h]
    rw [← he] at hr
    exact hr.mono (Nat.le_add_left _ _)
  | @more s n _ h _ ih =>
    rw [Nat.succ_add]
    refine .more hu ?_
    change (m.loop q hq).Done (if m.halt _ then _ else _) _ _
    erw [ite_eq_right h]
    exact ih hr

end Routine

structure Domain (X : Type) where
  input : Encoding X
  level : X → ℕ
  visible : Read input level

variable {D : Domain X} {E : Domain Y} {B C : Encoding X}

def Fast (D : Domain X) (A : Encoding X) : Prop :=
  ∃ (m : Routine D.input.shape A.shape) (t : X → ℕ), Bound D.level t ∧
    ∀ x, m.Runs (D.input.store x) (t x) (A.store x)

structure Refines (E : Domain Y) (D : Domain X) (u : Y → X) : Prop where
  input : Maps E.input D.input u
  same : ∀ y, D.level (u y) = E.level y

theorem Refines.comp {F : Domain Z} {u : Y → X} {v : Z → Y}
    (h : Refines E D u) (g : Refines F E v) : Refines F D (fun z => u (v z)) :=
  ⟨h.input.comp g.input,fun z => (h.same _).trans (g.same z)⟩

namespace Fast

theorem of_maps (hf : Maps D.input A id) : Fast D A := by
  obtain ⟨f,hf,he⟩ := hf.realize
  exact ⟨Routine.apply f hf,_,.const _ 0,fun x => .stop trivial (he x)⟩

theorem self (D : Domain X) : Fast D D.input := of_maps (.id _)

theorem after (h : Fast D A) (hg : Maps A B id) : Fast D B := by
  obtain ⟨m,t,ht,hm⟩ := h
  obtain ⟨g,hg,he⟩ := hg.realize
  exact ⟨m.seq (Routine.apply g hg),t,ht,fun x =>
    (hm x).seq (l:=0) (.stop trivial (he x))⟩

theorem pull {u : Y → X} (h : Fast D A) (hu : Refines E D u) :
    Fast E (A.pull u) := by
  obtain ⟨m,t,ht,hm⟩ := h
  obtain ⟨g,hg,he⟩ := hu.input.realize
  refine ⟨(Routine.apply g hg).seq m,_,ht.pull (fun y => (hu.same y).le),fun y => ?_⟩
  rw [← Nat.zero_add (t (u y))]
  exact Routine.Runs.seq (.stop trivial (he y)) (hm (u y))

theorem pair (h : Fast D A) (k : Fast D B) : Fast D (A.pair B) := by
  obtain ⟨m,t,ht,hm⟩ := h
  obtain ⟨p,l,hl,hp⟩ := k
  have hi : Maps D.input (D.input.pair D.input) id := (Maps.id _).both (.id _)
  have hs : Maps (A.pair D.input) (D.input.pair A) id :=
    (Maps.right _ _).both (.left _ _)
  obtain ⟨f,hf,he⟩ := hi.realize
  obtain ⟨g,hg,he'⟩ := hs.realize
  suffices Fast D (B.pair A) from this.after ((Maps.right _ _).both (.left _ _))
  refine ⟨(((Routine.apply f hf).seq (m.keep _)).seq (Routine.apply g hg)).seq (p.keep _),
    _,ht.add hl,fun x => ?_⟩
  have h₁ : (Routine.apply f hf).Runs (D.input.store x) 0 ((D.input.pair D.input).store x) :=
    .stop trivial (he x)
  have h₂ : (m.keep D.input.shape).Runs ((D.input.pair D.input).store x) (t x)
      ((A.pair D.input).store x) := Routine.Done.keep (D.input.store x) (hm x)
  have h₃ : (Routine.apply g hg).Runs ((A.pair D.input).store x) 0
      ((D.input.pair A).store x) := .stop trivial (he' x)
  have h₄ : (p.keep A.shape).Runs ((D.input.pair A).store x) (l x)
      ((B.pair A).store x) := Routine.Done.keep (A.store x) (hp x)
  have hr := ((h₁.seq h₂).seq h₃).seq h₄
  rw [zero_add,add_zero] at hr
  exact hr

theorem tuple {I : Type} [Finite I] {f : I → X → ℕ} (h : ∀ i, Fast D (.num (f i))) :
    Fast D (.tuple f) := by
  let _ := Fintype.ofFinite I
  have build (s : Finset I) : ∃ A, Fast D A ∧ ∀ i ∈ s, Read A (f i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,self D,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨A,hA,ha⟩ := ih
      refine ⟨_,hA.pair (h a),fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact (Read.input _).comp (.right _ _)
      · exact (ha i hi).comp (.left _ _)
  obtain ⟨A,hA,ha⟩ := build Finset.univ
  exact hA.after fun i => ha i (Finset.mem_univ (α:=I) i)

theorem chain {E : Domain Y} {u : X → Y} {B : Encoding Y}
    (h : Fast D (E.input.pull u)) (k : Fast E B) (he : ∀ x, E.level (u x) ≤ D.level x) :
    Fast D (B.pull u) := by
  obtain ⟨m,t,ht,hm⟩ := h
  obtain ⟨p,l,hl,hp⟩ := k
  exact ⟨m.seq p,_,ht.add (hl.pull he),fun x => (hm x).seq (hp (u x))⟩

end Fast

end ShortGCD.Acceleration.Binary
