module

public import ShortGCD.Deterministic.Expr

@[expose] public section

/-! # Deterministic computations with finite control

One transition is a fixed circuit on a fixed set of registers. A routine
can inspect its inputs and report its output by circuits too. Thus the
only charge needed between consecutive computations is for a loop
back edge. Compilation to primitive instructions adds a fixed factor
and a fixed additive constant.
-/

noncomputable section

namespace ShortGCD.Deterministic

open Encoding (plain)
open scoped Classical

variable {S T U : Shape} {X Y Z W : Type}
variable {A : Encoding X} {B : Encoding Y} {C : Encoding Z}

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

def tick (m : Routine S T) (s : m.State) := if m.halt s then s else m.next s

theorem maps_tick (m : Routine S T) : Maps m.frame m.frame m.tick :=
  Maps.choose m.test (.id _) m.step

theorem Done.result (h : m.Done s n v) : m.halt (m.tick^[n] s) ∧ m.read (m.tick^[n] s) = v := by
  induction h with
  | @stop s n _ h he =>
    rwa [Function.iterate_fixed (show m.tick s = s from ite_eq_left h) n,and_iff_right h]
  | more h _ ih =>
    rwa [Function.iterate_succ_apply,tick,ite_eq_right h]

theorem Done.of_result (hh : m.halt (m.tick^[n] s)) (hv : m.read (m.tick^[n] s) = v) :
    m.Done s n v := by
  induction n generalizing s with
  | zero => exact .stop hh hv
  | succ n ih =>
    by_cases h : m.halt s
    · rw [Function.iterate_fixed (show m.tick s = s from ite_eq_left h)] at hv
      exact .stop h hv
    · rw [Function.iterate_succ_apply,show m.tick s = m.next s from ite_eq_right h] at hh hv
      exact .more h (ih hh hv)

def apply (f : Env S → Env T) (hf : Maps (plain S) (plain T) f) : Routine S T where
  State := Env S
  frame := plain S
  boot := id
  next := id
  halt := fun _ => True
  read := f
  init := .id _
  step := .id _
  test := ⟨_,Count.const _ 0,fun _ => by simp⟩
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

/-- A specification may leave the behavior on some inputs open.
Its budget counts repeated work, with a constant cost for entering
and leaving a computation absorbed in the final compilation. -/
def Implements (A : Encoding X) (B : Encoding Y) (R : X → ℕ → Y → Prop) : Prop :=
  ∃ (m : Routine A.shape B.shape) (K : ℕ), 0 < K ∧
    ∀ ⦃x n y⦄, R x n y → m.Runs (A.store x) (K*n) (B.store y)

variable {R R' : X → ℕ → Y → Prop} {P : Y → ℕ → Z → Prop}

theorem Maps.implements {f : X → Y} (h : Maps A B f)
    (he : ∀ ⦃x n y⦄, R x n y → f x = y) : Implements A B R := by
  obtain ⟨g,hg,hfg⟩ := h.realize
  refine ⟨Routine.apply g hg,1,Nat.one_pos,?_⟩
  intro x n y hr
  exact .stop trivial ((hfg _).trans (congrArg _ (he hr)))

theorem Implements.weaken (h : Implements A B R)
    (hl : ∀ ⦃x n y⦄, R' x n y → ∃ j ≤ n, R x j y) : Implements A B R' := by
  obtain ⟨m,K,hK,hm⟩ := h
  refine ⟨m,K,hK,?_⟩
  intro x n y hr
  obtain ⟨j,hj,hj'⟩ := hl hr
  exact (hm hj').mono (Nat.mul_le_mul_left _ hj)

theorem Implements.seq {Q : X → ℕ → Z → Prop} (h : Implements A B R) (g : Implements B C P)
    (hl : ∀ ⦃x n z⦄, Q x n z → ∃ y i j, i+j ≤ n ∧ R x i y ∧ P y j z) : Implements A C Q := by
  obtain ⟨m,K,hK,hm⟩ := h
  obtain ⟨p,L,hL,hp⟩ := g
  refine ⟨m.seq p,K+L,by omega,?_⟩
  intro x n z hq
  obtain ⟨y,i,j,hle,hi,hj⟩ := hl hq
  apply ((hm hi).seq (hp hj)).mono
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

theorem Implements.before {Q : Z → ℕ → Y → Prop} {f : Z → X} (h : Implements A B R)
    (hf : Maps C A f) (hl : ∀ ⦃z n y⦄, Q z n y → R (f z) n y) : Implements C B Q := by
  refine (hf.implements (R:=fun z _ x => f z = x) (fun _ _ _ e => e)).seq h ?_
  intro z n y hq
  exact ⟨_,0,n,by simp,rfl,hl hq⟩

theorem Implements.after {Q : X → ℕ → Z → Prop} {f : Y → Z} (h : Implements A B R)
    (hf : Maps B C f) (hl : ∀ ⦃x n z⦄, Q x n z → ∃ y, R x n y ∧ f y = z) :
    Implements A C Q := by
  refine h.seq (hf.implements (R:=fun y _ z => f y = z) (fun _ _ _ e => e)) ?_
  intro x n z hq
  obtain ⟨y,hr,rfl⟩ := hl hq
  exact ⟨_,n,0,by simp,hr,rfl⟩


def first (S T : Shape) (u : Env (S.join T)) : Env S := fun k i => u k (.inl i)
def second (S T : Shape) (u : Env (S.join T)) : Env T := fun k i => u k (.inr i)
def combine (u : Env S) (v : Env T) : Env (S.join T) := fun k => Sum.elim (u k) (v k)

theorem Maps.first (S T : Shape) : Maps (plain (S.join T)) (plain S) (Deterministic.first S T) :=
  fun _ i => Read.get (plain (S.join T)) (Sum.inl i)

theorem Maps.second (S T : Shape) : Maps (plain (S.join T)) (plain T) (Deterministic.second S T) :=
  fun _ i => Read.get (plain (S.join T)) (Sum.inr i)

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

theorem Implements.keep (h : Implements A B R) (C : Encoding Z) :
    Implements (A.prod C) (B.prod C)
      (fun x n y => R x.1 n y.1 ∧ x.2 = y.2) := by
  obtain ⟨m,K,hK,hm⟩ := h
  refine ⟨m.keep _,K,hK,?_⟩
  rintro ⟨x,z⟩ n ⟨y,w⟩ ⟨hr,hzw⟩
  change z = w at hzw
  subst w
  exact Routine.Done.keep (C.store z) (hm hr)


namespace Routine

variable (m p : Routine S T) (q : Env S → Prop) (hq : Test (plain S) q)

def branch (hq : Test (plain S) q) : Routine S T where
  State := Env S × m.State × p.State
  frame := (plain S).prod (m.frame.prod p.frame)
  boot := fun u => (u,m.boot u,p.boot u)
  next := fun s => (s.1,m.next s.2.1,p.next s.2.2)
  halt := fun s => if q s.1 then m.halt s.2.1 else p.halt s.2.2
  read := fun s => if q s.1 then m.read s.2.1 else p.read s.2.2
  init := (Maps.id _).pair (m.init.pair p.init)
  step := (Maps.fst _ _).pair (((m.step.comp (.fst _ _)).pair (p.step.comp (.snd _ _))).comp
    (.snd _ _))
  test := by
    have h := hq.comp (Maps.fst _ (m.frame.prod p.frame))
    have a := (m.test.comp (Maps.fst _ p.frame)).comp (Maps.snd (plain S) _)
    have b := (p.test.comp (Maps.snd m.frame _)).comp (Maps.snd (plain S) _)
    exact ((h.and a).or (h.not.and b)).congr fun x => by split <;> tauto
  out := Maps.choose (hq.comp (.fst _ _)) ((m.out.comp (.fst _ _)).comp (.snd _ _))
    ((p.out.comp (.snd _ _)).comp (.snd _ _))

variable {m p q} {u : Env S} {s : m.State} {t : p.State} {v : Env T} {n : ℕ}

theorem Done.branch_left (h : m.Done s n v) (hu : q u) (t : p.State) :
    (m.branch p q hq).Done (u,s,t) n v := by
  induction h generalizing t with
  | stop h he =>
    exact .stop (by simpa only [branch,ite_eq_left hu] using h)
      (by simpa only [branch,ite_eq_left hu] using he)
  | more h _ ih =>
    exact .more (by simpa only [branch,ite_eq_left hu] using h) (ih _)

theorem Done.branch_right (h : p.Done t n v) (hu : ¬q u) (s : m.State) :
    (m.branch p q hq).Done (u,s,t) n v := by
  induction h generalizing s with
  | stop h he =>
    exact .stop (by simpa only [branch,ite_eq_right hu] using h)
      (by simpa only [branch,ite_eq_right hu] using he)
  | more h _ ih =>
    exact .more (by simpa only [branch,ite_eq_right hu] using h) (ih _)

end Routine

theorem Test.implements {q : X → Prop} (hq : Test A q)
    (h : Implements (A.restrict q) B (fun x n y => R x n y))
    (g : Implements (A.restrict (fun x => ¬q x)) B (fun x n y => R x n y)) :
    Implements A B R := by
  obtain ⟨m,K,hK,hm⟩ := h
  obtain ⟨p,L,hL,hp⟩ := g
  obtain ⟨t,ht,ht'⟩ := hq.realize
  refine ⟨Routine.branch (S:=A.shape) m p t ht,K+L,by omega,?_⟩
  intro x n y hr
  by_cases hx : q x
  · have hd := hm (x:=⟨x,hx⟩) hr
    apply Routine.Runs.mono (n:=K*n) _ (Nat.mul_le_mul_right _ (by omega))
    exact Routine.Done.branch_left ht hd ((ht' x).mpr hx) (p.boot (A.store x))
  · have hd := hp (x:=⟨x,hx⟩) hr
    apply Routine.Runs.mono (n:=L*n) _ (Nat.mul_le_mul_right _ (by omega))
    exact Routine.Done.branch_right ht hd (mt (ht' x).mp hx) (m.boot (A.store x))


/-- The guard is tested before each execution of the body. -/
inductive Until (q : X → Prop) (P : X → ℕ → X → Prop) : X → ℕ → X → Prop
  | stop {x} (h : q x) : Until q P x 0 x
  | more {x y z i j} (h : ¬q x) (body : P x i y) (rest : Until q P y j z) :
      Until q P x (i+1+j) z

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

variable {q : X → Prop} {P : X → ℕ → X → Prop}

theorem Implements.loop (h : Implements A A P) (hq : Test A q) :
    Implements A A (Until q P) := by
  obtain ⟨m,K,hK,hm⟩ := h
  obtain ⟨t,ht,ht'⟩ := hq.realize
  refine ⟨m.loop t ht,K,hK,?_⟩
  intro x n y hr
  induction hr with
  | stop h => exact .stop ((ht' _).mpr h) rfl
  | @more x y z i j h hb _ ih =>
    apply Routine.Done.mono (Routine.Done.loop ht (hm hb) (mt (ht' x).mp h) ih)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega


/-- Running a single uniformly specified transition a counted number
of times. The count need never be compared with a data register. -/
theorem Implements.iterate {f : Y → Y} {start : X → Y} {fuel : X → ℕ}
    (hs : Maps A B start) (hf : Count A fuel) (ht : Maps B B f)
    (hl : ∀ ⦃x n y⦄, R x n y → fuel x ≤ n ∧ f^[fuel x] (start x) = y) :
    Implements A B R := by
  let D := Encoding.unary (id : ℕ → ℕ)
  let E := B.prod D
  let stop := fun p : Y × ℕ => p.2 = 0
  let step := fun p : Y × ℕ => (f p.1,p.2-1)
  let body := fun (p : Y × ℕ) (_ : ℕ) (q : Y × ℕ) => step p = q
  have hn : Count E (fun x => x.2) := (Count.unary id).comp (.snd B D)
  have hg : Maps E E step := (ht.comp (.fst B D)).pair (.unary hn.dec)
  have hw : Implements E E (Until stop body) :=
    (hg.implements (R:=body) (fun _ _ _ h => h)).loop hn.eq_zero
  have he (k : ℕ) (y : Y) : Until stop body (y,k) k (f^[k] y,0) := by
    induction k generalizing y with
    | zero => exact .stop rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, show k+1 = 0+1+k by omega]
      exact .more (by simp [stop]) (i:=0) (y:=(f y,k)) (by simp [body,step]) (ih _)
  have hi : Maps A E (fun x => (start x,fuel x)) := hs.pair (.unary hf)
  have h' := hw.before (Q:=fun x n y => Until stop body (start x,fuel x) n y)
    hi (fun _ _ _ h => h)
  apply (h'.after (Q:=fun x n y => Until stop body (start x,fuel x) n (y,0))
    (Maps.fst B D) (fun _ _ _ h => ⟨_,h,rfl⟩)).weaken
  intro x n y h
  obtain ⟨hle,rfl⟩ := hl h
  exact ⟨_,hle,he _ _⟩

theorem Routine.timeout (m : Routine S T) {start : X → Env S} {fuel : X → ℕ}
    (hs : Maps A (plain S) start) (hf : Count A fuel) :
    Implements A m.frame (fun x n y => fuel x ≤ n ∧ m.tick^[fuel x] (m.boot (start x)) = y) :=
  .iterate (m.init.comp hs) hf m.maps_tick (fun _ _ _ h => h)

end ShortGCD.Deterministic
