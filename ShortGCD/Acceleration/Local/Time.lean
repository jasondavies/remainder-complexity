module

public import ShortGCD.Deterministic.Arithmetic
public import ShortGCD.Acceleration.Growth

@[expose] public section

/-! # Local searches with a single exponential time bound

Unary counters are bounded by the search time. Natural data registers
can hold arbitrarily large remainders throughout the search.
-/

noncomputable section

namespace ShortGCD.Acceleration.Local

open Deterministic
open scoped Classical

variable {X Y : Type} {D : Domain X} {E : Domain Y}
  {A B : Encoding X} {f g n : X → ℕ} {p q : X → Prop}

def Fast (D : Domain X) (A : Encoding X) : Prop :=
  ∃ t, Bound D.level t ∧ Computed D.input t A

structure Counter (D : Domain X) (n : X → ℕ) : Prop where
  reads : Fast D (.unary n)
  limit : Bound D.level n

def Value (D : Domain X) (n : X → ℕ) := Fast D (.natural n)

def Checked (D : Domain X) (p : X → Prop) := Fast D (.flag p)

theorem Fast.run (h : Fast D B) :
    ∃ (m : Routine D.input.shape B.shape) (C : ℕ),
      ∀ x, m.Runs (D.input.store x) (2^(C*(D.level x+1))) (B.store x) := by
  obtain ⟨t,et,h⟩ := h
  obtain ⟨m,K,_,hm⟩ := h.run
  obtain ⟨C,hC⟩ := (Bound.const _ K).mul et
  exact ⟨m,C,fun x => (hm x).mono (hC x)⟩

theorem Fast.seq {t : X → ℕ} (h : Fast D A) (ht : Bound D.level t)
    (hc : Computed A t B) : Fast D B := by
  obtain ⟨u,eu,hu⟩ := h
  exact ⟨_,eu.add ht,(hu.mono (fun _ => Nat.le_add_right _ _)).seq
    (hc.mono (fun _ => Nat.le_add_left _ _))⟩

theorem Fast.of_maps (h : Maps D.input A id) : Fast D A :=
  ⟨fun _ => 0,.const _ _,h.computed _⟩

theorem Fast.self (D : Domain X) : Fast D D.input := .of_maps (.id _)

theorem Fast.after (h : Fast D A) (g : Maps A B id) : Fast D B := by
  obtain ⟨T,eT,h⟩ := h
  exact ⟨T,eT,h.after g⟩

theorem Fast.pair (h : Fast D A) (g : Fast D B) : Fast D (A.pair B) := by
  obtain ⟨T,eT,h⟩ := h
  obtain ⟨S,eS,g⟩ := g
  exact ⟨fun n => T n+S n,eT.add eS,(h.mono (fun _ => Nat.le_add_right _ _)).pair
    (g.mono (fun _ => Nat.le_add_left _ _))⟩

theorem Fast.collect {I : Type} [Finite I] {F : I → Encoding X}
    (h : ∀ i, Fast D (F i)) : Fast D (.vector F) := by
  let _ := Fintype.ofFinite I
  choose T eT hT using h
  refine ⟨fun n => Finset.univ.sup (fun i => T i n),.sup eT,.collect (fun i => (hT i).mono ?_)⟩
  exact fun x => Finset.le_sup (f:=fun j => T j x) (Finset.mem_univ i)

theorem Fast.pull {u : Y → X} (h : Fast D A) (hu : Refines E D u) :
    Fast E (A.pull u) := by
  obtain ⟨T,eT,h⟩ := h
  exact ⟨_,eT.pull (fun y => (hu.same y).le),(h.pull u).before hu.input⟩

theorem Counter.pull {u : Y → X} (h : Counter D n) (hu : Refines E D u) :
    Counter E (fun y => n (u y)) := ⟨(h.reads.pull hu).after (.unary ((Count.unary n).pull u)),h.limit.pull (fun y => (hu.same y).le)⟩

theorem Value.pull {u : Y → X} (h : Value D n) (hu : Refines E D u) :
    Value E (fun y => n (u y)) :=
  (Fast.pull h hu).after (.natural ((Natural.input n).pull u))

theorem Checked.pull {u : Y → X} (h : Checked D p) (hu : Refines E D u) :
    Checked E (fun y => p (u y)) :=
  (Fast.pull h hu).after (.flag ((Test.flag p).pull u))

theorem Fast.stored (h : Fast D A) (hf : Natural A f) : Value D f :=
  h.after (.natural hf)
theorem Fast.checks (h : Fast D A) (hp : Test A p) : Checked D p :=
  h.after (.flag hp)
theorem Fast.number (h : Fast D A) (hf : Count A f) (hl : Bound D.level f) : Counter D f :=
  ⟨h.after (.unary hf),hl⟩

theorem Value.get (h : Natural D.input f) : Value D f := (Fast.self _).stored h
theorem Checked.get (h : Test D.input p) : Checked D p := (Fast.self _).checks h
theorem Counter.get (h : Count D.input f) (hl : Bound D.level f) : Counter D f :=
  (Fast.self _).number h hl

theorem Counter.const (D : Domain X) (k : ℕ) : Counter D (fun _ => k) :=
  .get (.const _ k) (.const _ k)

theorem Value.zero (D : Domain X) : Value D (fun _ => 0) := .get (.zero _)

theorem Checked.trivial (D : Domain X) (p : Prop) : Checked D (fun _ => p) :=
  .get ⟨_,Count.const _ (if p then 0 else 1),by intro x; split <;> simp_all⟩

theorem Checked.congr (h : Checked D p) (he : ∀ x, p x ↔ q x) : Checked D q :=
  (funext fun x => propext (he x) : p = q) ▸ h

theorem Value.congr (h : Value D f) (he : ∀ x, f x = g x) : Value D g :=
  (funext he : f = g) ▸ h

theorem Counter.congr (h : Counter D f) (he : ∀ x, f x = g x) : Counter D g :=
  (funext he : f = g) ▸ h

theorem Checked.not (h : Checked D p) : Checked D (fun x => ¬p x) :=
  Fast.checks h (Test.flag p).not

theorem Checked.two (h : Checked D p) (k : Checked D q) :
    Fast D ((Encoding.flag p).pair (.flag q)) := Fast.pair h k

theorem Checked.and (h : Checked D p) (k : Checked D q) : Checked D (fun x => p x ∧ q x) :=
  (h.two k).checks (((Test.flag p).comp (.left _ _)).and ((Test.flag q).comp (.right _ _)))

theorem Checked.or (h : Checked D p) (k : Checked D q) : Checked D (fun x => p x ∨ q x) :=
  (h.two k).checks (((Test.flag p).comp (.left _ _)).or ((Test.flag q).comp (.right _ _)))

theorem Checked.imp (h : Checked D p) (k : Checked D q) : Checked D (fun x => p x → q x) :=
  (h.not.or k).congr (fun x => or_iff_not_imp_left.trans (by simp))

theorem Value.two (h : Value D f) (k : Value D g) :
    Fast D ((Encoding.natural f).pair (.natural g)) := Fast.pair h k

theorem Value.mod (h : Value D f) (k : Value D g) : Value D (fun x => f x % g x) :=
  (h.two k).stored (Natural.mod ((Natural.input f).comp (.left _ _))
    ((Natural.input g).comp (.right _ _)))

theorem Value.le (h : Value D f) (k : Value D g) : Checked D (fun x => f x ≤ g x) :=
  (h.two k).checks (Natural.le ((Natural.input f).comp (.left _ _))
    ((Natural.input g).comp (.right _ _)))

theorem Value.lt (h : Value D f) (k : Value D g) : Checked D (fun x => f x < g x) :=
  (h.two k).checks (Natural.lt ((Natural.input f).comp (.left _ _))
    ((Natural.input g).comp (.right _ _)))

theorem Value.eq (h : Value D f) (k : Value D g) : Checked D (fun x => f x = g x) :=
  (h.two k).checks (Natural.eq ((Natural.input f).comp (.left _ _))
    ((Natural.input g).comp (.right _ _)))

theorem Value.pos (h : Value D f) : Checked D (fun x => 0 < f x) :=
  (Value.zero _).lt h

theorem Value.isZero (h : Value D f) : Checked D (fun x => f x = 0) :=
  h.eq (Value.zero _)


theorem Checked.branch [DecidablePred p] {S : Encoding Y} {u v : X → Y} (hp : Checked D p)
    (h : Fast D (S.pull u)) (g : Fast D (S.pull v)) :
    Fast D (S.pull (fun x => if p x then u x else v x)) := by
  have h₀ := Fast.pair (A:=.flag p) hp (h.pair g)
  apply h₀.after
  have h₁ := (Maps.pull S u).comp ((Maps.left (S.pull u) (S.pull v)).comp
    (Maps.right (.flag p) _))
  have h₂ := (Maps.pull S v).comp ((Maps.right (S.pull u) (S.pull v)).comp
    (Maps.right (.flag p) _))
  exact Maps.choose ((Test.flag p).comp (Maps.left _ _)) h₁ h₂

theorem Value.realize (h : Value D f) : Fast D ((Encoding.natural id).pull f) :=
  Fast.after h (Maps.natural (n:=id) (f:=f) (Natural.input f))

theorem Checked.realize (h : Checked D p) : Fast D ((Encoding.flag id).pull p) :=
  Fast.after h (Maps.flag (q:=id) (f:=p) (Test.flag p))

theorem Counter.realize (h : Counter D f) : Fast D ((Encoding.unary id).pull f) :=
  h.reads.after (Maps.unary (n:=id) (f:=f) (Count.unary f))

theorem Value.choose [DecidablePred p] (h : Value D f) (g' : Value D g) (hp : Checked D p) :
    Value D (fun x => if p x then f x else g x) :=
  (hp.branch h.realize g'.realize).stored ((Natural.input id).pull _)

theorem Checked.choose [DecidablePred p] {b : X → Prop}
    (h : Checked D b) (g' : Checked D q) (hp : Checked D p) :
    Checked D (fun x => if p x then b x else q x) :=
  (hp.branch h.realize g'.realize).checks ((Test.flag id).pull _)

theorem Counter.choose [DecidablePred p] (h : Counter D f) (g' : Counter D g) (hp : Checked D p) :
    Counter D (fun x => if p x then f x else g x) :=
  (hp.branch h.realize g'.realize).number ((Count.unary id).pull _)
    ((h.limit.add g'.limit).of_le fun x => by split <;> omega)

theorem Counter.succ (h : Counter D f) : Counter D (fun x => f x+1) :=
  h.reads.number (Count.unary f).inc (h.limit.add (.const _ 1))

theorem Counter.pred (h : Counter D f) : Counter D (fun x => f x-1) :=
  h.reads.number (Count.unary f).dec (h.limit.of_le fun _ => Nat.sub_le _ _)

theorem Counter.isZero (h : Counter D f) : Checked D (fun x => f x = 0) :=
  h.reads.checks (Count.unary f).eq_zero

theorem Counter.index (h : Counter D n) : Counter (D.scan n) Position.j :=
  .get ((Count.unary Position.j).comp (.right _ _))
    ((h.limit.pull (fun s => ((D.root n).same s).le)).of_le fun s => s.le)

open Position in
theorem Fast.iterate (S : Encoding Y) (u : X → ℕ → Y) (hn : Counter D n)
    (hi : Fast D (S.pull (fun x => u x 0)))
    (hs : Fast (D.state n S u) (S.pull (fun s => u s.x (s.j+1)))) :
    Fast D (S.pull (fun x => u x (n x))) := by
  let src := D.input.pair ((Encoding.unary n).pair (S.pull (fun x => u x 0)))
  let Q := (D.state n S u).input
  let P := Q.pair (.unary (fun s => n s.x-s.j))
  let tail := S.pull (fun s : Position n => u s.x (s.j+1))
  have hsrc : Fast D src := (Fast.self _).pair (hn.reads.pair hi)
  obtain ⟨t,⟨C,hC⟩,step⟩ := hs
  let T := fun l : ℕ => 2^(C*(l+1))
  have hstep : Computed Q (fun s => T (D.level s.x)) tail := step.mono hC
  have hst : Computed P (fun s => T (D.level s.x)) (P.pair tail) :=
    ((Maps.id P).computed _).pair (hstep.before (.left _ _))
  have h₀ : Maps P Q id := .left _ _
  have h₁ : Maps P (D.scan n).input id := (Maps.left _ _).comp h₀
  have h₂ : Maps P D.input Position.x :=
    (D.root n).input.comp h₁
  have h₃ : Count P Position.j :=
    (Count.unary _).comp ((Maps.right _ _).comp h₁)
  have h₄ : Count P (fun s => n s.x-s.j) :=
    (Count.unary _).comp (.right _ _)
  have hinit : Maps src P (start n) := by
    have a : Maps src D.input id := .left _ _
    have b : Count src n := (Count.unary _).comp ((Maps.left _ _).comp (.right _ _))
    have c : Maps src S (fun x => u x 0) :=
      (Maps.pull S _).comp ((Maps.right _ _).comp (.right _ _))
    exact Maps.both (Maps.both (Maps.both a (.unary (.const _ 0))) c) (.unary b)
  have htest : Test P stop := h₄.eq_zero.congr fun s => by
    have := s.le
    unfold stop
    omega
  have hnext : Maps ((P.pair tail).restrict (fun s => ¬s.stop)) P next := by
    let a : Active n → Position n := Subtype.val
    have b := Maps.pull (P.pair tail) a
    have c := (Maps.left _ _).comp b
    have d : Maps _ S (fun s : Active n => u s.val.x (s.val.j+1)) :=
      (Maps.pull S _).comp ((Maps.right _ _).comp b)
    have hd := h₂.comp c
    refine Maps.both (Maps.both (Maps.both hd (.unary (h₃.inc.comp c))) d)
      (.unary ?_)
    exact (h₄.dec.comp c).congr fun s => Nat.sub_sub ..
  have hout : Maps (P.pull (last n)) (S.pull (fun x => u x (n x))) id :=
    (D.slot n S u).comp (h₀.comp (Maps.pull P (last n)))
  have hf := Computed.repeat (fun x => T (D.level x)) P hinit htest
    ((hst.pull Subtype.val).after hnext) hout
  exact hsrc.seq (((Bound.scale _ C).add (.const _ 1)).mul hn.limit) hf

end ShortGCD.Acceleration.Local
