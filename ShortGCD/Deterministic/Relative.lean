module

public import ShortGCD.Deterministic.Computed
public import ShortGCD.Deterministic.Growth

@[expose] public section

/-! # Computations with a bound depending on one parameter

At a fixed level the search must be bounded independently of the
input integers. An elementary function of the level suffices.
This file supplies closure rules for computations with that property.
The level is a semantic parameter. Reading it requires a register.
-/

noncomputable section

namespace ShortGCD.Deterministic

open scoped Classical

structure Domain (X : Type) where
  input : Encoding X
  level : X → ℕ

variable {X Y Z : Type} {D : Domain X} {E : Domain Y}
  {A B C : Encoding X} {f g n : X → ℕ} {p q : X → Prop}

def Relative (D : Domain X) (A : Encoding X) : Prop :=
  ∃ T : ℕ → ℕ, Elementary T ∧ Computed D.input (fun x => T (D.level x)) A

def Limited (D : Domain X) (n : X → ℕ) : Prop :=
  ∃ T : ℕ → ℕ, Elementary T ∧ ∀ x, n x ≤ T (D.level x)

structure Number (D : Domain X) (n : X → ℕ) : Prop where
  reads : Relative D (.unary n)
  limit : Limited D n

def Stored (D : Domain X) (n : X → ℕ) := Relative D (.natural n)

def Checks (D : Domain X) (p : X → Prop) := Relative D (.flag p)

structure Refines (E : Domain Y) (D : Domain X) (q : Y → X) : Prop where
  input : Maps E.input D.input q
  same : ∀ y, D.level (q y) = E.level y

theorem Relative.run (h : Relative D B) :
    ∃ (m : Routine D.input.shape B.shape) (T : ℕ → ℕ),
      Elementary T ∧ ∀ x, m.Runs (D.input.store x) (T (D.level x)) (B.store x) := by
  obtain ⟨t,et,h⟩ := h
  obtain ⟨m,K,_,hm⟩ := h.run
  exact ⟨m,fun n => K*t n,(Elementary.const K).mul et,hm⟩

theorem Relative.of_run (m : Routine D.input.shape B.shape) (T : ℕ → ℕ)
    (e : Elementary T) (h : ∀ x, m.Runs (D.input.store x) (T (D.level x)) (B.store x)) :
    Relative D B :=
  ⟨T,e,.of_run m 1 Nat.one_pos (fun x => by rw [Nat.one_mul]; exact h x)⟩

theorem Computed.relative (h : Computed A n B) (hi : Maps D.input A id) (hn : Limited D n) :
    Relative D B := by
  obtain ⟨T,eT,hT⟩ := hn
  exact ⟨T,eT,(h.before hi).mono hT⟩

theorem Relative.of_maps (h : Maps D.input A id) : Relative D A :=
  ⟨fun _ => 0,.const _,h.computed _⟩

theorem Relative.self (D : Domain X) : Relative D D.input := .of_maps (.id _)

theorem Relative.after (h : Relative D A) (g : Maps A B id) : Relative D B := by
  obtain ⟨T,eT,h⟩ := h
  exact ⟨T,eT,h.after g⟩

theorem Relative.pair (h : Relative D A) (g : Relative D B) : Relative D (A.pair B) := by
  obtain ⟨T,eT,h⟩ := h
  obtain ⟨S,eS,g⟩ := g
  exact ⟨fun n => T n+S n,eT.add eS,(h.mono (fun _ => Nat.le_add_right _ _)).pair
    (g.mono (fun _ => Nat.le_add_left _ _))⟩

theorem Relative.collect {I : Type} [Finite I] {F : I → Encoding X}
    (h : ∀ i, Relative D (F i)) : Relative D (.vector F) := by
  let _ := Fintype.ofFinite I
  choose T eT hT using h
  refine ⟨fun n => Finset.univ.sup (fun i => T i n),.sup _ eT,.collect (fun i => (hT i).mono ?_)⟩
  exact fun x => Finset.le_sup (f:=fun j => T j (D.level x)) (Finset.mem_univ i)

theorem Refines.comp {F : Domain Z} {u : Y → X} {v : Z → Y}
    (h : Refines E D u) (g : Refines F E v) : Refines F D (fun z => u (v z)) :=
  ⟨h.input.comp g.input,fun z => (h.same _).trans (g.same z)⟩

theorem Relative.pull {u : Y → X} (h : Relative D A) (hu : Refines E D u) :
    Relative E (A.pull u) := by
  obtain ⟨T,eT,h⟩ := h
  refine ⟨T,eT,((h.pull u).before hu.input).mono ?_⟩
  intro y
  rw [hu.same]

theorem Limited.pull {u : Y → X} (h : Limited D n) (hu : Refines E D u) :
    Limited E (fun y => n (u y)) := by
  obtain ⟨T,eT,hT⟩ := h
  exact ⟨T,eT,fun y => by rw [← hu.same]; exact hT _⟩

theorem Number.pull {u : Y → X} (h : Number D n) (hu : Refines E D u) :
    Number E (fun y => n (u y)) := ⟨(h.reads.pull hu).after (.unary ((Count.unary n).pull u)),h.limit.pull hu⟩

theorem Stored.pull {u : Y → X} (h : Stored D n) (hu : Refines E D u) :
    Stored E (fun y => n (u y)) :=
  (Relative.pull h hu).after (.natural ((Natural.input n).pull u))

theorem Checks.pull {u : Y → X} (h : Checks D p) (hu : Refines E D u) :
    Checks E (fun y => p (u y)) :=
  (Relative.pull h hu).after (.flag ((Test.flag p).pull u))

theorem Relative.stored (h : Relative D A) (hf : Natural A f) : Stored D f :=
  h.after (.natural hf)
theorem Relative.checks (h : Relative D A) (hp : Test A p) : Checks D p :=
  h.after (.flag hp)
theorem Relative.number (h : Relative D A) (hf : Count A f) (hl : Limited D f) : Number D f :=
  ⟨h.after (.unary hf),hl⟩

theorem Stored.get (h : Natural D.input f) : Stored D f := (Relative.self _).stored h
theorem Checks.get (h : Test D.input p) : Checks D p := (Relative.self _).checks h
theorem Number.get (h : Count D.input f) (hl : Limited D f) : Number D f :=
  (Relative.self _).number h hl

theorem Number.const (D : Domain X) (k : ℕ) : Number D (fun _ => k) :=
  .get (.const _ k) ⟨fun _ => k,.const _,fun _ => le_rfl⟩

theorem Stored.zero (D : Domain X) : Stored D (fun _ => 0) := .get (.zero _)

theorem Checks.trivial (D : Domain X) (p : Prop) : Checks D (fun _ => p) :=
  .get ⟨_,Count.const _ (if p then 0 else 1),by intro x; split <;> simp_all⟩

theorem Checks.congr (h : Checks D p) (he : ∀ x, p x ↔ q x) : Checks D q :=
  (funext fun x => propext (he x) : p = q) ▸ h

theorem Stored.congr (h : Stored D f) (he : ∀ x, f x = g x) : Stored D g :=
  (funext he : f = g) ▸ h

theorem Number.congr (h : Number D f) (he : ∀ x, f x = g x) : Number D g :=
  (funext he : f = g) ▸ h

theorem Checks.not (h : Checks D p) : Checks D (fun x => ¬p x) :=
  Relative.checks h (Test.flag p).not

theorem Checks.two (h : Checks D p) (k : Checks D q) :
    Relative D ((Encoding.flag p).pair (.flag q)) := Relative.pair h k

theorem Checks.and (h : Checks D p) (k : Checks D q) : Checks D (fun x => p x ∧ q x) :=
  (h.two k).checks (((Test.flag p).comp (.left _ _)).and ((Test.flag q).comp (.right _ _)))

theorem Checks.or (h : Checks D p) (k : Checks D q) : Checks D (fun x => p x ∨ q x) :=
  (h.two k).checks (((Test.flag p).comp (.left _ _)).or ((Test.flag q).comp (.right _ _)))

theorem Checks.imp (h : Checks D p) (k : Checks D q) : Checks D (fun x => p x → q x) :=
  (h.not.or k).congr (fun x => or_iff_not_imp_left.trans (by simp))

theorem Stored.two (h : Stored D f) (k : Stored D g) :
    Relative D ((Encoding.natural f).pair (.natural g)) := Relative.pair h k

theorem Stored.mod (h : Stored D f) (k : Stored D g) : Stored D (fun x => f x % g x) :=
  (h.two k).stored (Natural.mod ((Natural.input f).comp (.left _ _))
    ((Natural.input g).comp (.right _ _)))

theorem Stored.le (h : Stored D f) (k : Stored D g) : Checks D (fun x => f x ≤ g x) :=
  (h.two k).checks (Natural.le ((Natural.input f).comp (.left _ _))
    ((Natural.input g).comp (.right _ _)))

theorem Stored.lt (h : Stored D f) (k : Stored D g) : Checks D (fun x => f x < g x) :=
  (h.two k).checks (Natural.lt ((Natural.input f).comp (.left _ _))
    ((Natural.input g).comp (.right _ _)))

theorem Stored.eq (h : Stored D f) (k : Stored D g) : Checks D (fun x => f x = g x) :=
  (h.two k).checks (Natural.eq ((Natural.input f).comp (.left _ _))
    ((Natural.input g).comp (.right _ _)))

theorem Stored.pos (h : Stored D f) : Checks D (fun x => 0 < f x) :=
  (Stored.zero _).lt h

theorem Stored.isZero (h : Stored D f) : Checks D (fun x => f x = 0) :=
  h.eq (Stored.zero _)


theorem Checks.branch [DecidablePred p] {S : Encoding Y} {u v : X → Y} (hp : Checks D p)
    (h : Relative D (S.pull u)) (g : Relative D (S.pull v)) :
    Relative D (S.pull (fun x => if p x then u x else v x)) := by
  have h₀ := Relative.pair (A:=.flag p) hp (h.pair g)
  apply h₀.after
  have h₁ := (Maps.pull S u).comp ((Maps.left (S.pull u) (S.pull v)).comp
    (Maps.right (.flag p) _))
  have h₂ := (Maps.pull S v).comp ((Maps.right (S.pull u) (S.pull v)).comp
    (Maps.right (.flag p) _))
  exact Maps.choose ((Test.flag p).comp (Maps.left _ _)) h₁ h₂

theorem Stored.realize (h : Stored D f) : Relative D ((Encoding.natural id).pull f) :=
  Relative.after h (Maps.natural (n:=id) (f:=f) (Natural.input f))

theorem Checks.realize (h : Checks D p) : Relative D ((Encoding.flag id).pull p) :=
  Relative.after h (Maps.flag (q:=id) (f:=p) (Test.flag p))

theorem Number.realize (h : Number D f) : Relative D ((Encoding.unary id).pull f) :=
  h.reads.after (Maps.unary (n:=id) (f:=f) (Count.unary f))

theorem Stored.choose [DecidablePred p] (h : Stored D f) (g' : Stored D g) (hp : Checks D p) :
    Stored D (fun x => if p x then f x else g x) :=
  (hp.branch h.realize g'.realize).stored ((Natural.input id).pull _)

theorem Checks.choose [DecidablePred p] {b : X → Prop}
    (h : Checks D b) (g' : Checks D q) (hp : Checks D p) :
    Checks D (fun x => if p x then b x else q x) :=
  (hp.branch h.realize g'.realize).checks ((Test.flag id).pull _)

theorem Number.choose [DecidablePred p] (h : Number D f) (g' : Number D g) (hp : Checks D p) :
    Number D (fun x => if p x then f x else g x) := by
  obtain ⟨t,et,ht⟩ := h.limit
  obtain ⟨u,eu,hu⟩ := g'.limit
  refine (hp.branch h.realize g'.realize).number ((Count.unary id).pull _) ⟨fun i => t i+u i,et.add eu,?_⟩
  intro x
  have := ht x
  have := hu x
  dsimp only
  split <;> omega

theorem Number.succ (h : Number D f) : Number D (fun x => f x+1) := by
  obtain ⟨t,et,ht⟩ := h.limit
  exact h.reads.number (Count.unary f).inc ⟨fun i => t i+1,et.add (.const 1),fun x => Nat.succ_le_succ (ht x)⟩

theorem Number.pred (h : Number D f) : Number D (fun x => f x-1) := by
  obtain ⟨t,et,ht⟩ := h.limit
  exact h.reads.number (Count.unary f).dec ⟨t,et,fun x => (Nat.sub_le _ _).trans (ht x)⟩

theorem Number.isZero (h : Number D f) : Checks D (fun x => f x = 0) :=
  h.reads.checks (Count.unary f).eq_zero

def Domain.extra (D : Domain X) (A : Encoding X) : Domain X := ⟨D.input.pair A,D.level⟩

theorem Domain.link (D : Domain X) (A : Encoding X) : Refines (D.extra A) D id :=
  ⟨.left _ _,fun _ => rfl⟩

theorem Domain.access (D : Domain X) (A : Encoding X) : Relative (D.extra A) A :=
  .of_maps (.right _ _)

def Domain.scan (D : Domain X) (n : X → ℕ) : Domain (Position n) :=
  ⟨(D.input.pull Position.x).pair (.unary Position.j),fun s => D.level s.x⟩

theorem Domain.root (D : Domain X) (n : X → ℕ) : Refines (D.scan n) D Position.x :=
  ⟨(Maps.pull _ _).comp (.left _ _),fun _ => rfl⟩

theorem Number.index (h : Number D n) : Number (D.scan n) Position.j := by
  obtain ⟨T,eT,hT⟩ := h.limit
  exact .get ((Count.unary Position.j).comp (.right _ _)) ⟨T,eT,fun s => s.le.trans (hT _)⟩

def Domain.state (D : Domain X) (n : X → ℕ) (S : Encoding Y) (u : X → ℕ → Y) :=
  (D.scan n).extra (S.pull (fun s => u s.x s.j))

theorem Domain.back (D : Domain X) (n : X → ℕ) (S : Encoding Y) (u : X → ℕ → Y) :
    Refines (D.state n S u) (D.scan n) id := Domain.link _ _

theorem Domain.original (D : Domain X) (n : X → ℕ) (S : Encoding Y) (u : X → ℕ → Y) :
    Refines (D.state n S u) D Position.x := (D.root n).comp (D.back n S u)

theorem Domain.slot (D : Domain X) (n : X → ℕ) (S : Encoding Y) (u : X → ℕ → Y) :
    Maps (D.state n S u).input S (fun s => u s.x s.j) :=
  (Maps.pull S _).comp (.right _ _)



namespace Position

variable (t : X → ℕ)

def paid (n : X → ℕ) (s : Position n) (i : ℕ) (u : Position n) :=
  ∃ h : ¬s.stop, i = t s.x ∧ next ⟨s,h⟩ = u

theorem paid_complete (s : Position n) :
    Until stop (paid t n) s ((t s.x+1)*(n s.x - s.j)) (last n s.x) := by
  suffices ∀ (i : ℕ) (s : Position n), i+s.j = n s.x →
      Until stop (paid t n) s ((t s.x+1)*i) (last n s.x) from
    this _ s (Nat.sub_add_cancel s.le)
  intro i
  induction i with
  | zero =>
    rintro ⟨x,j,hj⟩ h
    change 0+j = n x at h
    rw [Nat.zero_add] at h
    subst j
    rw [Nat.mul_zero]
    exact .stop rfl
  | succ i ih =>
    intro u hu
    have hh : ¬u.stop := by unfold stop; omega
    rw [Nat.mul_succ,Nat.add_comm]
    exact .more hh (y:=next ⟨u,hh⟩) ⟨hh,rfl,rfl⟩ (ih _ (by simp only [next]; omega))

end Position

open Position in
theorem Computed.repeat (t : X → ℕ) (P : Encoding (Position n)) (hi : Maps A P (start n))
    (ht : Test P stop)
    (hs : Computed (P.restrict (fun s => ¬stop s)) (fun s => t s.val.x) (P.pull next))
    (ho : Maps (P.pull (last n)) B id) : Computed A (fun x => (t x+1)*n x) B := by
  have hb : Implements P P (paid t n) := by
    obtain ⟨m,K,hK,hm⟩ := hs.run
    refine ⟨m,K,hK,?_⟩
    rintro s _ _ ⟨h,rfl,rfl⟩
    exact hm ⟨s,h⟩
  have hr := (hb.loop ht).before (Q:=fun x i s => Until stop (paid t n) (start n x) i s)
    hi (fun _ _ _ h => h)
  have hf : Computed A (fun x => (t x+1)*n x) (P.pull (last n)) := by
    obtain ⟨m,K,hK,hm⟩ := hr
    exact .of_run m K hK fun x => hm (paid_complete t (start n x))
  exact hf.after ho

open Position in
theorem Relative.iterate (S : Encoding Y) (u : X → ℕ → Y) (hn : Number D n)
    (hi : Relative D (S.pull (fun x => u x 0)))
    (hs : Relative (D.state n S u) (S.pull (fun s => u s.x (s.j+1)))) :
    Relative D (S.pull (fun x => u x (n x))) := by
  let src := D.input.pair ((Encoding.unary n).pair (S.pull (fun x => u x 0)))
  let Q := (D.state n S u).input
  let P := Q.pair (.unary (fun s => n s.x-s.j))
  let tail := S.pull (fun s : Position n => u s.x (s.j+1))
  have hsrc : Relative D src := (Relative.self _).pair (hn.reads.pair hi)
  obtain ⟨T,eT,hstep⟩ := hs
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
  obtain ⟨B,eB,hB⟩ := hn.limit
  obtain ⟨F,eF,hF⟩ := hsrc
  refine ⟨fun i => F i+(T i+1)*B i,eF.add ((eT.add (.const 1)).mul eB),
    (hF.mono (fun x => Nat.le_add_right _ _)).seq
    (hf.mono (fun x => ?_))⟩
  exact (Nat.mul_le_mul_left _ (hB x)).trans (Nat.le_add_left _ _)


end ShortGCD.Deterministic
