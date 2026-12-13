module

public import ShortGCD.RegisterProgram

@[expose] public section

/-! # Finite expressions for deterministic steps

Data registers admit only remainder, zero and comparison. Separate
unary counters admit successor, truncated predecessor and a zero test.
There is no conversion from a counter to a datum. We use real semantics
to describe displacements in the arithmetic part of the program.
-/

noncomputable section

namespace ShortGCD.Deterministic

inductive Kind
  | data
  | count
  deriving DecidableEq

open Kind

abbrev Val (k : Kind) : Type := match k with
  | data => ℝ
  | count => ℕ

structure Shape where
  slot : Kind → Type
  finite : ∀ k, Finite (slot k)

attribute [instance] Shape.finite

abbrev Env (S : Shape) := ∀ k, S.slot k → Val k

/-- Total extension by copying the dividend at a zero divisor. -/
def residue (x y : ℝ) : ℝ := x - ⌊x/y⌋₊*y

theorem residue_eq {x y z : ℝ} (q : ℕ) (he : z = x - q*y) (hn : 0 ≤ z)
    (hl : z < y) : residue x y = z := by
  have hy : 0 < y := hn.trans_lt hl
  have hx : 0 ≤ x := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hy.le]
  have hq : ⌊x/y⌋₊ = q := by
    apply (Nat.floor_eq_iff (div_nonneg hx hy.le)).mpr
    rw [le_div_iff₀ hy,div_lt_iff₀ hy]
    constructor <;> linarith
  rw [residue,hq,he]

theorem residue_nat (x y : ℕ) : residue x y = ↑(x%y) := by
  by_cases h : y = 0
  · simp [residue,h]
  apply residue_eq (x/y)
  · rw [eq_sub_iff_add_eq]
    exact_mod_cast (show x%y + x/y*y = x by rw [mul_comm _ y,Nat.mod_add_div])
  · positivity
  · exact_mod_cast Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- The last constructor selects its first alternative at zero. -/
inductive Expr (S : Shape) : Kind → Type
  | get {k : Kind} (i : S.slot k) : Expr S k
  | zero : Expr S data
  | rem (x y : Expr S data) : Expr S data
  | le (x y : Expr S data) : Expr S count
  | num : Expr S count
  | inc (x : Expr S count) : Expr S count
  | dec (x : Expr S count) : Expr S count
  | mux {k : Kind} (t : Expr S count) (a b : Expr S k) : Expr S k

abbrev Circuit (S T : Shape) := ∀ k, T.slot k → Expr S k

variable {S T U : Shape} {k : Kind}

def Expr.eval (u : Env S) : {k : Kind} → Expr S k → Val k
  | _, .get i => u _ i
  | _, .zero => (0:ℝ)
  | _, .rem x y => residue (x.eval u) (y.eval u)
  | _, .le x y => if (x.eval u : ℝ) ≤ y.eval u then (0:ℕ) else 1
  | _, .num => (0:ℕ)
  | _, .inc x => (x.eval u : ℕ)+1
  | _, .dec x => (x.eval u : ℕ)-1
  | _, .mux t a b => if (t.eval u : ℕ) = 0 then a.eval u else b.eval u

def Circuit.eval (c : Circuit S T) (u : Env S) : Env T :=
  fun k i => (c k i).eval u

def Expr.subst (c : Circuit S T) : {k : Kind} → Expr T k → Expr S k
  | _, .get i => c _ i
  | _, .zero => .zero
  | _, .rem x y => .rem (x.subst c) (y.subst c)
  | _, .le x y => .le (x.subst c) (y.subst c)
  | _, .num => .num
  | _, .inc x => .inc (x.subst c)
  | _, .dec x => .dec (x.subst c)
  | _, .mux t a b => .mux (t.subst c) (a.subst c) (b.subst c)

theorem Expr.eval_subst (c : Circuit S T) (u : Env S) (e : Expr T k) :
    (e.subst c).eval u = e.eval (c.eval u) := by
  induction e <;> simp_all only [Expr.subst,Expr.eval,Circuit.eval]

/-- An encoding need not record all the mathematical parameters of a state. -/
structure Encoding (X : Type) where
  shape : Shape
  store : X → Env shape

variable {X Y Z : Type} {A : Encoding X} {B : Encoding Y} {C : Encoding Z}

def Read (A : Encoding X) (f : X → Val k) : Prop :=
  ∃ e : Expr A.shape k, ∀ x, e.eval (A.store x) = f x

abbrev Datum (A : Encoding X) (f : X → ℝ) := Read (k:=data) A f
abbrev Count (A : Encoding X) (f : X → ℕ) := Read (k:=count) A f

def Test (A : Encoding X) (p : X → Prop) : Prop :=
  ∃ f : X → ℕ, Count A f ∧ ∀ x, f x = 0 ↔ p x

def Maps (A : Encoding X) (B : Encoding Y) (f : X → Y) : Prop :=
  ∀ (k : Kind) (i : B.shape.slot k), Read (k:=k) A fun x => B.store (f x) k i

def Encoding.pull (A : Encoding X) (f : Y → X) : Encoding Y :=
  ⟨A.shape,A.store ∘ f⟩

def Encoding.plain (S : Shape) : Encoding (Env S) := ⟨S,id⟩

def Encoding.restrict (A : Encoding X) (p : X → Prop) : Encoding (Subtype p) :=
  A.pull Subtype.val

theorem Read.get (A : Encoding X) (i : A.shape.slot k) :
    Read (k:=k) A (fun x => A.store x k i) := ⟨.get i,fun _ => rfl⟩

theorem Maps.id (A : Encoding X) : Maps A A id := fun _ i => Read.get A i

theorem Maps.pull (A : Encoding X) (f : Y → X) : Maps (A.pull f) A f := fun _ i => Read.get (A.pull f) i

theorem Maps.circuit {f : X → Y} (h : Maps A B f) :
    ∃ c : Circuit A.shape B.shape, ∀ x, c.eval (A.store x) = B.store (f x) := by
  unfold Maps Read at h
  choose c hc using h
  exact ⟨c,fun x => funext fun k => funext fun i => hc k i x⟩

theorem Maps.of_circuit {f : X → Y} (c : Circuit A.shape B.shape)
    (h : ∀ x, c.eval (A.store x) = B.store (f x)) : Maps A B f :=
  fun k i => ⟨c k i,fun x => congrFun (congrFun (h x) k) i⟩

theorem Read.comp {g : Y → Val k} {f : X → Y} (hg : Read B g) (hf : Maps A B f) :
    Read A (fun x => g (f x)) := by
  obtain ⟨c,hc⟩ := hf.circuit
  obtain ⟨e,he⟩ := hg
  exact ⟨e.subst c,fun x => by rw [Expr.eval_subst,hc,he]⟩

theorem Maps.comp {g : Y → Z} {f : X → Y} (hg : Maps B C g) (hf : Maps A B f) :
    Maps A C (fun x => g (f x)) := fun k i => (hg k i).comp hf

theorem Test.comp {q : Y → Prop} {f : X → Y} (hq : Test B q) (hf : Maps A B f) :
    Test A (fun x => q (f x)) := by
  obtain ⟨g,hg,h⟩ := hq
  exact ⟨_,hg.comp hf,fun x => h _⟩


variable {f g : X → Val k} {p q : X → Prop}

theorem Read.congr (h : Read A f) (he : ∀ x, f x = g x) : Read A g :=
  (funext he : f = g) ▸ h

theorem Test.congr (h : Test A p) (he : ∀ x, p x ↔ q x) : Test A q :=
  (funext (fun x => propext (he x)) : p = q) ▸ h

theorem Maps.congr {f g : X → Y} (h : Maps A B f) (he : ∀ x, f x = g x) : Maps A B g :=
  (funext he : f = g) ▸ h

theorem Read.pull (h : Read A f) (j : Y → X) : Read (A.pull j) (fun x => f (j x)) :=
  h.comp (.pull A j)

theorem Test.pull (h : Test A p) (j : Y → X) : Test (A.pull j) (fun x => p (j x)) :=
  h.comp (.pull A j)

theorem Read.restrict (h : Read A f) (p : X → Prop) : Read (A.restrict p) (fun x => f x) :=
  h.pull Subtype.val

theorem Test.restrict (h : Test A p) (q : X → Prop) : Test (A.restrict q) (fun x => p x) :=
  h.pull Subtype.val

theorem Test.split (h : Test A p) (h₁ : Read (A.restrict p) (fun x => f x))
    (h₂ : Read (A.restrict (fun x => ¬p x)) (fun x => f x)) : Read A f := by
  obtain ⟨u,⟨e,he⟩,hu⟩ := h
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  refine ⟨.mux e a b,fun x => ?_⟩
  change Expr A.shape k at a b
  change (if (e.eval (A.store x) : ℕ) = 0 then a.eval (A.store x) else b.eval (A.store x)) = f x
  rw [he]
  by_cases hp : p x
  · rw [ite_eq_left ((hu x).mpr hp)]
    exact ha ⟨x,hp⟩
  · rw [ite_eq_right (mt (hu x).mp hp)]
    exact hb ⟨x,hp⟩

theorem Test.maps {f : X → Y} (h : Test A p)
    (h₁ : Maps (A.restrict p) B (fun x => f x))
    (h₂ : Maps (A.restrict (fun x => ¬p x)) B (fun x => f x)) : Maps A B f :=
  fun k i => h.split (h₁ k i) (h₂ k i)

theorem Test.choose [DecidablePred p] (h : Test A p) (ha : Read A f) (hb : Read A g) :
    Read A (fun x => if p x then f x else g x) := by
  apply h.split
  · exact (ha.restrict _).congr fun x => (ite_eq_left x.property).symm
  · exact (hb.restrict _).congr fun x => (ite_eq_right x.property).symm

theorem Count.const (A : Encoding X) (n : ℕ) : Count A (fun _ => n) := by
  induction n with
  | zero => exact ⟨.num,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨e,h⟩ := ih
    exact ⟨.inc e,fun x => by rw [Expr.eval,h]⟩

theorem Count.inc {f : X → ℕ} (h : Count A f) : Count A (fun x => f x + 1) := by
  obtain ⟨e,he⟩ := h
  exact ⟨.inc e,fun x => by rw [Expr.eval,he]⟩

theorem Count.dec {f : X → ℕ} (h : Count A f) : Count A (fun x => f x - 1) := by
  obtain ⟨e,he⟩ := h
  exact ⟨.dec e,fun x => by rw [Expr.eval,he]⟩

theorem Count.eq_zero {f : X → ℕ} (h : Count A f) : Test A (fun x => f x = 0) :=
  ⟨f,h,fun _ => Iff.rfl⟩

theorem Datum.zero (A : Encoding X) : Datum A (fun _ => 0) := ⟨.zero,fun _ => rfl⟩

variable {a b c : X → ℝ}

theorem Datum.mod (ha : Datum A a) (hb : Datum A b) : Datum A (fun x => residue (a x) (b x)) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨.rem u v,fun x => by rw [Expr.eval,hu,hv]⟩

theorem Datum.rem (ha : Datum A a) (hb : Datum A b) (m : X → ℕ)
    (he : ∀ x, c x = a x - m x * b x) (hn : ∀ x, 0 ≤ c x) (hl : ∀ x, c x < b x) :
    Datum A c := (ha.mod hb).congr fun x => residue_eq _ (he x) (hn x) (hl x)

theorem Datum.diff (ha : Datum A a) (hb : Datum A b)
    (he : ∀ x, c x = a x - b x) (hn : ∀ x, 0 ≤ c x) (hl : ∀ x, c x < b x) :
    Datum A c := ha.rem hb (fun _ => 1) (fun x => by simpa using he x) hn hl

theorem Datum.le (ha : Datum A a) (hb : Datum A b) : Test A (fun x => a x ≤ b x) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨_,⟨.le u v,fun _ => rfl⟩,fun x => by simp [Expr.eval,hu,hv]⟩


theorem Test.toCount [DecidablePred p] (h : Test A p) :
    Count A (fun x => if p x then 0 else 1) :=
  h.choose (Count.const A 0) (Count.const A 1)

theorem Test.of_count [DecidablePred p] (h : Count A (fun x => if p x then 0 else 1)) :
    Test A p := ⟨_,h,by simp⟩

theorem Test.not (h : Test A p) : Test A (fun x => ¬p x) := by
  classical
  exact ⟨_,h.choose (Count.const A 1) (Count.const A 0),by simp⟩

theorem Test.and (h : Test A p) (g : Test A q) : Test A (fun x => p x ∧ q x) := by
  classical
  exact ⟨_,h.choose g.toCount (Count.const A 1),by intro x; by_cases h : p x <;> simp [h]⟩

theorem Test.or (h : Test A p) (g : Test A q) : Test A (fun x => p x ∨ q x) := by
  exact (h.not.and g.not).not.congr (fun _ => by tauto)

theorem Test.cases (h : Test A p)
    (h₁ : Test (A.restrict p) (fun x => q x))
    (h₂ : Test (A.restrict (fun x => ¬p x)) (fun x => q x)) : Test A q := by
  classical
  exact .of_count (h.split h₁.toCount h₂.toCount)

theorem Datum.lt (ha : Datum A a) (hb : Datum A b) : Test A (fun x => a x < b x) :=
  (hb.le ha).not.congr fun _ => not_le

theorem Datum.eq (ha : Datum A a) (hb : Datum A b) : Test A (fun x => a x = b x) :=
  ((ha.le hb).and (hb.le ha)).congr fun _ => le_antisymm_iff.symm

abbrev Natural (A : Encoding X) (f : X → ℕ) := Datum A (fun x => f x)

namespace Natural

variable {a b : X → ℕ}

theorem zero (A : Encoding X) : Natural A (fun _ => 0) := by
  simpa [Natural] using Datum.zero A

theorem mod (ha : Natural A a) (hb : Natural A b) : Natural A (fun x => a x % b x) :=
  (Datum.mod ha hb).congr fun _ => residue_nat _ _

theorem le (ha : Natural A a) (hb : Natural A b) : Test A (fun x => a x ≤ b x) :=
  (Datum.le ha hb).congr fun x => by simp

theorem lt (ha : Natural A a) (hb : Natural A b) : Test A (fun x => a x < b x) :=
  (Datum.lt ha hb).congr fun x => by simp

theorem eq (ha : Natural A a) (hb : Natural A b) : Test A (fun x => a x = b x) :=
  (Datum.eq ha hb).congr fun x => by simp

theorem eq_zero (ha : Natural A a) : Test A (fun x => a x = 0) := Natural.eq ha (.zero _)
theorem pos (ha : Natural A a) : Test A (fun x => 0 < a x) := Natural.lt (.zero _) ha

end Natural

/-! ## Combinations of interfaces -/

def Shape.join (S T : Shape) : Shape :=
  ⟨fun k => S.slot k ⊕ T.slot k,fun _ => inferInstance⟩

def Encoding.prod (A : Encoding X) (B : Encoding Y) : Encoding (X × Y) where
  shape := A.shape.join B.shape
  store := fun x k => Sum.elim (A.store x.1 k) (B.store x.2 k)

def Encoding.pair (A B : Encoding X) : Encoding X :=
  (A.prod B).pull (fun x => (x,x))

theorem Maps.fst (A : Encoding X) (B : Encoding Y) : Maps (A.prod B) A Prod.fst :=
  fun _ i => Read.get (A.prod B) (Sum.inl i)

theorem Maps.snd (A : Encoding X) (B : Encoding Y) : Maps (A.prod B) B Prod.snd :=
  fun _ i => Read.get (A.prod B) (Sum.inr i)

theorem Maps.left (A B : Encoding X) : Maps (A.pair B) A _root_.id :=
  fun _ i => Read.get (A.pair B) (Sum.inl i)

theorem Maps.right (A B : Encoding X) : Maps (A.pair B) B _root_.id :=
  fun _ i => Read.get (A.pair B) (Sum.inr i)

theorem Maps.pair {f : X → Y} {g : X → Z} (hf : Maps A B f) (hg : Maps A C g) :
    Maps A (B.prod C) (fun x => (f x,g x)) := by
  intro k i
  rcases i with i|i
  · exact hf k i
  · exact hg k i

theorem Maps.both {D : Encoding Y} {f : X → Y} (hf : Maps A B f) (hg : Maps A D f) :
    Maps A (B.pair D) f := hf.pair hg

theorem Maps.store {f : X → Y} (h : Maps A B f) :
    Maps A (.plain B.shape) (fun x => B.store (f x)) := h

theorem Maps.unpack {f : X → Y} (h : Maps A (.plain B.shape) (fun x => B.store (f x))) :
    Maps A B f := h

theorem Maps.unpull {D : Encoding Z} {f : X → Y} {g : Y → Z} (h : Maps A D (fun x => g (f x))) :
    Maps A (D.pull g) f := h

theorem Circuit.maps (c : Circuit S T) :
    Maps (.plain S) (.plain T) c.eval := fun k i => ⟨c k i, fun _ => rfl⟩

theorem Maps.realize {f : X → Y} (h : Maps A B f) :
    ∃ g, Maps (.plain A.shape) (.plain B.shape) g ∧ ∀ x, g (A.store x) = B.store (f x) := by
  obtain ⟨c,hc⟩ := h.circuit
  exact ⟨c.eval,c.maps,hc⟩

theorem Test.realize (h : Test A p) :
    ∃ t, Test (.plain A.shape) t ∧ ∀ x, t (A.store x) ↔ p x := by
  obtain ⟨u,⟨e,he⟩,hu⟩ := h
  exact ⟨fun s => (e.eval s : ℕ) = 0,⟨_,⟨e,fun _ => rfl⟩,fun _ => Iff.rfl⟩,
    fun x => by dsimp; rw [he,hu]⟩

theorem Read.realize (h : Read A f) :
    ∃ u, Read (.plain A.shape) u ∧ ∀ x, u (A.store x) = f x := by
  obtain ⟨e,he⟩ := h
  exact ⟨fun s => e.eval s,⟨e,fun _ => rfl⟩,he⟩

theorem Maps.choose {f g : X → Y} [DecidablePred p] (h : Test A p)
    (ha : Maps A B f) (hb : Maps A B g) : Maps A B (fun x => if p x then f x else g x) := by
  apply h.maps
  · exact (ha.comp (Maps.pull _ Subtype.val)).congr fun x => (ite_eq_left x.property).symm
  · exact (hb.comp (Maps.pull _ Subtype.val)).congr fun x => (ite_eq_right x.property).symm

/-- A finite tuple with names for both sorts of registers. -/
def Shape.mkPair (I J : Type) [Finite I] [Finite J] : Shape where
  slot := fun k => match k with
    | data => I
    | count => J
  finite := by intro k; cases k <;> assumption

def Encoding.mkPair {I J : Type} [Finite I] [Finite J] (d : I → X → ℝ) (c : J → X → ℕ) :
    Encoding X where
  shape := .mkPair I J
  store := fun x k => match k with
    | data => fun i => d i x
    | count => fun i => c i x

variable {I J : Type} [Finite I] [Finite J] {d : I → Y → ℝ} {c : J → Y → ℕ}

theorem Datum.input (i : I) : Datum (Encoding.mkPair d c) (d i) :=
  Read.get (k:=data) (Encoding.mkPair d c) i

theorem Count.input (i : J) : Count (Encoding.mkPair d c) (c i) :=
  Read.get (k:=count) (Encoding.mkPair d c) i

theorem Maps.tuple {f : X → Y} (hd : ∀ i, Datum A fun x => d i (f x))
    (hc : ∀ i, Count A fun x => c i (f x)) : Maps A (.mkPair d c) f := by
  intro k i
  cases k
  · exact hd i
  · exact hc i

def Encoding.unary (f : X → ℕ) := Encoding.mkPair (I:=Empty) Empty.elim (fun _ : Unit => f)
def Encoding.scalar (f : X → ℝ) := Encoding.mkPair (fun _ : Unit => f) (J:=Empty) Empty.elim
def Encoding.natural (f : X → ℕ) := Encoding.scalar (fun x => f x)
def Encoding.flag (p : X → Prop) : Encoding X := by
  classical
  exact Encoding.unary (fun x => if p x then 0 else 1)

theorem Count.unary (f : X → ℕ) : Count (.unary f) f := Count.input (c:=fun _ : Unit => f) ()
theorem Datum.scalar (f : X → ℝ) : Datum (.scalar f) f := Datum.input (d:=fun _ : Unit => f) ()
theorem Natural.input (f : X → ℕ) : Natural (.natural f) f := Datum.scalar _
theorem Test.flag (p : X → Prop) : Test (.flag p) p := by
  classical
  exact Test.of_count (Count.unary _)

theorem Maps.unary {f : X → Y} {n : Y → ℕ} (h : Count A (fun x => n (f x))) :
    Maps A (.unary n) f := Maps.tuple (fun i => i.elim) (fun _ => h)

theorem Maps.scalar {f : X → Y} {n : Y → ℝ} (h : Datum A (fun x => n (f x))) :
    Maps A (.scalar n) f := Maps.tuple (fun _ => h) (fun j => j.elim)

theorem Maps.natural {f : X → Y} {n : Y → ℕ} (h : Natural A (fun x => n (f x))) :
    Maps A (.natural n) f := Maps.scalar h

theorem Maps.flag {f : X → Y} {q : Y → Prop} (h : Test A (fun x => q (f x))) :
    Maps A (.flag q) f := by
  classical
  exact Maps.unary h.toCount

end ShortGCD.Deterministic
