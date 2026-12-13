module

public import ShortGCD.Acceleration.Growth

@[expose] public section

/-! # Auxiliary integer circuits

Each circuit has fixed size, with addition, truncated subtraction,
zero tests and the constants zero and one. The packet construction
below will implement these operations using remainders.
-/

noncomputable section

namespace ShortGCD.Acceleration.Binary

open scoped Classical

structure Shape where
  slot : Type
  finite : Finite slot

attribute [instance] Shape.finite

abbrev Env (S : Shape) := S.slot → ℕ

inductive Expr (S : Shape)
  | get (i : S.slot)
  | zero
  | one
  | add (x y : Expr S)
  | sub (x y : Expr S)
  | mux (t a b : Expr S)

abbrev Circuit (S T : Shape) := T.slot → Expr S

variable {S T U : Shape}

def Expr.eval (u : Env S) : Expr S → ℕ
  | .get i => u i
  | .zero => 0
  | .one => 1
  | .add x y => x.eval u + y.eval u
  | .sub x y => x.eval u - y.eval u
  | .mux t a b => if t.eval u = 0 then a.eval u else b.eval u

def Circuit.eval (c : Circuit S T) (u : Env S) : Env T :=
  fun i => (c i).eval u

def Expr.subst (c : Circuit S T) : Expr T → Expr S
  | .get i => c i
  | .zero => .zero
  | .one => .one
  | .add x y => .add (x.subst c) (y.subst c)
  | .sub x y => .sub (x.subst c) (y.subst c)
  | .mux t a b => .mux (t.subst c) (a.subst c) (b.subst c)

theorem Expr.eval_subst (c : Circuit S T) (u : Env S) (e : Expr T) :
    (e.subst c).eval u = e.eval (c.eval u) := by
  induction e <;> simp_all only [Expr.subst,Expr.eval,Circuit.eval]

/-- An encoding need not record all the mathematical parameters of a state. -/
structure Encoding (X : Type) where
  shape : Shape
  store : X → Env shape

variable {X Y Z : Type} {A : Encoding X} {B : Encoding Y} {C : Encoding Z}

def Read (A : Encoding X) (f : X → ℕ) : Prop :=
  ∃ e : Expr A.shape, ∀ x, e.eval (A.store x) = f x

def Test (A : Encoding X) (p : X → Prop) : Prop :=
  ∃ f : X → ℕ, Read A f ∧ ∀ x, f x = 0 ↔ p x

def Maps (A : Encoding X) (B : Encoding Y) (f : X → Y) : Prop :=
  ∀ (i : B.shape.slot), Read A fun x => B.store (f x) i

def Encoding.pull (A : Encoding X) (f : Y → X) : Encoding Y :=
  ⟨A.shape,A.store ∘ f⟩

def Encoding.plain (S : Shape) : Encoding (Env S) := ⟨S,id⟩

def Encoding.restrict (A : Encoding X) (p : X → Prop) : Encoding (Subtype p) :=
  A.pull Subtype.val

theorem Read.get (A : Encoding X) (i : A.shape.slot) :
    Read A (fun x => A.store x i) := ⟨.get i,fun _ => rfl⟩

theorem Maps.id (A : Encoding X) : Maps A A id := fun i => Read.get A i

theorem Maps.pull (A : Encoding X) (f : Y → X) : Maps (A.pull f) A f := fun i => Read.get (A.pull f) i

theorem Maps.circuit {f : X → Y} (h : Maps A B f) :
    ∃ c : Circuit A.shape B.shape, ∀ x, c.eval (A.store x) = B.store (f x) := by
  unfold Maps Read at h
  choose c hc using h
  exact ⟨c,fun x => funext fun i => hc i x⟩

theorem Maps.of_circuit {f : X → Y} (c : Circuit A.shape B.shape)
    (h : ∀ x, c.eval (A.store x) = B.store (f x)) : Maps A B f :=
  fun i => ⟨c i,fun x => congrFun (h x) i⟩

theorem Read.comp {g : Y → ℕ} {f : X → Y} (hg : Read B g) (hf : Maps A B f) :
    Read A (fun x => g (f x)) := by
  obtain ⟨c,hc⟩ := hf.circuit
  obtain ⟨e,he⟩ := hg
  exact ⟨e.subst c,fun x => by rw [Expr.eval_subst,hc,he]⟩

theorem Maps.comp {g : Y → Z} {f : X → Y} (hg : Maps B C g) (hf : Maps A B f) :
    Maps A C (fun x => g (f x)) := fun i => (hg i).comp hf

theorem Test.comp {q : Y → Prop} {f : X → Y} (hq : Test B q) (hf : Maps A B f) :
    Test A (fun x => q (f x)) := by
  obtain ⟨g,hg,h⟩ := hq
  exact ⟨_,hg.comp hf,fun x => h _⟩


variable {f g : X → ℕ} {p q : X → Prop}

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


theorem Read.add (h : Read A f) (k : Read A g) : Read A (fun x => f x+g x) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨.add u v,fun x => by rw [Expr.eval,hu,hv]⟩

theorem Read.sub (h : Read A f) (k : Read A g) : Read A (fun x => f x-g x) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := k
  exact ⟨.sub u v,fun x => by rw [Expr.eval,hu,hv]⟩

theorem Read.const (A : Encoding X) (n : ℕ) : Read A (fun _ => n) := by
  induction n with
  | zero => exact ⟨.zero,fun _ => rfl⟩
  | succ n ih => exact ih.add ⟨.one,fun _ => rfl⟩

theorem Read.eq_zero (h : Read A f) : Test A (fun x => f x = 0) :=
  ⟨f,h,fun _ => Iff.rfl⟩

theorem Read.le (h : Read A f) (k : Read A g) : Test A (fun x => f x ≤ g x) :=
  (h.sub k).eq_zero.congr fun _ => Nat.sub_eq_zero_iff_le

theorem Test.choose [DecidablePred p] (h : Test A p) (ha : Read A f) (hb : Read A g) :
    Read A (fun x => if p x then f x else g x) := by
  obtain ⟨u,⟨e,he⟩,hu⟩ := h
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  refine ⟨.mux e a b,fun x => ?_⟩
  simp only [Expr.eval,he,hu,ha,hb]

theorem Test.flagVal [DecidablePred p] (h : Test A p) :
    Read A (fun x => if p x then 0 else 1) :=
  h.choose (Read.const A 0) (Read.const A 1)

theorem Test.of_flag [DecidablePred p] (h : Read A (fun x => if p x then 0 else 1)) :
    Test A p := ⟨_,h,by simp⟩

theorem Test.not (h : Test A p) : Test A (fun x => ¬p x) := by
  classical
  exact ⟨_,h.choose (Read.const A 1) (Read.const A 0),by simp⟩

theorem Test.and (h : Test A p) (g : Test A q) : Test A (fun x => p x ∧ q x) := by
  classical
  exact ⟨_,h.choose g.flagVal (Read.const A 1),by intro x; by_cases h : p x <;> simp [h]⟩


theorem Read.eq (h : Read A f) (k : Read A g) : Test A (fun x => f x = g x) :=
  ((h.le k).and (k.le h)).congr fun _ => le_antisymm_iff.symm

def Shape.join (S T : Shape) : Shape := ⟨S.slot ⊕ T.slot,inferInstance⟩

def Encoding.prod (A : Encoding X) (B : Encoding Y) : Encoding (X × Y) where
  shape := A.shape.join B.shape
  store := fun x => Sum.elim (A.store x.1) (B.store x.2)

def Encoding.pair (A B : Encoding X) : Encoding X :=
  (A.prod B).pull (fun x => (x,x))

theorem Maps.fst (A : Encoding X) (B : Encoding Y) : Maps (A.prod B) A Prod.fst :=
  fun i => Read.get (A.prod B) (Sum.inl i)

theorem Maps.snd (A : Encoding X) (B : Encoding Y) : Maps (A.prod B) B Prod.snd :=
  fun i => Read.get (A.prod B) (Sum.inr i)

theorem Maps.left (A B : Encoding X) : Maps (A.pair B) A _root_.id :=
  fun i => Read.get (A.pair B) (Sum.inl i)

theorem Maps.right (A B : Encoding X) : Maps (A.pair B) B _root_.id :=
  fun i => Read.get (A.pair B) (Sum.inr i)

theorem Maps.pair {f : X → Y} {g : X → Z} (hf : Maps A B f) (hg : Maps A C g) :
    Maps A (B.prod C) (fun x => (f x,g x)) := by
  intro i
  rcases i with i|i
  · exact hf i
  · exact hg i

theorem Maps.both {D : Encoding Y} {f : X → Y} (hf : Maps A B f) (hg : Maps A D f) :
    Maps A (B.pair D) f := hf.pair hg

theorem Maps.store {f : X → Y} (h : Maps A B f) :
    Maps A (.plain B.shape) (fun x => B.store (f x)) := h

theorem Maps.unpack {f : X → Y} (h : Maps A (.plain B.shape) (fun x => B.store (f x))) :
    Maps A B f := h

theorem Maps.unpull {D : Encoding Z} {f : X → Y} {g : Y → Z} (h : Maps A D (fun x => g (f x))) :
    Maps A (D.pull g) f := h

theorem Circuit.maps (c : Circuit S T) :
    Maps (.plain S) (.plain T) c.eval := fun i => ⟨c i, fun _ => rfl⟩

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
  intro i
  exact (h.choose (ha i) (hb i)).congr fun x => by dsimp only; split <;> rfl

def Encoding.tuple {I : Type} [Finite I] (f : I → X → ℕ) : Encoding X :=
  ⟨⟨I,inferInstance⟩,fun x i => f i x⟩

def Encoding.num (f : X → ℕ) := Encoding.tuple (fun _ : Unit => f)

theorem Read.input (f : X → ℕ) : Read (.num f) f := .get _ ()

theorem Maps.num {f : X → Y} {n : Y → ℕ} (h : Read A (fun x => n (f x))) :
    Maps A (.num n) f := fun _ => h

end ShortGCD.Acceleration.Binary
