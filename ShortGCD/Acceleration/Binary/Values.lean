module

public import ShortGCD.Acceleration.Binary.Process

@[expose] public section

/-! # Singly exponential computations on integers

A short value itself is bounded by a single exponential in the
level. For a word, this bound applies to its binary length.
-/

noncomputable section

namespace ShortGCD.Acceleration.Binary

open scoped Classical

variable {X Y : Type} {F : Domain X} {G : Domain Y} {u : Y → X}
  {f g n : X → ℕ} {p q : X → Prop}

def Calc (F : Domain X) (f : X → ℕ) := Fast F (.num f)

def Checks (F : Domain X) (p : X → Prop) :=
  Calc F (fun x => if p x then 0 else 1)

structure Word (F : Domain X) (f : X → ℕ) : Prop where
  runs : Calc F f
  wide : Wide F.level f

structure Short (F : Domain X) (f : X → ℕ) : Prop where
  runs : Calc F f
  bound : Bound F.level f

theorem Short.word (h : Short F f) : Word F f := ⟨h.runs,h.bound.wide⟩

theorem Calc.get (h : Read F.input f) : Calc F f := .of_maps (.num h)

theorem Calc.const (F : Domain X) (k : ℕ) : Calc F (fun _ => k) := .get (.const _ k)

theorem Calc.pull (h : Calc F f) (hu : Refines G F u) : Calc G (fun y => f (u y)) :=
  Fast.pull h hu

theorem Calc.congr (h : Calc F f) (he : ∀ x, f x = g x) : Calc F g :=
  (funext he : f = g) ▸ h

theorem Calc.two (h : Calc F f) (k : Calc F g) :
    Fast F ((Encoding.num f).pair (.num g)) := Fast.pair h k

theorem Calc.add (h : Calc F f) (k : Calc F g) : Calc F (fun x => f x+g x) :=
  (h.two k).after (.num (((Read.input f).comp (.left _ _)).add
    ((Read.input g).comp (.right _ _))))

theorem Calc.sub (h : Calc F f) (k : Calc F g) : Calc F (fun x => f x-g x) :=
  (h.two k).after (.num (((Read.input f).comp (.left _ _)).sub
    ((Read.input g).comp (.right _ _))))

theorem Fast.check {A : Encoding X} (h : Fast F A) (hp : Test A p) : Checks F p :=
  h.after (.num hp.flagVal)

theorem Calc.le (h : Calc F f) (k : Calc F g) : Checks F (fun x => f x ≤ g x) :=
  (h.two k).check (((Read.input f).comp (.left _ _)).le
    ((Read.input g).comp (.right _ _)))

theorem Checks.congr (h : Checks F p) (he : ∀ x, p x ↔ q x) : Checks F q :=
  (funext (fun x => propext (he x)) : p = q) ▸ h

def bit (p : X → Prop) := fun x => if p x then 0 else 1

theorem test_bit (p : X → Prop) : Test (.num (bit p)) p :=
  .of_flag (Read.input _)

theorem Checks.choose [DecidablePred p] (h : Checks F p) (a : Calc F f) (b : Calc F g) :
    Calc F (fun x => if p x then f x else g x) := by
  have ht := test_bit p
  have hf := (Read.input f).comp (Maps.left _ (.num g))
  have hg := (Read.input g).comp (Maps.right (.num f) _)
  exact (Fast.pair h (a.two b)).after (.num ((ht.comp (.left _ _)).choose
    (hf.comp (.right _ _)) (hg.comp (.right _ _))))

theorem Checks.not (h : Checks F p) : Checks F (fun x => ¬p x) :=
  (h.choose (.const F 1) (.const F 0)).congr fun x => by by_cases hx : p x <;> simp [hx]

theorem Checks.and (h : Checks F p) (k : Checks F q) : Checks F (fun x => p x ∧ q x) :=
  (h.choose k (.const F 1)).congr fun x => by by_cases hx : p x <;> simp [hx]

theorem Checks.or (h : Checks F p) (k : Checks F q) : Checks F (fun x => p x ∨ q x) :=
  (h.not.and k.not).not.congr fun _ => by tauto

theorem Checks.imp (h : Checks F p) (k : Checks F q) : Checks F (fun x => p x → q x) :=
  (h.not.or k).congr fun _ => by tauto

theorem Checks.pull (h : Checks F p) (hu : Refines G F u) : Checks G (fun y => p (u y)) :=
  Calc.pull h hu

theorem Calc.lt (h : Calc F f) (k : Calc F g) : Checks F (fun x => f x < g x) :=
  (k.le h).not.congr fun _ => not_le

theorem Calc.eq (h : Calc F f) (k : Calc F g) : Checks F (fun x => f x = g x) :=
  ((h.le k).and (k.le h)).congr fun _ => le_antisymm_iff.symm

namespace Word

theorem const (F : Domain X) (k : ℕ) : Word F (fun _ => k) :=
  ⟨.const F k,.const F.level k⟩

theorem congr (h : Word F f) (he : ∀ x, f x = g x) : Word F g :=
  (funext he : f = g) ▸ h

theorem pull (h : Word F f) (hu : Refines G F u) : Word G (fun y => f (u y)) :=
  ⟨h.runs.pull hu,h.wide.pull (fun y => (hu.same y).le)⟩

theorem add (h : Word F f) (k : Word F g) : Word F (fun x => f x+g x) :=
  ⟨h.runs.add k.runs,h.wide.add k.wide⟩

theorem plus (h : Word F f) (k : ℕ) : Word F (fun x => f x+k) := h.add (.const F k)

theorem sub (h : Word F f) (k : Word F g) : Word F (fun x => f x-g x) :=
  ⟨h.runs.sub k.runs,h.wide.of_le fun _ => Nat.sub_le ..⟩

theorem choose [DecidablePred p] (hp : Checks F p) (h : Word F f) (k : Word F g) :
    Word F (fun x => if p x then f x else g x) :=
  ⟨hp.choose h.runs k.runs,(h.wide.add k.wide).of_le fun x => by split <;> omega⟩

theorem le (h : Word F f) (k : Word F g) : Checks F (fun x => f x ≤ g x) := h.runs.le k.runs
theorem lt (h : Word F f) (k : Word F g) : Checks F (fun x => f x < g x) := h.runs.lt k.runs
theorem eq (h : Word F f) (k : Word F g) : Checks F (fun x => f x = g x) := h.runs.eq k.runs

end Word

namespace Short

theorem const (F : Domain X) (k : ℕ) : Short F (fun _ => k) :=
  ⟨.const F k,.const F.level k⟩

theorem level (F : Domain X) : Short F F.level := ⟨.get F.visible,.self _⟩

theorem congr (h : Short F f) (he : ∀ x, f x = g x) : Short F g :=
  (funext he : f = g) ▸ h

theorem pull (h : Short F f) (hu : Refines G F u) : Short G (fun y => f (u y)) :=
  ⟨h.runs.pull hu,h.bound.pull (fun y => (hu.same y).le)⟩

theorem add (h : Short F f) (k : Short F g) : Short F (fun x => f x+g x) :=
  ⟨h.runs.add k.runs,h.bound.add k.bound⟩

theorem plus (h : Short F f) (k : ℕ) : Short F (fun x => f x+k) := h.add (.const F k)

theorem sub (h : Short F f) (k : Short F g) : Short F (fun x => f x-g x) :=
  ⟨h.runs.sub k.runs,h.bound.of_le fun _ => Nat.sub_le ..⟩

theorem times (h : Short F f) (k : ℕ) : Short F (fun x => k*f x) := by
  induction k with
  | zero => simpa using const F 0
  | succ k ih => exact (ih.add h).congr fun _ => (Nat.succ_mul ..).symm

end Short

end ShortGCD.Acceleration.Binary
