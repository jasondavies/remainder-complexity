module

public import ShortGCD.Acceleration.Binary.Division
public import ShortGCD.WordTick

@[expose] public section

/-! # Finite sums, products and clock coefficients

A single estimate on the lengths of the factors suffices for all
intermediate products, including products over an empty range.
-/

noncomputable section

namespace ShortGCD.Acceleration.Binary

open Finset
open scoped Classical

variable {X Y : Type} {F : Domain X} {G : Domain Y} {u : Y → X}
  {f g n : X → ℕ} {p q : X → Prop}

def Listed (F : Domain X) (n : X → ℕ) (a : X → ℕ → ℕ) :=
  ∀ {Y : Type} {G : Domain Y} {u : Y → X} {i : Y → ℕ},
    Refines G F u → Short G i → (∀ y, i y < n (u y)) →
    Word G (fun y => a (u y) (i y))

variable {a : X → ℕ → ℕ}

theorem Listed.limit (hn : Short F n) (h : Listed F n a) :
    ∃ b, Wide F.level b ∧ ∀ x i, i < n x → a x i ≤ b x := by
  let u : Active n → X := fun z => z.val.1
  let i : Active n → ℕ := fun z => z.val.2
  let A := (F.input.pull u).pair (.num i)
  have hi : Maps A F.input u := (Maps.pull _ u).comp (.left _ _)
  let G : Domain (Active n) := ⟨A,fun z => F.level (u z),F.visible.comp hi⟩
  have hu : Refines G F u := ⟨hi,fun _ => rfl⟩
  have hv : Short G i := ⟨.get ((Read.input i).comp (.right _ _)),
    (hn.pull hu).bound.of_le fun z => z.property.le⟩
  obtain ⟨C,hC⟩ := (h hu hv (fun z => z.property)).wide.limit
  exact ⟨_,(Wide.const _ 2).pow (.scale F.level C),
    fun x j hj => (hC ⟨(x,j),hj⟩).le⟩

theorem Word.prod (hn : Short F n) (h : Listed F n a) :
    Word F (fun x => ∏ j ∈ range (n x), a x j) := by
  obtain ⟨b,hb,he⟩ := h.limit hn
  have bound (x : X) (i : ℕ) (hi : i ≤ n x) : ∏ j ∈ range i, a x j ≤ b x^i := by
    calc
      _ ≤ ∏ _j ∈ range i, b x := Finset.prod_le_prod fun j hj => he x j ((mem_range.mp hj).trans_le hi)
      _ = _ := by simp
  refine ⟨Calc.fold hn (fun x i => ∏ j ∈ range i, a x j) ?_ ?_,
    (hb.pow hn.bound).of_le fun x => bound x _ le_rfl⟩
  · exact (Calc.const F 1).congr fun x => by simp
  intro Y G u i hu hi hl ha
  have h' : Word G (fun y => ∏ j ∈ range (i y), a (u y) j) :=
    ⟨ha,((hb.pull (fun y => (hu.same y).le)).pow hi.bound).of_le
      fun y => bound _ _ (hl y).le⟩
  exact (h'.mul (h hu hi hl)).runs.congr fun y => (prod_range_succ _ _).symm

theorem Word.sum (hn : Short F n) (h : Listed F n a) :
    Word F (fun x => ∑ j ∈ range (n x), a x j) := by
  obtain ⟨b,hb,he⟩ := h.limit hn
  have bound (x : X) (i : ℕ) (hi : i ≤ n x) : ∑ j ∈ range i, a x j ≤ i*b x := by
    calc
      _ ≤ ∑ _j ∈ range i, b x := Finset.sum_le_sum fun j hj => he x j ((mem_range.mp hj).trans_le hi)
      _ = _ := by simp
  refine ⟨Calc.fold hn (fun x i => ∑ j ∈ range i, a x j) ?_ ?_,
    (hn.word.wide.mul hb).of_le fun x => bound x _ le_rfl⟩
  · exact (Calc.const F 0).congr fun x => by simp
  intro Y G u i hu hi hl ha
  exact (ha.add (h hu hi hl).runs).congr fun y => (sum_range_succ _ _).symm

theorem Short.factorial (h : Short F n) : Word F (fun x => (n x).factorial) := by
  have hs : Listed F n (fun _ i => i+1) := fun _ k _ => (k.plus 1).word
  exact (Word.prod h hs).congr fun x => prod_range_add_one_eq_factorial _

theorem Short.fib (hn : Short F n) : Word F (fun x => Nat.fib (n x)) := by
  let a (j : Bool) (_ : X) (i : ℕ) := Nat.fib (i+j.toNat)
  refine ⟨Calc.iterate hn a (fun j => .const F (Nat.fib (0+j.toNat))) ?_ false,
    ⟨_,hn.bound,fun x => FixedRegister.Pulses.fib_bound _⟩⟩
  intro Y G u i _ _ _ h j
  cases j
  · exact h true
  · exact ((h false).add (h true)).congr fun y => Nat.fib_add_two.symm

end ShortGCD.Acceleration.Binary
