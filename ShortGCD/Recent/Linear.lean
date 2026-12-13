module

public import ShortGCD.Recent.Charges

@[expose] public section

/-! # Integer combinations of affine rows
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical

variable {w : ℕ}

def blend (u : Fin w → Row) (c : Coeff w) : Row := ∑ i, c i • u i

def drop {α : Type} (u : Slot w → α) (j : Slot w) : Fin w → α :=
  fun i => u (j.succAbove i)

@[simp] theorem eval_add (t : ℝ) (x y : Row) : val t (x+y) = val t x + val t y := by
  simp [val]
  ring

@[simp] theorem eval_smul (t : ℝ) (a : ℤ) (x : Row) :
    val t (a • x) = a * val t x := by
  change ((a*x.1:ℤ):ℝ) + ((a*x.2:ℤ):ℝ)*t = _
  unfold val
  push_cast
  ring

@[simp] theorem slope_smul (a : ℤ) (x : Row) : D (a • x) = |(a:ℝ)| * D x := by
  change |((a*x.2:ℤ):ℝ)| = _
  rw [Int.cast_mul,abs_mul]
  rfl

theorem slope_add (x y : Row) : D (x+y) ≤ D x + D y := by
  simp only [D,Prod.snd_add, Int.cast_add]
  exact abs_add_le _ _

theorem slope_sub (x y : Row) : D (x-y) ≤ D x + D y := by
  simp only [D,Prod.snd_sub,Int.cast_sub]
  exact abs_sub _ _

theorem eval_blend (t : ℝ) (u : Fin w → Row) (c : Coeff w) :
    val t (blend u c) = ∑ i, c i * val t (u i) := by
  unfold blend
  induction (univ : Finset (Fin w)) using Finset.induction_on with
  | empty => simp [val]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,eval_add,eval_smul,ih]

def load (t : ℝ) (u : Fin w → Row) (c : Coeff w) := ∑ i, |(c i:ℝ)| * val t (u i)

theorem slope_blend {t P : ℝ} {u : Fin w → Row} (c : Coeff w)
    (h : ∀ i, D (u i) ≤ P * val t (u i)) : D (blend u c) ≤ P * load t u c := by
  unfold blend load
  rw [mul_sum]
  induction (univ : Finset (Fin w)) using Finset.induction_on with
  | empty => simp [D]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    apply (slope_add ..).trans (add_le_add _ ih)
    rw [slope_smul,mul_left_comm P]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

lemma blend_single (u : Fin w → Row) (j : Fin w) (a : ℤ) :
    blend u (Pi.single j a) = a • u j := by
  rw [blend,sum_eq_single_of_mem j (mem_univ _),Pi.single_eq_same]
  intro i _ hi
  rw [Pi.single_eq_of_ne hi,zero_smul]

lemma mass_single (j : Fin w) (a : ℤ) :
    mass (Pi.single j a) = |(a:ℝ)| := by
  rw [mass,sum_eq_single_of_mem j (mem_univ _),Pi.single_eq_same]
  intro i _ hi
  rw [Pi.single_eq_of_ne hi,Int.cast_zero,abs_zero]

lemma blend_add (u : Fin w → Row) (c b : Coeff w) :
    blend u (c+b) = blend u c + blend u b := by
  simp only [blend, Pi.add_apply, add_smul, sum_add_distrib]

lemma mass_add (c b : Coeff w) : mass (c+b) ≤ mass c + mass b := by
  unfold mass
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Pi.add_apply,Int.cast_add]
  exact abs_add_le _ _

lemma drop_mass (c : Coeff (w+1)) (j : Slot w) : mass (drop c j) ≤ mass c := by
  unfold mass
  rw [Fin.sum_univ_succAbove _ j]
  exact le_add_of_nonneg_left (abs_nonneg _)

lemma drop_blend (u : Slot w → Row) (c : Coeff (w+1)) (j : Slot w) :
    blend u c = c j • u j + blend (drop u j) (drop c j) :=
  Fin.sum_univ_succAbove _ j

lemma eval_bound (t : ℝ) (u : Fin w → Row) (c : Coeff w)
    (h : ∀ i, 0 ≤ val t (u i)) : |val t (blend u c)| ≤ load t u c := by
  rw [eval_blend]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (h i)]

/-- Regroup duplicates and distinguish the new row from all old ones. -/
def group (f : Layout w) (c : Coeff (w+1)) (a : Option (Slot w)) : ℤ :=
  ∑ i, if f i = a then c i else 0

def old (f : Layout w) (c : Coeff (w+1)) : Coeff (w+1) :=
  fun j => group f c (some j)

def place (u : Slot w → Row) (z : Row) (f : Layout w) : Slot w → Row :=
  fun i => (f i).elim z u

lemma regroup (u : Slot w → Row) (z : Row) (f : Layout w) (c : Coeff (w+1)) :
    blend (place u z f) c = group f c none • z + blend u (old f c) := by
  have he : blend (place u z f) c = ∑ a, group f c a • a.elim z u := by
    simp only [group, sum_smul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [ite_smul,place]
  rw [he,Fintype.sum_option]
  rfl

lemma group_mass (f : Layout w) (c : Coeff (w+1)) :
    |(group f c none:ℝ)| + mass (old f c) ≤ mass c := by
  have he : ∑ a, |(group f c a : ℝ)| ≤ mass c := by
    calc
      _ ≤ ∑ a, ∑ i, |((if f i = a then c i else 0:ℤ):ℝ)| := by
        apply sum_le_sum
        intro a _
        rw [group,Int.cast_sum]
        exact abs_sum_le_sum_abs ..
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_eq_single_of_mem (f i) (mem_univ _)]
        · simp
        intro a _ ha
        simp [Ne.symm ha]
  rw [Fintype.sum_option] at he
  exact he

lemma old_zero (f : Layout w) (c : Coeff (w+1)) (j : Slot w)
    (h : ∀ i, f i ≠ some j) : old f c j = 0 := by simp [old, group,h]

end ShortGCD.Recent
