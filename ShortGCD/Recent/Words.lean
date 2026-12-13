module

public import ShortGCD.Recent.Bins

@[expose] public section

/-! # Finite sums of description weights over arbitrary words
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical

variable {α : Type} {Z : ℝ}

def total (cost : α → ℝ) (l : List α) := (l.map cost).sum

@[simp] lemma total_nil (cost : α → ℝ) : total cost [] = 0 := by simp [total]

@[simp] lemma total_cons (cost : α → ℝ) (u : α) (l : List α) :
    total cost (u::l) = cost u + total cost l := by simp [total]

@[simp] lemma total_append (cost : α → ℝ) (l r : List α) :
    total cost (l++r) = total cost l + total cost r := by simp [total]

def words (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => (A ×ˢ words A n).image (fun p => p.1 :: p.2)

lemma word_mem {A : Finset α} {l : List α} (h : ∀ i ∈ l, i ∈ A) :
    l ∈ words A l.length := by
  induction l with
  | nil => simp [words]
  | cons i l ih =>
    rw [List.length_cons,words]
    exact mem_image.mpr ⟨(i,l),mem_product.mpr ⟨h i (by simp),ih (fun j hj => h j (by simp [hj]))⟩,rfl⟩

lemma words_sum (cost : α → ℝ) (A : Finset α) (n : ℕ) :
    ∑ w ∈ words A n, exp (-total cost w) = (∑ x ∈ A, exp (-cost x))^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,sum_image (by
      rintro ⟨x,l⟩ _ ⟨y,r⟩ _ h
      simp_all only [List.cons.injEq]), sum_product,pow_succ',←ih]
    simp only [total_cons,neg_add,exp_add,←mul_sum,←sum_mul]

def Bounded (cost : α → ℝ) (Z : ℝ) : Prop :=
  1 ≤ Z ∧ ∀ A : Finset α, ∑ x ∈ A, exp (-cost x) ≤ Z

variable {cost : α → ℝ}

lemma Bounded.words (h : Bounded cost Z) (L : Finset (List α)) (n : ℕ)
    (hl : ∀ w ∈ L, w.length = n) :
    ∑ w ∈ L, exp (-total cost w) ≤ Z^n := by
  let A := L.biUnion List.toFinset
  have sub : L ⊆ Recent.words A n := by
    intro w hw
    rw [← hl w hw]
    exact word_mem (fun i hi => mem_biUnion.mpr ⟨w,hw,List.mem_toFinset.mpr hi⟩)
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (exp_pos _).le))
  rw [words_sum]
  exact pow_le_pow_left₀ (by positivity) (h.2 A) n

theorem Bounded.all_lengths (h : Bounded cost Z) (L : Finset (List α)) :
    ∑ w ∈ L, ((2*Z)^w.length)⁻¹ * exp (-total cost w) ≤ 2 := by
  rw [fibers L List.length]
  have hz := zero_lt_one.trans_le h.1
  refine le_trans (b := ∑ i ∈ L.image List.length, (1/2:ℝ)^i) ?_ ?_
  · apply sum_le_sum
    intro n _
    let S := L.filter fun w => w.length = n
    have hs : ∀ w ∈ S, w.length = n := fun w hw => (mem_filter.mp hw).2
    calc
      _ = ((2*Z)^n)⁻¹ * ∑ w ∈ S, exp (-total cost w) := by
        rw [mul_sum]
        exact sum_congr rfl (fun w hw => by rw [hs w hw])
      _ ≤ ((2*Z)^n)⁻¹ * Z^n := mul_le_mul_of_nonneg_left (h.words S n hs) (by positivity)
      _ = _ := by rw [mul_pow,div_pow]; field_simp; simp
  apply (geo_le (by norm_num) (by norm_num) _).trans
  norm_num

end ShortGCD.Recent
