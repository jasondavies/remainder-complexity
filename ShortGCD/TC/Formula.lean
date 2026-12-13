module

public import ShortGCD.TC.Ballot

@[expose] public section

/-! # Compiling small sums and local lookup tables to unweighted thresholds
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

variable {X α : Type} {A : Context X} {B d e k n m t w : ℕ}
  {f g : X → Prop} {u : α → X → Prop}

lemma tally (h : k ≤ n) : (∑ i : Fin n, vote true (i.val < k)) = k := by
  let F := fun i : ℕ => vote true (i < k)
  have hl : (range n).filter (· < k) = range k := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  change ∑ i : Fin n, F i.val = k
  rw [Fin.sum_univ_eq_sum_range]
  unfold F
  have hv (i : ℕ) : vote true (i < k) = if i < k then 1 else 0 := by
    by_cases h : i < k <;> simp [vote,h]
  simp_rw [hv]
  rw [sum_boole,hl,card_range,Nat.cast_id]

namespace Formula

lemma both (hB : 2 ≤ B) (hf : Formula A B d f) (hg : Formula A B d g) :
    Formula A B (d+1) (fun x => f x ∧ ¬ g x) := by
  let u (t : Bool) := if t then f else g
  have hu (t : Bool) : Formula A B d (u t) := by cases t; exact hg; exact hf
  have he := top hu (by rwa [Fintype.card_bool]) id 2 (by omega)
  convert he using 1
  funext x
  by_cases h : f x <;> by_cases h' : g x <;> simp [win,u,vote,h,h']

lemma some [Fintype α] (hu : ∀ i, Formula A B d (u i)) (hc : Fintype.card α ≤ B) :
    Formula A B (d+1) (fun x => ∃ i, u i x) := by
  convert top hu hc (fun _ => true) 1 (by omega) using 1
  funext x
  apply propext
  constructor
  · rintro ⟨i,hi⟩
    exact (show 1 ≤ vote true (u i x) by simp [vote,hi]).trans
      (single_le_sum (f:=fun j => vote true (u j x)) (fun _ _ => Nat.zero_le _) (mem_univ _))
  intro h
  by_contra! hu
  simp [win,vote,hu] at h

end Formula

/-- Repetition realizes the lookup weights as ordinary unweighted votes. -/
lemma threshold [Fintype α] {u : α → X → ℕ}
    (hc : Fintype.card α ≤ m) (hm : m*m ≤ B)
    (W : α → ℕ → ℕ) (hw : ∀ i x, W i (u i x) ≤ m)
    (hh : ∀ i (P : ℕ → Prop), Formula A B t (fun x => P (u i x)))
    (q : ℕ) (hq : q ≤ B+1) :
    Formula A B (t+1) (fun x => q ≤ ∑ i, W i (u i x)) := by
  let p (i : α × Fin m) (x : X) := i.2.val < W i.1 (u i.1 x)
  have hp (i) : Formula A B t (p i) := hh i.1 (fun r => i.2.val < W i.1 r)
  have hs : Fintype.card (α × Fin m) ≤ B := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hc).trans hm
  convert Formula.top hp hs (fun _ => true) q hq using 1
  funext x
  unfold win
  rw [Fintype.sum_prod_type]
  have he (i) : (∑ j : Fin m, vote true (p (i,j) x)) = W i (u i x) := tally (hw i x)
  simp only [he]

theorem decode {v : X → ℕ} (hB : 2 ≤ B) (hm : m+1 ≤ B) (hv : ∀ x, v x ≤ m)
    (hl : ∀ q, q ≤ B+1 → Formula A B t (fun x => q ≤ v x)) (P : ℕ → Prop) :
    Formula A B (t+2) (fun x => P (v x)) := by
  let r (i : Fin (m+1)) (x : X) := P i.val ∧ v x = i.val
  have hr (i) : Formula A B (t+1) (r i) := by
    have hi := i.isLt
    by_cases h : P i.val
    · convert Formula.both hB (hl i (by omega)) (hl (i.val+1) (by omega)) using 1
      funext x
      apply propext
      simp only [r,h,true_and]
      omega
    · convert (Formula.fixed (A:=A) (B:=B) (d:=t) False) using 1
      funext x
      simp [r,h]
  convert Formula.some hr (by rwa [Fintype.card_fin]) using 1
  funext x
  apply propext
  exact ⟨fun h => ⟨⟨v x,Nat.lt_succ_of_le (hv x)⟩,h,rfl⟩,
    fun ⟨_,h,he⟩ => he.symm ▸ h⟩

theorem Tiny.formula {v : X → ℕ} (h : Tiny A d v)
    (hb : A.cap d + 1 ≤ B) (P : ℕ → Prop) :
    Formula A B (3*d+1) (fun x => P (v x)) := by
  induction h generalizing P with
  | const _ _ => exact Formula.fixed _
  | @leaf d u h out =>
    have hp : 0 < B := by omega
    exact (Formula.leaf h hp (P ∘ out)).raise hp (by omega)
  | @node ι _ d u hc h w hw out ih =>
    let v (x : X) := ∑ i, w i (u i x)
    have hs : ∀ x, v x ≤ A.cap (d+1) := by
      intro x
      have he := sum_le_sum (s:=univ) fun i _ => hw i x
      rw [sum_const,smul_eq_mul,card_univ] at he
      exact (he.trans (Nat.mul_le_mul_right _ hc)).trans_eq (A.grow _).symm
    have ht : A.cap d + 1 ≤ B := (Nat.add_le_add_right (A.mono (Nat.le_succ _)) _).trans hb
    have h₂ : 2 ≤ B := by have := A.room d; omega
    rw [show 3*(d+1)+1 = 3*d+1+1+2 by omega]
    exact decode h₂ hb hs (threshold hc (by rw [← A.grow]; omega) w hw
      (fun i Q => ih i ht Q)) (P ∘ out)

end ShortGCD.TC
