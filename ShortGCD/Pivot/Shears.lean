module

public import ShortGCD.Pivot.Rules

@[expose] public section

/-! # A concrete model with short changes of the denominator
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

open Packed

/-- Cancel the gcd of the two coefficients. The reverse count also
allows a nonmaximal common factor. -/
def residue (A v w : ℕ) : ℕ := A*v % w / Nat.gcd A (A*v/w)

variable {A v w x y j z J n : ℕ} {s : Finset ℕ} {p q : State}

lemma reduced (ha : 0 < A) (hw : 0 < w) :
    let f := Nat.gcd A (A*v/w)
    f ∈ A.divisors ∧ f * residue A v w < w ∧
      (A / f * v) % w = residue A v w ∧
      f * residue A v w = A*v%w := by
  let m := A*v/w
  let f := Nat.gcd A m
  have hf : 0 < f := Nat.gcd_pos_of_pos_left m ha
  have h₁ : f ∣ A := Nat.gcd_dvd_left ..
  have h₂ : f ∣ A*v/w := Nat.gcd_dvd_right ..
  have h₃ : f ∣ A*v%w := by
    rw [Nat.mod_eq_sub_mul_div]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)
  have hm : f * residue A v w = A*v%w := Nat.mul_div_cancel' h₃
  refine ⟨Nat.mem_divisors.mpr ⟨h₁,ha.ne'⟩,hm.trans_lt (Nat.mod_lt _ hw),?_,hm⟩
  have hi : A / f * v = residue A v w + w*(m/f) := by
    apply Nat.eq_of_mul_eq_mul_left hf
    rw [← mul_assoc,Nat.mul_div_cancel' h₁,mul_add,hm,mul_left_comm f w,
      Nat.mul_div_cancel' h₂]
    exact (Nat.mod_add_div ..).symm
  change A / f * v % w = _
  rw [hi,Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  exact (Nat.le_mul_of_pos_left _ hf).trans_lt (hm.trans_lt (Nat.mod_lt _ hw))

lemma reduced_coprime (ha : 0 < A) (hwa : w.Coprime A)
    (hw : 1 < w) (hv : v.Coprime w) :
    0 < residue A v w ∧ w.Coprime (residue A v w) := by
  obtain ⟨_,_,he,_⟩ := reduced (v:=v) ha (by omega : 0 < w)
  have hh : (A / A.gcd (A*v/w)).Coprime w :=
    hwa.symm.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..))
  have hc : w.Coprime (residue A v w) := by
    rw [← he,Nat.coprime_iff_gcd_eq_one,← Nat.gcd_comm,← Nat.gcd_rec]
    exact (hh.mul_left hv).symm
  exact ⟨Nat.pos_of_ne_zero (by intro hz; simp [hz] at hc; omega),hc⟩

def shear (x y j : ℕ) := x % y + j * y

lemma shear_bounds (hy : 1 < y) (hc : x.Coprime y) (hj : 1 ≤ j) :
    y < shear x y j ∧ shear x y j < (j+1)*y ∧ (shear x y j).Coprime y := by
  have he : (x%y).Coprime y := by
    rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec]
    exact hc.symm
  have hm : x%y ≠ 0 := by
    intro hz
    simp [hz] at he
    omega
  have hl := Nat.mod_lt x (show 0 < y by omega)
  have hg := Nat.le_mul_of_pos_left y hj
  unfold shear
  rw [add_mul,one_mul,Nat.coprime_add_mul_right_left]
  exact ⟨by omega,by omega,he⟩

/-- Ordinary Euclid, or a shear and one multiplication with cancellation.
Both moves count one. The old pair is discarded in either case. -/
inductive Move (s : Finset ℕ) (J : ℕ) : State → State → Prop
  | euclid {x y : ℕ} : y < x → 0 < y → 0 < x%y →
      Move s J (x,y) (y,x%y)
  | packed {x y A j : ℕ} : y < x → 0 < y → 1 ≤ j → j ≤ J → A ∈ s → 0 < A →
      y < shear x y j → 0 < residue A y (shear x y j) →
      Move s J (x,y) (shear x y j,residue A y (shear x y j))

/-- The final pair may have arbitrary positive first coordinate above one.
All counts are upper budgets. -/
inductive Solves (s : Finset ℕ) (J : ℕ) : ℕ → State → Prop
  | done {x n : ℕ} : 1 < x → Solves s J n (x,1)
  | step {p q : State} {n : ℕ} : Move s J p q → Solves s J n q → Solves s J (n+1) p

lemma Solves.weaken {m : ℕ} (h : Solves s J n p) (hn : n ≤ m) : Solves s J m p := by
  induction h generalizing m with
  | done hx => exact .done hx
  | step hm _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .step hm (ih (by omega))

def table (s : Finset ℕ) (J : ℕ) : Rules where
  stretch := J+1
  menu _ := insert (1,0) (s ×ˢ Icc 1 J)
  read q e _ v := if e.2 = 0 then (v,q.1) else (q.1-e.2*v,v)

lemma table_fits {L : ℕ} (hj : J + 1 ≤ L) (hs : #s*J + 1 ≤ L)
    (hu : ∀ A ∈ s, 0 < A ∧ A ≤ 2^L) : (table s J).Fits L := by
  refine ⟨Nat.succ_pos _,hj,fun q => ⟨?_,?_⟩⟩
  · exact (card_insert_le ..).trans (by simpa using hs)
  · rintro ⟨A,j⟩ h
    rcases mem_insert.mp h with h|h
    · simp only [Prod.mk.injEq] at h
      exact h.1.symm ▸ (show 0 < 1 ∧ 1 ≤ 2^L from ⟨by decide,one_le_pow₀ (by decide)⟩)
    · exact hu _ (mem_product.mp h).1

theorem Move.encode (h : Move s J p q) : (table s J).Step p q := by
  cases h with
  | @euclid x y hx hy hz =>
    refine ⟨⟨hy,hx⟩,⟨hz,Nat.mod_lt _ hy⟩,Nat.le_mul_of_pos_left _ (Nat.succ_pos J),?_,
      ⟨1,0⟩,1,mem_insert_self ..,?_,?_,x%y,Nat.mod_lt _ hy,?_,?_⟩
    · exact Nat.dvd_gcd (Nat.gcd_dvd_right x y) ((Nat.dvd_mod_iff
        (Nat.gcd_dvd_right x y)).mpr (Nat.gcd_dvd_left x y))
    · simp
    · simpa using Nat.mod_lt x hy
    · simp [Nat.mod_eq_of_lt (Nat.mod_lt x hy)]
    · rfl
  | @packed x y A j hx hy hj hj' hs ha hw hz =>
    obtain ⟨hf,hl,he,_⟩ := reduced (v:=y) ha (hy.trans hw)
    have h₁ := Nat.le_mul_of_pos_left (residue A y (shear x y j)) (Nat.pos_of_mem_divisors hf)
    have h₂ : x.gcd y ∣ shear x y j :=
      dvd_add ((Nat.dvd_mod_iff (Nat.gcd_dvd_right ..)).mpr (Nat.gcd_dvd_left ..))
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _)
    refine ⟨⟨hy,hx⟩,⟨hz,h₁.trans_lt hl⟩,?_,Nat.dvd_gcd h₂ ?_,
      ⟨A,j⟩,_,mem_insert_of_mem (mem_product.mpr ⟨hs,mem_Icc.mpr ⟨hj,hj'⟩⟩),hf,
      hl,y,hw,he,?_⟩
    · change shear x y j ≤ (J+1)*y
      have := Nat.mul_le_mul_right y hj'
      rw [shear,add_mul,one_mul]
      have := Nat.mod_lt x hy
      omega
    · change x.gcd y ∣ residue A y _
      rw [← he]
      exact (Nat.dvd_mod_iff h₂).mpr (dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _)
    · simp [table,Nat.ne_of_gt hj,shear]

theorem Solves.encode (h : Solves s J n p) : (table s J).Hits n p := by
  induction h with
  | done hx => exact .done ⟨Nat.one_pos,hx⟩ rfl
  | step hm _ ih => exact .step hm.encode ih

end ShortGCD.Pivot
