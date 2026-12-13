module

public import ShortGCD.TC.Addition

@[expose] public section

/-! # Addition, shifts, multiplication and conditional choice
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

variable {X α : Type} {A : Context X} {d e k n m a b p : ℕ} {f g : X → ℕ}

theorem Word.add (h : Word A d f) (h' : Word A d g) :
    Word A (d+10) (fun x => f x + g x) := by
  let u : Bool → X → ℕ := fun j => if j then f else g
  have hu (j : Bool) : Word A d (u j) := by cases j <;> simp [u,h,h']
  have hc : Fintype.card Bool ≤ A.cap d := by rw [Fintype.card_bool]; have := A.room d; omega
  simpa [u] using Word.sum hu hc

theorem Word.move (h : Word A d f) (hk : k ≤ A.cap d) :
    Word A (d+1) (fun x => 2^k * f x) := by
  refine ⟨fun x => ?_,fun i => ?_⟩
  · calc
      _ < 2^k * 2^A.cap d :=
        Nat.mul_lt_mul_of_pos_left (h.bound x) (by positivity)
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by have := A.double d; omega)
  rcases le_or_gt k i with hi|hi
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    simp only [digit,pow_add,Nat.mul_div_mul_left _ _ (by positivity : 0 < 2^k)]
    exact (h.bits j).up 1
  have h₀ (x : X) : digit 2 (2^k*f x) i = 0 := by
    rw [← digit_mod _ hi,Nat.mul_mod_right]
    simp [digit]
  simp only [h₀]
  exact Tiny.const ..

lemma Tiny.test {P : ℕ → Prop} (h : Tiny A d f) (w : ℕ → ℕ) :
    Tiny A d (fun x => if P (f x) then w (f x) else 0) :=
  h.map (fun i => if P i then w i else 0)

lemma Word.mask (h : Word A d f) (h' : Tiny A d g) (hb : ∀ x, g x ≤ 1) :
    Word A (d+2) (fun x => g x * f x) := by
  have hg (x : X) : g x = 0 ∨ g x = 1 := by have := hb x; omega
  refine ⟨fun x => ?_,fun i => ?_⟩
  · have hh := Nat.mul_le_mul_right (f x) (hb x)
    rw [one_mul] at hh
    exact hh.trans_lt ((h.up 2).bound x)
  have he (x : X) : digit 2 (g x * f x) i = g x * digit 2 (f x) i := by
    rcases hg x with hh|hh <;> simp [hh,digit]
  simp only [he]
  exact h'.pair (h.bits i) (· * ·) (fun x => (hb x).trans_lt
    (lt_of_lt_of_le (by decide) (A.room _)))
    (fun x => (bit_le ..).trans_lt (lt_of_lt_of_le (by decide) (A.room _)))

theorem Word.mul (h : Word A d f) (h' : Word A d g) :
    Word A (d+13) (fun x => f x * g x) := by
  let u := fun i : Fin (A.cap d) => fun x => digit 2 (f x) i * (2^i.val*g x)
  have hu (i) : Word A (d+3) (u i) :=
    (h'.move i.isLt.le).mask ((h.bits i).up 1) (fun _ => bit_le ..)
  have hc : Fintype.card (Fin (A.cap d)) ≤ A.cap (d+3) := by
    rw [Fintype.card_fin]; exact A.mono (by omega)
  have he (x : X) : (∑ i, u i x) = f x * g x := by
    conv => rhs; rw [← h.expand x,sum_mul]
    exact sum_congr rfl (fun i _ => by unfold u; ring)
  simp_rw [← he]
  exact Word.sum hu hc

theorem Word.select (h : Word A d f) (h' : Word A d g) {s : X → ℕ}
    (hs : Tiny A d s) (P : ℕ → Prop) :
    Word A (d+12) (fun x => if P (s x) then f x else g x) := by
  let b (t : ℕ) := if P t then 1 else 0
  let c (t : ℕ) := if P t then 0 else 1
  have hb := h.mask (hs.map b) (fun x => by unfold b; split <;> decide)
  have hc := h'.mask (hs.map c) (fun x => by unfold c; split <;> decide)
  have he (x : X) : (if P (s x) then f x else g x) =
      b (s x)*f x + c (s x)*g x := by by_cases h : P (s x) <;> simp [b,c,h]
  simp_rw [he]
  exact hb.add hc

end ShortGCD.TC
