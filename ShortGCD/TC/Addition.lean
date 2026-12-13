module

public import ShortGCD.TC.Word

@[expose] public section

/-! # Parallel addition of any bounded family of binary words
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

variable {X α : Type} {A : Context X} {d e k n m a b p : ℕ} {f g : X → ℕ}

variable [Fintype α] {u : α → X → ℕ}

lemma Context.radix_fit (A : Context X) (d : ℕ) :
    radix (A.cap d) < A.cap (d+1) := by
  refine (radix_upper _).trans_lt ?_
  rw [A.grow]
  nlinarith [A.room d]

lemma Context.column_fit (A : Context X) (d : ℕ) :
    radix (A.cap d)*radix (A.cap d) ≤ A.cap (d+2) := by
  have h := (A.radix_fit d).le
  rw [A.grow]
  exact Nat.mul_le_mul h h

lemma Context.wide (A : Context X) (d : ℕ) :
    A.cap d * 2^A.cap d < 2^A.cap (d+1) := by
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) (A.double d))
  rw [two_mul,pow_add]
  exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)

theorem Word.columns (hu : ∀ i, Word A d (u i)) (hc : Fintype.card α ≤ A.cap d) (j : ℕ) :
    Tiny A (d+3) (fun x => column (radix (A.cap d)) (fun i => u i x) j) := by
  have h := (A.radix_fit d).le
  exact Tiny.sum (fun i => ((hu i).up 1).segment (k:=chunk (A.cap d)) h j)
    (hc.trans (A.mono (by omega))) (fun _ _ =>
      (Nat.mod_lt _ (radix_pos _)).le.trans (h.trans (A.mono (by omega))))

theorem Word.combined (hu : ∀ i, Word A d (u i)) (hc : Fintype.card α ≤ A.cap d) (j : ℕ) :
    Tiny A (d+5) (fun x => stream (A.cap d) (fun i => u i x) j) := by
  let B := radix (A.cap d)
  let C (x : X) := column B (fun i => u i x)
  have hs : Fintype.card α < B := hc.trans_lt
    ((Nat.lt_add_of_pos_right (by decide : 0 < 3)).trans (radix_lower _))
  have ht : B*B ≤ A.cap (d+3) := (A.column_fit d).trans (A.mono (by omega))
  have hh : Tiny A (d+3) (fun x => high B (C x) j) := by
    cases j with
    | zero => exact Tiny.const _ _
    | succ i => exact (Word.columns hu hc i).map (·/B)
  exact (Word.columns hu hc j).pair hh (fun x y => x%B+y)
    (fun _ => (column_bound (radix_pos _) hs _ _).trans_le ht)
    (fun _ => (high_bound (radix_pos _) (column_bound (radix_pos _) hs _) _).trans_le
      ((Nat.le_mul_of_pos_left _ (radix_pos _)).trans ht))

theorem Word.output_count (hu : ∀ i, Word A d (u i)) (hc : Fintype.card α ≤ A.cap d)
    (j : Fin (A.cap d)) :
    Tiny A (d+7) (fun x => count (radix (A.cap d)) (stream (A.cap d) (fun i => u i x)) j) := by
  let B := radix (A.cap d)
  let S (x : X) := stream (A.cap d) (fun i => u i x)
  have h₁ (i : Fin (A.cap d)) : Tiny A (d+6) (fun x => found B (S x) j i) := by
    have hf : Tiny A (d+6) (fun x => failures B (S x) i j) := by
      refine Tiny.sum (fun l : Fin (A.cap d) => (Word.combined hu hc l).map (reject B i j l))
        (by rw [Fintype.card_fin]; exact A.mono (by omega)) ?_
      intro l x
      unfold reject
      have := A.room (d+5)
      split <;> omega
    exact hf.map (fun y => if i < j ∧ y = 0 then 1 else 0)
  refine Tiny.sum h₁ (by rw [Fintype.card_fin]; exact A.mono (by omega)) ?_
  intro i x
  unfold found
  have := A.room (d+6)
  split <;> omega

lemma Word.bit_sum (hu : ∀ i, Word A d (u i)) (hc : Fintype.card α ≤ A.cap d)
    (j : Fin (A.cap d)) : Tiny A (d+9) (fun x => digit 2 (∑ i, u i x) j) := by
  let N := A.cap d
  have hs : Fintype.card α < radix N := hc.trans_lt
    ((Nat.lt_add_of_pos_right (by decide : 0 < 3)).trans (radix_lower _))
  have h₁ : 2*radix N ≤ A.cap (d+7) := by
    exact ((Nat.mul_le_mul_left _ (A.radix_fit d).le).trans
      (A.double (d+1))).trans (A.mono (by omega))
  have h₂ : N < A.cap (d+7) := (Nat.lt_add_of_pos_right
    (by decide : 0 < 3)).trans ((radix_lower N).trans_le
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h₁))
  simp_rw [← interpret_signal hs _ j]
  exact ((Word.combined hu hc (locate j)).up 2).pair (Word.output_count hu hc (locate j))
    (fun x y => interpret j (x*(N+1)+y))
    (fun _ => (Nat.lt_succ_self _).trans ((stream_bound hs _ _).trans_le h₁))
    (fun _ => (count_bound ..).trans_lt h₂)

theorem Word.sum (hu : ∀ i, Word A d (u i)) (hc : Fintype.card α ≤ A.cap d) :
    Word A (d+10) (fun x => ∑ i, u i x) := by
  have h (x : X) : (∑ i, u i x) < 2^A.cap (d+1) := by
    have he := sum_le_sum (s:=univ) fun i _ => ((hu i).bound x).le
    rw [sum_const,card_univ,smul_eq_mul] at he
    exact he.trans_lt ((Nat.mul_le_mul_right _ hc).trans_lt (A.wide d))
  refine ⟨fun x => (h x).trans_le (Nat.pow_le_pow_right (by decide) (A.mono (by omega))),?_⟩
  intro j
  rcases lt_or_ge j (A.cap (d+1)) with hj|hj
  · exact Word.bit_sum (fun i => (hu i).up 1) (hc.trans (A.mono (by omega))) ⟨j,hj⟩
  simp only [digit_high (h _) hj]
  exact Tiny.const ..

end ShortGCD.TC
