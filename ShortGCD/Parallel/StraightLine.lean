module

public import ShortGCD.Parallel.Nine
public import ShortGCD.Parallel.Scale

@[expose] public section

/-! # From a threshold circuit to a single straight-line program
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

open Packed.Elementary

variable {s : Finset ℕ} {X Y : Set Wire}
  {P U R x n m t : ℕ} {f : Wire} {w : Table} {F : Finset ℕ}

def collect {n : ℕ} (v : Row n) := ∑ i, 2^i.val * v i

def packed {n : ℕ} (net : List (Level n)) (x : ℕ) :=
  collect (operate net (binary n x))

theorem row_bound (net : List (Level n)) (v : Row n) (h : ∀ i, v i ≤ 1) :
    ∀ i, operate net v i ≤ 1 := by
  induction net generalizing v with
  | nil => exact h
  | cons L rest ih =>
    apply ih (fun i => (L i).output v)
    intro i
    unfold Gate.output
    split <;> omega

theorem packed_bound (net : List (Level n)) (x : ℕ) (hn : n ≤ P) (hp : 1024 ≤ P) :
    packed net x ≤ limit P := by
  have h := row_bound net (binary n x)
    (fun i => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2)))
  have hh (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) :
      2^i.val * operate net (binary n x) i ≤ 2^P :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (i.isLt.le.trans hn))
      (h i)).trans_eq (mul_one _)
  have he := sum_le_sum hh
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at he
  have h₂ : 2*P ≤ P^2 := (Nat.mul_le_mul_right _ (by omega : 2 ≤ P)).trans_eq (sq P).symm
  apply (he.trans (Nat.mul_le_mul_right _ (hn.trans Nat.lt_two_pow_self.le))).trans
  rw [← pow_add,limit]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Grid.output (h : Grid P n s) (hp : 1024 ≤ P) (net : List (Level n)) :
    ∃ (steps : List Layer) (w : Table), steps.length = 5+net.length ∧ Fits P s w ∧
      ∀ x < 2^n, read s w (run s steps (input x)) = packed net x := by
  let f : Fin (2^n) → ℕ := Fin.val
  let v (x : Fin (2^n)) := Parallel.operate net (Parallel.binary n (f x))
  have hf : ∀ x, f x < 2^n := fun x => x.isLt
  have h₀ : Ready s 5 (input ∘ f) (Parallel.binary n ∘ f) := h.binary hf
  obtain ⟨steps,ht,slot,dec,he⟩ := h.operate h₀ net
  have hs := h.small.trans_le (h.size_le.trans h.size)
  have hh : Form v (fun x => packed net (f x)) := ⟨fun i b => 2^i.val*b,fun _ => rfl⟩
  obtain ⟨w,hw,hg⟩ := hh.table (fun _ => packed_bound net _ (by omega) hp)
    (fun x => run s steps (input (f x))) slot dec he
  exact ⟨steps,w,ht,hw,fun x hx => hg ⟨x,hx⟩⟩

set_option exponentiation.threshold 8192 in
theorem polynomial_space (hp : P^256 ≤ (n+3)^8192) :
    space P ≤ 2^((n+3)^640) := by
  have h : P ≤ (n+3)^32 := by
    by_contra! hn
    have h' := Nat.pow_lt_pow_left hn (by decide : 256 ≠ 0)
    rw [← pow_mul] at h'
    exact h'.not_ge hp
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact (Nat.pow_le_pow_left h 20).trans_eq (pow_mul ..).symm

/-- A fixed straight-line integer program works on the entire input interval.
The output is the little-endian packing of the final row. -/
theorem arithmetic (net : List (Level n)) :
    ∃ F : Finset ℕ, #F ≤ 4*(net.length+6) ∧
      Computes (2^n-1) (2^((n+3)^640)) (9*(net.length+6)) (load F) (packed net) := by
  obtain ⟨P,s,hp,_,g,hlo,_⟩ := grid_exists (n:=n) le_rfl
  obtain ⟨steps,w,ht,hw,he⟩ := g.output hp net
  have hh := g.small.trans_le (g.size_le.trans g.size)
  have hr : 2^n-1 ≤ span P :=
    (Nat.sub_le ..).trans ((Nat.pow_le_pow_right (by decide) (by omega : n ≤ 2*n)).trans
      (input_fit (by omega : n ≤ P)))
  obtain ⟨F,hF,h⟩ := network_program hp g.toPool (polynomial_space hlo) hr steps hw
  rw [ht,show 5+net.length+1 = net.length+6 by omega] at hF h
  obtain ⟨B,H,f,hf,hx⟩ := h
  exact ⟨F,hF,B,H,f,hf,fun x hu => (hx _ hu).trans (he x
    (by have := pow_pos (by decide : 0 < 2) n; omega))⟩

end ShortGCD.Parallel
