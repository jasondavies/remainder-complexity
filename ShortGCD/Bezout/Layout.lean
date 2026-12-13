module

public import ShortGCD.Bezout.Stages
public import ShortGCD.Bezout.Coding

@[expose] public section

/-! # Ordering all output words, including the verification bit
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

open State TC
open Parallel (Level operate binary digit collect)

variable {X : Type} {A : Context X} {n m k d B w t s : ℕ}
  {x u : X → Row m} {v : X → Parallel.Row w} {a f g : X → ℕ} {z : X → State m}
  {table : X → Fin k → Row m} {p : Setting n}

def inOrder (m k : ℕ) : Input m k ≃ Fin (m+k*m) :=
  ((Equiv.refl (Fin m)).sumCongr finProdFinEquiv).trans finSumFinEquiv

def outOrder (m : ℕ) : Field m ≃ Fin (2*(m+1)) :=
  (finTwoEquiv.symm.prodCongr (finSuccEquiv m).symm).trans finProdFinEquiv

def concatenate (n : ℕ) (x : Row m) (table : Fin k → Row m) :=
  code (inOrder m k) (width n m) (Sum.elim x (fun h => table h.1 h.2))

def pack (n : ℕ) (x : Row m) := code (Equiv.refl (Fin m)) n x

def output (n : ℕ) (r : Report m) := code (outOrder m) (width n m) (field r)

theorem read_field {r : Report m} {x : Row m} (h : r.Sound x n) (i : Field m) :
    digit (2^width n m) (output n r) (outOrder m i) = field r i :=
  unpack _ _ _ _ (field_bound h i)

lemma capacity (d : ℕ) {a b : ℕ} (ha : a ≤ B) (hb : b ≤ B) :
    a*b ≤ TC.width B d := by
  have h : B+32 ≤ growth B d + 1 := by
    have he : growth B 0 ≤ growth B d := (bus (fun _ : Unit => binary 1 0) B).mono
      (Nat.zero_le d)
    rw [first_size] at he
    omega
  apply (Nat.mul_le_mul (ha.trans (le_trans (Nat.le_add_right ..) h))
    (hb.trans (le_trans (Nat.le_add_right ..) h))).trans
  rw [← sq]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

theorem sizes (n m k : ℕ) :
    m*n ≤ rows n m k ∧ (m+k*m)*width n m ≤ rows n m k ∧
      (2*(m+1))*width n m ≤ rows n m k := by
  unfold rows
  refine ⟨capacity 988 ?_ ?_,capacity 988 ?_ ?_,capacity 988 ?_ ?_⟩ <;> unfold budget <;> omega

def length (p : Setting n) := 2965*(p.rounds+1)+1

theorem compile (hx : ∀ r, Fits n (x r)) (ht : ∀ r, ValidTable n (table r))
    (p : Setting n) {v : X → ℕ}
    (hu : Available (bus (fun r => binary (rows n m k) (v r)) (budget n m k)) 0 x)
    (hv : ∀ j, Available (bus (fun r => binary (rows n m k) (v r)) (budget n m k)) 0
      (fun r => table r j)) :
    ∃ L : List (Level (rows n m k)), L.length = length p ∧
      ∀ r, Parallel.packed L (v r) = output n (answer p (x r) (table r)) := by
  obtain ⟨L,hL,he⟩ := produce hx ht p le_rfl hu hv
  obtain ⟨M,hM,hm⟩ := arrange (u:=fun r => field (answer p (x r) (table r)))
    (outOrder m) (sizes n m k).2.2 he
  exact ⟨M,hM.trans (by rw [hL]; rfl),hm⟩


end ShortGCD.Bezout
