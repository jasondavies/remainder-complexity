module

public import ShortGCD.TC.Iterated
public import ShortGCD.TC.Order

@[expose] public section

/-! # Exact integer division by a truncated geometric sum
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

variable {X α : Type} {A : Context X} {d e k n m a b p : ℕ} {f g : X → ℕ}

variable {x y D U : ℕ}

def reciprocal (k D y : ℕ) := ∑ i : Fin k, D^i.val * (D-y)^(k-1-i.val)

theorem reciprocal_eq (h : y ≤ D) (k : ℕ) :
    reciprocal k D y*y + (D-y)^k = D^k := by
  have hh := geom_sum₂_mul_add y (D-y) k
  rw [Nat.add_sub_of_le h,← Fin.sum_univ_eq_sum_range] at hh
  exact hh

/-- The upward shift of the dividend saves a final correction test. -/
theorem quotient_exact (hx : x < 2^k) (hy : 0 < y) (hd : y < D) (hu : D ≤ 2*y) :
    (x+1)*reciprocal k D y / D^k = x/y := by
  have ht : (x+1)*(D-y)^k ≤ D^k := by
    calc
      _ ≤ 2^k * (D-y)^k := Nat.mul_le_mul_right _ hx
      _ = (2*(D-y))^k := (mul_pow ..).symm
      _ ≤ _ := Nat.pow_le_pow_left (by omega) k
  have hp : 0 < (x+1)*(D-y)^k := by
    have : 0 < D-y := by omega
    positivity
  have he : (x+1)*reciprocal k D y*y + (x+1)*(D-y)^k = (x+1)*D^k := by
    rw [mul_assoc,← mul_add,reciprocal_eq hd.le]
  rw [add_mul x 1 (D^k),one_mul] at he
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ hy
    calc
      _ = (x/y*y)*D^k := by ring
      _ ≤ x*D^k := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ ≤ _ := by omega
  · apply Nat.lt_of_mul_lt_mul_right _ (a:=y)
    calc
      _ < (x+1)*D^k := by rw [add_mul x 1 (D^k),one_mul]; omega
      _ ≤ (y*(x/y+1))*D^k := Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ _ hy)
      _ = _ := by ring

lemma log_slot (hy : 0 < y) {i : ℕ} : Nat.log 2 y = i ↔ 2^i ≤ y ∧ y < 2^(i+1) := by
  constructor
  · rintro rfl
    exact ⟨Nat.pow_log_le_self _ hy.ne',Nat.lt_pow_succ_log_self (by decide) y⟩
  intro h
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) hy.ne').mpr h.2))
    (Nat.le_log_of_pow_le (by decide) h.1)

def trial (k i x y : ℕ) :=
  if 2^i ≤ y ∧ y < 2^(i+1) then
    (x+1)*reciprocal k (2^(i+1)) y / 2^((i+1)*k)
  else 0

theorem quotient_sum (hx : x < 2^k) (hy' : y < 2^k) :
    ∑ i : Fin k, trial k i x y = x/y := by
  rcases Nat.eq_zero_or_pos y with rfl|hy
  · have hh (i : Fin k) : trial k i x 0 = 0 := by
      simp [trial,not_le.mpr (by positivity : 0 < 2^i.val)]
    simp [hh]
  let j : Fin k := ⟨Nat.log 2 y,(Nat.log_lt_iff_lt_pow (by decide) hy.ne').mpr hy'⟩
  rw [sum_eq_single j]
  · have hd := (log_slot hy (i:=j.val)).mp rfl
    rw [trial,ite_eq_left hd,pow_mul]
    apply quotient_exact hx hy hd.2
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ hd.1
  · intro i _ hn
    rw [trial,ite_eq_right (fun h => hn (Fin.ext ((log_slot hy).mpr h).symm))]
  · simp

end ShortGCD.TC
