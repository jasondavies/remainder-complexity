module

public import ShortGCD.Parallel.Channels

@[expose] public section

/-! # Adding columns with only a single carry bit
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

variable {α : Type} [Fintype α] {v : α → ℕ} {C : ℕ → ℕ} {B j i n : ℕ}

def digit (B x j : ℕ) := x / B^j % B

def column (B : ℕ) (v : α → ℕ) (j : ℕ) := ∑ a, digit B (v a) j

def high (B : ℕ) (C : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => C j / B

def combined (B : ℕ) (C : ℕ → ℕ) (j : ℕ) := C j % B + high B C j

def carry (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (f j + carry B f j) / B

theorem column_bound (hb : 0 < B) (hs : Fintype.card α < B) (v : α → ℕ) (j : ℕ) :
    column B v j < B*B := by
  have h := sum_le_sum (s:=univ)
    (fun a (_ : a ∈ (univ : Finset α)) => show digit B (v a) j ≤ B from (Nat.mod_lt _ hb).le)
  rw [sum_const,smul_eq_mul,card_univ] at h
  exact h.trans_lt (Nat.mul_lt_mul_of_pos_right hs hb)

theorem high_bound (hb : 0 < B) (hc : ∀ j, C j < B*B) (j : ℕ) :
    high B C j < B := by
  cases j with
  | zero => exact hb
  | succ j => exact (Nat.div_lt_iff_lt_mul hb).mpr (hc _)

theorem combined_bound (hb : 0 < B) (hc : ∀ j, C j < B*B) (j : ℕ) :
    combined B C j + 1 < 2*B := by
  have := high_bound hb hc j
  have := Nat.mod_lt (C j) hb
  unfold combined
  omega

theorem carry_bit {f : ℕ → ℕ} (hb : 0 < B) (hf : ∀ i, f i + 1 < 2*B) (j : ℕ) :
    carry B f j ≤ 1 := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [carry]
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hb).mpr (by have := hf j; omega))

theorem quotient_split (B : ℕ) (v : α → ℕ) (j : ℕ) :
    ∑ a, v a / B^j = column B v j + (∑ a, v a / B^(j+1))*B := by
  rw [column,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [pow_succ,← Nat.div_div_eq_div_mul,mul_comm (_/_)]
  exact (Nat.mod_add_div ..).symm

theorem carry_sum (hb : 0 < B) (v : α → ℕ) (j : ℕ) :
    (∑ a, v a) / B^j = (∑ a, v a / B^j) + carry B (column B v) j := by
  induction j with
  | zero => simp [carry]
  | succ j ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul,ih,quotient_split B v j,
      add_right_comm,Nat.add_mul_div_right _ _ hb,add_comm,carry,pow_succ]

theorem carry_split (hb : 0 < B) (C : ℕ → ℕ) (j : ℕ) :
    carry B C j = high B C j + carry B (combined B C) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [carry,ih,high,carry,combined]
    have he := Nat.mod_add_div (C j) B
    rw [show C j + (high B C j + carry B (combined B C) j) =
      (C j % B + high B C j + carry B (combined B C) j) + B*(C j/B) by omega,
      Nat.add_mul_div_left _ _ hb,add_comm]

theorem sum_digit (hb : 0 < B) (v : α → ℕ) (j : ℕ) :
    digit B (∑ a, v a) j =
      (combined B (column B v) j + carry B (combined B (column B v)) j) % B := by
  rw [digit,carry_sum hb,quotient_split B v j,carry_split hb,add_right_comm,
    Nat.add_mul_mod_self_right,combined,add_assoc,Nat.mod_add_mod]

end ShortGCD.Parallel
