module

public import ShortGCD.Parallel.Carries

@[expose] public section

/-! # Selecting every bit of a sum
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

variable {α : Type} [Fintype α] {v : α → ℕ} {C : ℕ → ℕ} {B j i n : ℕ}

def capacity (n : ℕ) := 64*(n+3)^2

def chunk (n : ℕ) := Nat.log 2 (n+3) + 1

def radix (n : ℕ) := 2^chunk n

theorem room (n : ℕ) : (n+3)^2 < capacity n := by
  unfold capacity
  have : 0 < (n+3)^2 := by positivity
  omega

theorem chunk_pos (n : ℕ) : 0 < chunk n := Nat.succ_pos _

theorem radix_lower (n : ℕ) : n+3 < radix n :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

theorem radix_pos (n : ℕ) : 0 < radix n := by have := radix_lower n; omega

theorem radix_upper (n : ℕ) : radix n ≤ 2*(n+3) := by
  rw [radix,chunk,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))

theorem radix_room (n : ℕ) : radix n * radix n < capacity n := by
  have ht := Nat.mul_le_mul (radix_upper n) (radix_upper n)
  unfold capacity
  nlinarith only [ht,show 0 < (n+3)^2 by positivity]

theorem short_room (n : ℕ) : 2*radix n < capacity n := by
  have h := radix_lower n
  exact (Nat.mul_le_mul_right _ (show 2 ≤ radix n by omega)).trans_lt (radix_room n)

def locate (i : Fin n) : Fin n := ⟨i.val/chunk n,(Nat.div_le_self ..).trans_lt i.isLt⟩

theorem digit_mod {m : ℕ} (x : ℕ) (hi : i < m) :
    digit 2 (x % 2^m) i = digit 2 x i := by
  rw [digit,digit,← Nat.mod_mul_right_div_self,← pow_succ,
    Nat.mod_mod_of_dvd x (pow_dvd_pow _ hi),pow_succ,Nat.mod_mul_right_div_self]

theorem select_digit (x : ℕ) (i : Fin n) :
    digit 2 (digit (radix n) x (locate i)) (i.val % chunk n) = digit 2 x i := by
  change digit 2 (x / (2^chunk n)^(i.val/chunk n) % 2^chunk n) _ = _
  rw [digit_mod _ (Nat.mod_lt _ (chunk_pos n)),digit,← pow_mul,Nat.div_div_eq_div_mul,
    ← pow_add,Nat.div_add_mod]
  rfl

def stream (n : ℕ) (v : α → ℕ) := combined (radix n) (column (radix n) v)

def signal (n : ℕ) (f : ℕ → ℕ) (j : Fin n) :=
  f j * (n+1) + count (radix n) f j

def interpret (i : Fin n) (r : ℕ) :=
  digit 2 ((r/(n+1) + if 0 < r%(n+1) then 1 else 0) % radix n) (i.val%chunk n)

theorem signal_bound {f : ℕ → ℕ} (hf : ∀ i, f i + 1 < 2*radix n) (j : Fin n) :
    signal n f j < capacity n := by
  have hh := hf j
  have ht := Nat.mul_le_mul_right (n+1) (show f j ≤ 4*(n+3) by have := radix_upper n; omega)
  have hc := count_bound (radix n) f j
  unfold signal capacity
  nlinarith only [ht,hc,Nat.zero_le n,sq_nonneg n]

theorem stream_bound (hs : Fintype.card α < radix n) (v : α → ℕ) (j : ℕ) :
    stream n v j + 1 < 2*radix n :=
  combined_bound (radix_pos n) (column_bound (radix_pos n) hs v) j

theorem interpret_signal (hs : Fintype.card α < radix n) (v : α → ℕ) (i : Fin n) :
    interpret i (signal n (stream n v) (locate i)) = digit 2 (∑ a, v a) i := by
  let f := stream n v
  let j := locate i
  have hc := count_bound (radix n) f j
  have he : signal n f j / (n+1) = f j := by
    rw [signal,add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt (by omega),zero_add]
  have hm : signal n f j % (n+1) = count (radix n) f j := by
    rw [signal,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  rw [interpret,he,hm,count_carry (radix_pos n) (stream_bound hs v)]
  exact (congrArg (fun r => digit 2 r (i.val%chunk n))
    (sum_digit (radix_pos n) v j).symm).trans (select_digit ..)

end ShortGCD.Parallel
