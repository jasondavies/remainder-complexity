module

public import ShortGCD.TC.Tiny

@[expose] public section

/-! # Binary words, truncation and small columns
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

variable {X α : Type} {A : Context X} {d e k n m a b p : ℕ} {f g : X → ℕ}

/-- LSB first. The identity also holds if high bits are present. -/
theorem binary_sum (x n : ℕ) :
    (∑ i : Fin n, 2^i.val * digit 2 x i.val) = x%2^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    rw [digit]
    rw [pow_succ,← Nat.mod_mul_right_div_self]
    have h := Nat.mod_add_div (x%(2^n*2)) (2^n)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..)] at h
    exact h

lemma digit_high {x : ℕ} (h : x < 2^n) (hi : n ≤ a) : digit 2 x a = 0 := by
  rw [digit,Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) hi)),Nat.zero_mod]

lemma bit_le (x i : ℕ) : digit 2 x i ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

lemma bit_zero (x : ℕ) (h : x ≤ 1) : digit 2 x 0 = x := by
  rw [digit,pow_zero,Nat.div_one,Nat.mod_eq_of_lt (by omega)]

theorem segment_sum (x k j : ℕ) :
    (∑ i : Fin k, 2^i.val * digit 2 x (k*j+i.val)) = digit (2^k) x j := by
  simp only [digit,pow_add,← Nat.div_div_eq_div_mul,← pow_mul]
  exact binary_sum _ _

structure Word (A : Context X) (d : ℕ) (f : X → ℕ) : Prop where
  bound : ∀ x, f x < 2^A.cap d
  bits : ∀ i, Tiny A d (fun x => digit 2 (f x) i)

theorem Tiny.word (h : Tiny A d f) (hf : ∀ x, f x < 2^A.cap d) : Word A d f :=
  ⟨hf,fun i => h.map (fun y => digit 2 y i)⟩

theorem Word.const (h : a < 2^A.cap d) : Word A d (fun _ => a) :=
  (Tiny.const d a).word fun _ => h

theorem Word.raise (h : Word A d f) (he : d ≤ e) : Word A e f :=
  ⟨fun x => (h.bound x).trans_le (Nat.pow_le_pow_right (by decide) (A.mono he)),
    fun i => (h.bits i).raise he⟩

theorem Word.up (h : Word A d f) (e : ℕ) : Word A (d+e) f := h.raise (by omega)

lemma Word.expand (h : Word A d f) (x : X) :
    (∑ i : Fin (A.cap d), 2^i.val * digit 2 (f x) i.val) = f x :=
  (binary_sum ..).trans (Nat.mod_eq_of_lt (h.bound x))

theorem Word.segment (h : Word A d f) (hk : 2^k ≤ A.cap d) (j : ℕ) :
    Tiny A (d+1) (fun x => digit (2^k) (f x) j) := by
  have hn : Fintype.card (Fin k) ≤ A.cap d := by
    rw [Fintype.card_fin]
    exact Nat.lt_two_pow_self.le.trans hk
  have hw (i : Fin k) (x : X) : 2^i.val * digit 2 (f x) (k*j+i.val) ≤ A.cap d := by
    rw [← mul_one (A.cap d)]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) i.isLt.le).trans hk) (bit_le ..)
  simp_rw [← segment_sum]
  exact Tiny.sum (fun i => (h.bits (k*j+i.val)).map (2^i.val * ·)) hn hw

theorem Word.low (h : Word A d f) (k : ℕ) : Word A d (fun x => f x % 2^k) := by
  refine ⟨fun x => (Nat.mod_le ..).trans_lt (h.bound x),fun i => ?_⟩
  rcases lt_or_ge i k with hi|hi
  · simp only [digit_mod _ hi]
    exact h.bits i
  simp only [digit_high (Nat.mod_lt _ (by positivity : 0 < 2^k)) hi]
  exact Tiny.const ..

theorem Word.shift (h : Word A d f) (k : ℕ) : Word A d (fun x => f x / 2^k) := by
  refine ⟨fun x => (Nat.div_le_self ..).trans_lt (h.bound x),fun i => ?_⟩
  simp only [digit,Nat.div_div_eq_div_mul,← pow_add]
  exact h.bits (k+i)

end ShortGCD.TC
