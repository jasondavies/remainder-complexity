module

public import ShortGCD.TC.Products

@[expose] public section

/-! # Tests of order and truncated natural subtraction
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

variable {X α : Type} {A : Context X} {d e k n m a b p : ℕ} {f g : X → ℕ}

lemma binary_all (n : ℕ) : (∑ i : Fin n, 2^i.val) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,add_right_comm _ (2^n) 1,ih,pow_succ]
    ring

def invert (n x : ℕ) := ∑ i : Fin n, 2^i.val * (1-digit 2 x i)

lemma invert_cancel {x : ℕ} (hx : x < 2^n) : x + invert n x + 1 = 2^n := by
  have he := binary_sum x n
  rw [Nat.mod_eq_of_lt hx] at he
  conv => lhs; lhs; lhs; rw [← he]
  rw [invert,← sum_add_distrib]
  apply Eq.trans _ (binary_all n)
  congr 1
  exact sum_congr rfl fun i _ => by rw [← mul_add,Nat.add_sub_of_le (bit_le ..),mul_one]

theorem Word.invert (h : Word A d f) : Word A (d+10) (fun x => TC.invert (A.cap d) (f x)) := by
  let u := fun i : Fin (A.cap d) => fun x => 2^i.val * (1-digit 2 (f x) i)
  have hu (i : Fin (A.cap d)) : Word A d (u i) := by
    refine ((h.bits i).map (fun y => 2^i.val*(1-y))).word (fun x => ?_)
    exact (Nat.mul_le_mul_left _ (Nat.sub_le 1 _)).trans_lt (by
      rw [mul_one]; exact Nat.pow_lt_pow_right (by decide) i.isLt)
  exact Word.sum hu (by rw [Fintype.card_fin])

def gap (n x y : ℕ) := x + (invert n y + 1)

theorem Word.gap (h : Word A d f) (h' : Word A d g) :
    Word A (d+30) (fun x => TC.gap (A.cap d) (f x) (g x)) := by
  have he : Word A (d+10) (fun _ => 1) :=
    Word.const (Nat.one_lt_two_pow (A.pos _).ne')
  exact (h.up 20).add (h'.invert.add he)

theorem gap_high {x y : ℕ} (hx : x < 2^n) (hy : y < 2^n) :
    digit 2 (gap n x y) n = if y ≤ x then 1 else 0 := by
  have hc := invert_cancel hy
  rw [digit,gap]
  split
  · have hh : (x+(invert n y+1))/2^n = 1 :=
      Nat.div_eq_of_lt_le (by rw [one_mul]; omega) (by rw [Nat.succ_mul,one_mul]; omega)
    rw [hh]
  · rw [Nat.div_eq_of_lt (by omega),Nat.zero_mod]

theorem Word.le (h : Word A d f) (h' : Word A d g) :
    Tiny A (d+30) (fun x => if f x ≤ g x then 1 else 0) := by
  have he := (h'.gap h).bits (A.cap d)
  simp only [gap_high (h'.bound _) (h.bound _)] at he
  exact he

theorem Word.sub (h : Word A d f) (h' : Word A d g) :
    Word A (d+42) (fun x => f x - g x) := by
  have hz : Word A (d+30) (fun _ => 0) := Word.const (by positivity)
  have hs := ((h.gap h').low (A.cap d)).select hz (h'.le h) (· = 1)
  have he (x) : (if (if g x ≤ f x then 1 else 0 : ℕ) = 1 then
      TC.gap (A.cap d) (f x) (g x) % 2^A.cap d else 0) = f x - g x := by
    rcases le_or_gt (g x) (f x) with ht|ht
    · simp only [ite_eq_left ht,ite_true]
      have hg := invert_cancel (h'.bound x)
      have hr := h.bound x
      have hh : TC.gap (A.cap d) (f x) (g x) = f x - g x + 2^A.cap d := by
        unfold TC.gap; omega
      rw [hh,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    simp [ht.not_ge,Nat.sub_eq_zero_of_le ht.le]
  convert hs using 1
  funext x
  rw [← he x]
  by_cases H : (if g x ≤ f x then 1 else 0 : ℕ) = 1 <;> simp only [H,ite_true,ite_false]

end ShortGCD.TC
