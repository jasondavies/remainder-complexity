module

public import ShortGCD.Streaming

@[expose] public section

/-! # Amortising an arbitrary number of calls to the two-input program

The ratios of consecutive positive gcds telescope. The time estimate
uses a single scale for the whole stream, chosen only in the analysis.
-/

namespace ShortGCD.Streaming

open Primitive (bits)

variable {a b u v s t B : ℕ}

/-- Cost of a left fold, before charging the first read. -/
def charge (f : ℕ → ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | a, b :: xs => f a b + charge f (Nat.gcd a b) xs

def loss (a b : ℕ) := bits (a / Nat.gcd a b)

lemma first_of_pos (ha : 0 < a) (xs : List ℕ) : first a xs = a := by
  cases xs <;> simp [first,ha.ne']

lemma fold_dvd (a : ℕ) (xs : List ℕ) : xs.foldl Nat.gcd a ∣ a := by
  induction xs generalizing a with
  | nil => exact dvd_refl a
  | cons b xs ih => exact dvd_trans (ih _) (Nat.gcd_dvd_left a b)

lemma log_product (hu : 0 < u) (hv : 0 < v) :
    Nat.log 2 u + Nat.log 2 v ≤ Nat.log 2 (u*v) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self _ hu.ne') (Nat.pow_log_le_self _ hv.ne')

/-- Each input after the first costs one bit of rounding. -/
theorem telescope (a : ℕ) (xs : List ℕ) :
    charge loss a xs ≤ Nat.log 2 (first a xs / xs.foldl Nat.gcd a) + xs.length := by
  induction xs generalizing a with
  | nil => exact Nat.zero_le _
  | cons b xs ih =>
    rw [charge,loss,bits,first,List.length_cons,List.foldl_cons]
    rcases a.eq_zero_or_pos with rfl|ha
    · simpa [add_comm,add_left_comm,add_assoc] using Nat.add_le_add_left (ih b) 1
    · let g := Nat.gcd a b
      have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
      have hga : g ∣ a := Nat.gcd_dvd_left a b
      have hfg := fold_dvd g xs
      have h₁ := Nat.div_pos (Nat.le_of_dvd ha hga) hg
      have h₂ := Nat.div_pos (Nat.le_of_dvd hg hfg) (Nat.pos_of_dvd_of_pos hfg hg)
      have hl := log_product h₁ h₂
      rw [Nat.div_mul_div hga hfg] at hl
      have hi := ih g
      rw [first_of_pos hg] at hi
      rw [ite_eq_right ha.ne']
      change Nat.log 2 (a/g) + 1 + charge loss g xs ≤ Nat.log 2 (a / xs.foldl Nat.gcd g) + _
      omega

/-- Changing the denominator from the bit length of x to that of s costs
at most Bs in the numerator, even when x is tiny. -/
theorem common_scale (hs : 0 < s) (h : bits u * t ≤ B*u) :
    bits s * t ≤ B*(u+s) := by
  rw [Nat.mul_add]
  rcases le_or_gt (bits s) (bits u) with he|hl
  · exact (Nat.mul_le_mul_right _ he).trans (h.trans (Nat.le_add_right _ _))
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show bits u+1 ≤ bits s from hl)
  have he : (j+1)*u ≤ s := by
    have h₁ : j+1 ≤ 2^j := Nat.lt_two_pow_self
    have h₂ : u ≤ 2^bits u := (Nat.lt_pow_succ_log_self (by decide) u).le
    apply (Nat.mul_le_mul h₁ h₂).trans
    have hj' : j + bits u = Nat.log 2 s := by
      change Nat.log 2 s + 1 = _ at hj
      omega
    rw [← pow_add,hj']
    exact Nat.pow_log_le_self _ hs.ne'
  have ht : t ≤ B*u := (Nat.le_mul_of_pos_left t (show 0 < bits u from Nat.succ_pos _)).trans h
  rw [show bits s = bits u+(j+1) by omega,Nat.add_mul]
  apply Nat.add_le_add h
  apply (Nat.mul_le_mul_left _ ht).trans
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ he

variable {f : ℕ → ℕ → ℕ}

def Rate (f : ℕ → ℕ → ℕ) (B : ℕ) : Prop :=
  ∀ a b u : ℕ, min a b ≤ u * Nat.gcd a b → bits (bits u) * f a b ≤ B * bits u

theorem Rate.scaled (h : Rate f B) (hB : 0 < B) (hs : 0 < s) (a : ℕ) (xs : List ℕ) :
    bits s * (charge f a xs+1) ≤ B*(charge loss a xs+(xs.length+1)*s) := by
  induction xs generalizing a with
  | nil =>
    simp only [charge,List.length_nil,zero_add,mul_one,one_mul]
    exact (show bits s ≤ s from Nat.log_lt_self _ hs.ne').trans (Nat.le_mul_of_pos_left _ hB)
  | cons b xs ih =>
    have ht : bits (loss a b) * f a b ≤ B * loss a b :=
      h a b _ ((min_le_left a b).trans_eq (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm)
    have h₁ := Nat.add_le_add (common_scale hs ht) (ih (Nat.gcd a b))
    simp only [charge,List.length_cons]
    convert h₁ using 1 <;> ring

/-- Select a single scale using the total bit budget per input.
This choice never enters the program. -/
theorem Rate.total (h : Rate f B) (hB : 0 < B) {a u : ℕ} {xs : List ℕ}
    (hu : first a xs ≤ u * xs.foldl Nat.gcd a) :
    bits (bits u / (xs.length+1)+1) * (charge f a xs+1) ≤
      2*B*(bits u+(xs.length+1)) := by
  have hv : first a xs / xs.foldl Nat.gcd a ≤ u :=
    Nat.div_le_of_le_mul (hu.trans_eq (Nat.mul_comm _ _))
  apply (h.scaled hB (Nat.succ_pos _) a xs).trans
  rw [Nat.mul_comm 2 B,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have hl := (telescope a xs).trans (Nat.add_le_add_right (Nat.log_mono_right hv) _)
  rw [Nat.mul_succ (xs.length+1)]
  have hd := Nat.mul_div_le (bits u) (xs.length+1)
  unfold bits at *
  omega

end ShortGCD.Streaming
