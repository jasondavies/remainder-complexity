module

public import ShortGCD.Bezout.Pivot

@[expose] public section

/-! # A binary answer, a certificate and a success bit for every input
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

open State

variable {n m k t : ℕ} {x : Row m} {z : State m} {p : Setting n} {table : Fin k → Row m}

structure Report (m : ℕ) where
  value : ℕ
  plus : Row m
  minus : Row m
  flag : ℕ

def Report.signed (r : Report m) (j : Fin m) : ℤ := (r.plus j : ℤ) - r.minus j

def Report.Sound (r : Report m) (x : Row m) (n : ℕ) :=
  (r.flag = 0 ∨ r.flag = 1) ∧ (r.flag = 1 ↔ r.value = gcd x) ∧
  (∑ j, (x j : ℤ) * r.signed j = r.value) ∧ r.value < 2^n ∧
  ∀ j, min (r.plus j) (r.minus j) = 0 ∧ r.plus j + r.minus j ≤ 1 + m * 2^n

def left (x : Row m) (z : State m) (i : Fin m) :=
  z.u i + mark (pivot x = i)

def right (x : Row m) (z : State m) (i : Fin m) :=
  mark (pivot x = i) * correction (base x) x z

def report (x : Row m) (z : State m) : Report m :=
  ⟨z.w,fun j => left x z j - right x z j,fun j => right x z j - left x z j,
    mark (accepts x z)⟩

lemma chosen_weight {i : Fin m} (h : pivot x = i) (z : State m) (j : Fin m) :
    (report x z).signed j = weight x i z j := by
  simp only [Report.signed,report,left,right,base,h]
  by_cases he : j = i
  · subst j; simp [weight,mark,read]; omega
  simp [weight,mark,he,Ne.symm he,read]

lemma certificate_sound {i : Fin m} (hi : pivot x = i) (hz : Valid (x i) x z)
    (hx : Fits n x) : (report x z).Sound x n := by
  have h : mark (accepts x z) = 0 ∨ mark (accepts x z) = 1 := by
    have := mark_le (accepts x z)
    omega
  refine ⟨h,?_,?_,hz.bounded.trans_lt (hx i),fun j => ?_⟩
  · simp [report,mark,accepts_iff hz]
  · simp_rw [chosen_weight hi]
    exact combination hz
  have he := weight_bound hz hx j
  rw [← chosen_weight hi,Report.signed,abs_le] at he
  simp only [report] at he ⊢
  omega

lemma zero_sound (h : pivot x = ⊥) (n : ℕ) : (report x (start 0)).Sound x n := by
  have hx := no_pivot h
  have hg : gcd x = 0 := Nat.eq_zero_of_zero_dvd
    (divides.mpr (fun i => by rw [hx i]))
  simp [Report.Sound,report,start,left,right,mark,h,hx,hg,accepts]

def answer (p : Setting n) (x : Row m) (r : Fin k → Row m) :=
  report x (state p x r p.rounds)

theorem sound (hx : Fits n x) (p : Setting n) (r : Fin k → Row m) :
    (answer p x r).Sound x n := by
  cases h : pivot x with
  | none =>
    rw [answer,on_zero h]
    exact zero_sound h n
  | some i => exact certificate_sound h (on_input h p r _) hx

theorem success (h : Works p table) (hx : Fits n x) : (answer p x table).flag = 1 := by
  apply (sound hx p table).2.1.mpr
  cases hi : pivot x with
  | none =>
    rw [answer,on_zero hi]
    exact (Nat.eq_zero_of_zero_dvd
      (divides.mpr (fun i => by rw [no_pivot hi i]))).symm
  | some i =>
    unfold answer state base
    rw [hi]
    exact (h x hx i (picked hi)).1

end ShortGCD.Bezout
