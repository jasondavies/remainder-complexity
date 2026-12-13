module

public import ShortGCD.WordGrid

@[expose] public section

/-! # Building coefficients from a bounded number of digits

A small displacement can be multiplied by a prescribed large integer
using words for the digits only. All intermediate multiples are bounded
by the final multiple.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item

def digits (B : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | d+1, a => insert (a%B) (digits B d (a/B))

variable {M : Device} {B d e n a b : ℕ} {U : Finset Item} {z x : ℝ}

theorem digits_card : #(digits B d a) ≤ d := by
  induction d generalizing a with
  | zero => simp [digits]
  | succ d ih =>
    rw [digits]
    exact (card_insert_le ..).trans (Nat.add_le_add_right (ih (a:=a/B)) _)

theorem digits_lt (hp : 0 < B) (h : n ∈ digits B d a) : n < B := by
  induction d generalizing a with
  | zero => simp [digits] at h
  | succ d ih =>
    rw [digits,mem_insert] at h
    rcases h with rfl|h
    · exact Nat.mod_lt _ hp
    · exact ih h

def Small (M : Device) (z : ℝ) : Prop := 2*(M.B:ℝ)^16*|z| ≤ M.Z

def Loaded (M : Device) (d a : ℕ) : Prop := a < M.B^d ∧ digits M.B d a ⊆ M.consts

theorem bounded_multiple (hab : a ≤ b) (h : |(b:ℝ)*z| ≤ M.Z) :
    |(a:ℝ)*z| ≤ M.Z := by
  rw [abs_mul,Nat.abs_cast] at h ⊢
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (abs_nonneg _)).trans h

theorem Device.Reach.horner (h : M.Reach U e (raw z)) (hp : 0 < M.B)
    (hs : Small M z) (hl : Loaded M d a) (ht : |(a:ℝ)*z| ≤ M.Z) :
    M.Reach U (e+1+2*d) (raw (a*z)) := by
  induction d generalizing a with
  | zero =>
    have ha := hl.1
    rw [pow_zero] at ha
    have he : (a:ℝ)*z = z-z := by simp [show a = 0 by omega]
    rw [he] at ht ⊢
    exact (h.subR h ht).depth (by omega)
  | succ d ih =>
    have he := Nat.mod_add_div a M.B
    have hle : M.B*(a/M.B) ≤ a := by omega
    have hd : a/M.B ≤ a := Nat.div_le_self _ _
    have ht' := bounded_multiple hd ht
    have hl' : Loaded M d (a/M.B) := by
      constructor
      · rw [Nat.div_lt_iff_lt_mul hp,← pow_succ]
        exact hl.1
      · exact (subset_insert ..).trans hl.2
    have h₁ := ih hl' ht'
    have hb := bounded_multiple hle ht
    rw [Nat.cast_mul,mul_assoc] at hb
    have h₂ := h₁.timesB hb
    have hr := bounded_multiple (Nat.mod_le a M.B) ht
    have h₃ := (Device.Reach.const (hl.2 (mem_insert_self ..))).mulR h hs hr
    have eq : (a:ℝ)*z = (M.B:ℝ)*((a/M.B:ℕ)*z)+(a%M.B:ℕ)*z := by
      have h' := congrArg (fun n : ℕ => (n:ℝ)) he
      push_cast at h'
      linear_combination -z*h'
    rw [eq] at ht ⊢
    rw [show e+1+2*(d+1) = e+1+2*d+1+1 by omega]
    exact h₂.addR (h₃.depth (by omega)) ht

end ShortGCD.FixedRegister.Pulses
