module

public import ShortGCD.Packed.Relations

@[expose] public section

/-! # Separation survives two differences

A large geometric ratio allows arbitrary signs and two comparable
integer multipliers. We will use this once for the actual values
and once for their signed coefficients.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset

namespace Prefix

variable {a b c d M T r s : ℕ} {x y z w : ℤ}

def Far (M a b : ℕ) := 32*M*a ≤ b ∨ 32*M*b ≤ a

theorem Far.flip (h : Far M a b) : Far M b a := Or.symm h

theorem Far.right (h : Far M a b) (g : Far M a c) : Far M a (max b c) := by
  rcases le_total b c with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]

theorem Far.max (h₁ : Far M a c) (h₂ : Far M a d)
    (h₃ : Far M b c) (h₄ : Far M b d) : Far M (max a b) (max c d) :=
  (((h₁.right h₂).flip).right (h₃.right h₄).flip).flip

theorem diff_bounds (h : Far M x.natAbs y.natAbs) (hm : 0 < M) :
    max x.natAbs y.natAbs ≤ 2*(x-y).natAbs ∧
    (x-y).natAbs ≤ 2*max x.natAbs y.natAbs := by
  have h₁ : 32*x.natAbs ≤ 32*M*x.natAbs :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hm)
  have h₂ : 32*y.natAbs ≤ 32*M*y.natAbs :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hm)
  unfold Far at h
  omega

theorem diff_large (h : Far M x.natAbs y.natAbs) (hm : 0 < M)
    (hx : 32*M*T ≤ x.natAbs) : 16*T ≤ (x-y).natAbs := by
  have h₁ := hx.trans ((le_max_left _ _).trans (diff_bounds h hm).1)
  have h₂ : 32*T ≤ 32*M*T := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hm)
  omega

private theorem dominant (hx : Far M x.natAbs y.natAbs) (hy : Far M z.natAbs w.natAbs)
    (hm : 0 < M) (hr : r ≤ M*s)
    (h : 32*M*max x.natAbs y.natAbs ≤ max z.natAbs w.natAbs) :
    8*(r*(x-y).natAbs) ≤ s*(z-w).natAbs := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ ≤ 2*(8*(M*s*(2*max x.natAbs y.natAbs))) := by
      have := (diff_bounds hx hm).2
      gcongr
    _ = s*(32*M*max x.natAbs y.natAbs) := by ring
    _ ≤ s*(2*(z-w).natAbs) := Nat.mul_le_mul_left _ (h.trans (diff_bounds hy hm).1)
    _ = _ := by ring

theorem mix_large (hm : 0 < M) (hr : r ≤ M*s) (hs : s ≤ M*r)
    (hx : 32*M*T ≤ x.natAbs) (hz : 32*M*T ≤ z.natAbs)
    (h₁ : Far M x.natAbs y.natAbs) (h₂ : Far M z.natAbs w.natAbs)
    (h₃ : Far M (max x.natAbs y.natAbs) (max z.natAbs w.natAbs)) :
    4*(r+s)*T ≤ ((r:ℤ)*(x-y)-s*(z-w)).natAbs := by
  have h₄ := Nat.mul_le_mul_left r (diff_large h₁ hm hx)
  have h₅ := Nat.mul_le_mul_left s (diff_large h₂ hm hz)
  rw [mul_left_comm] at h₄ h₅
  rw [mul_assoc,add_mul]
  have h₆ : 8*(r*(x-y).natAbs) ≤ s*(z-w).natAbs ∨
      8*(s*(z-w).natAbs) ≤ r*(x-y).natAbs :=
    h₃.imp (dominant h₁ h₂ hm hr) (dominant h₂ h₁ hm hs)
  rw [←Int.natAbs_natCast r,←Int.natAbs_mul,←Int.natAbs_natCast s,←Int.natAbs_mul] at h₆
  have h₇ : ((r:ℤ)*(x-y)).natAbs = r*(x-y).natAbs := by simp [Int.natAbs_mul]
  have h₈ : ((s:ℤ)*(z-w)).natAbs = s*(z-w).natAbs := by simp [Int.natAbs_mul]
  omega

end Prefix

end ShortGCD.Packed
