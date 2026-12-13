module

public import ShortGCD.Packed.Contraction

@[expose] public section

/-! # The charge for a complete reduction

The potential is the number of bits already saved. We only add the
last drop to the budget once, even when several steps use the more
expensive bit construction.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {L : Menu} {U x y T H d i w r W : ℕ}

def Stopped (B x y T H z : ℕ) : Prop :=
  0 < z ∧ x.gcd y ∣ z ∧ (z ≤ (T*2^H)^2*x.gcd y ∨ B^64*z < x)

namespace Strategy

variable (P : Strategy M L U T H d)
include P

theorem descend (R : Room M U x) (hy : y ≤ x) (hb : M.B = 2^W) (hw : Current U x y w i)
    (hr : 2^r*w ≤ x) (hx : x ≤ M.B^64*w) :
    ∃ z j t, Stopped M.B x y T H z ∧ t*d+18000*r ≤ 18000*(64*W+H) ∧
      Layers M L (row U x y w i) t (row U x y z j) := by
  induction w using Nat.strong_induction_on generalizing i r with
  | h w ih =>
    have hl : r ≤ 64*W := by
      have h₁ := Nat.le_of_mul_le_mul_right (hr.trans hx) hw.pos
      rw [hb,←pow_mul,mul_comm W] at h₁
      exact le_of_not_gt fun h => (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge h₁
    by_cases hsmall : w ≤ (T*2^H)^2*x.gcd y
    · exact ⟨w,i,0,⟨hw.pos,hw.multiple,.inl hsmall⟩,by omega,.refl _⟩
    obtain ⟨z,h,t,hz,hg,he,h₁,h₂,h₃,h₄⟩ := P.step P.ops P.zero R hy hw (lt_of_not_ge hsmall)
    rcases lt_or_ge (M.B^64*z) x with hcross|hnext
    · exact ⟨z,i,t,⟨hz,hg,.inr hcross⟩,by omega,h₄⟩
    have hw' : z < w := by
      have h₅ := Nat.pow_le_pow_right (by decide : 0 < 2) (P.rate.trans_le h₁)
      have h₆ := (Nat.mul_le_mul_right z h₅).trans he
      omega
    obtain ⟨j,hj,hj'⟩ := advance P.ops R hw hz hg hw'.le hnext
    have hsave : 2^(r+h)*z ≤ x := by
      rw [pow_add,mul_assoc]
      exact (Nat.mul_le_mul_left _ he).trans hr
    obtain ⟨u,k,s,hu,hk,hs⟩ := ih z hw' hj hsave hnext
    refine ⟨u,k,t+1024+s,hu,?_,(h₄.trans hj').trans hs⟩
    rw [add_mul,add_mul]
    omega

theorem reduction (R : Room M U x) (hy : y ≤ x) (hb : M.B = 2^W) :
    ∃ z j t, Stopped M.B x y T H z ∧ t*d ≤ 18000*(64*W+H) ∧
      Layers M L (sources U x y) t (row U x y z j) := by
  have hp := R.pos
  have he : ratio U x 0*x = 1 := by
    rw [ratio,pow_zero,div_mul_cancel₀ _ (by positivity)]
  have h : Current U x y x 0 :=
    ⟨hp,le_rfl,Nat.gcd_dvd_left ..,by decide,he.ge,he.le.trans P.ops.le⟩
  obtain ⟨z,j,t,hz,ht,hl⟩ := P.descend (r:=0) R hy hb h (by simp)
    (Nat.le_mul_of_pos_left _ (pow_pos P.ops.base_pos _))
  exact ⟨z,j,t,hz,by simpa using ht,
    hl.start (union_subset (Subset.refl _) subset_union_left)⟩

end Strategy

end ShortGCD.Packed
