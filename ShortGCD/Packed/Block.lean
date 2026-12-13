module

public import ShortGCD.Packed.Iteration

@[expose] public section

/-! # A constant charge per W bits -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {A : Archive} {L : Menu} {p : Schedule} {x y r : ℕ}

def blockFactor := perTick*4000000+(2^90*refillCost+readerCost)+
  2*refillCost+2+16

private theorem total_cost (u v c n m H d W : ℕ)
    (hn : (n+330)*d ≤ 4000000*W) (hm : m*d ≤ W) (hd : d ≤ W) (hh : H*d ≤ W) :
    (u*330+(u*n+(c+m*2*v+1+0))+1+4*(4*H))*d ≤
      (u*4000000+c+2*v+2+16)*W := by
  calc
    _ = u*((n+330)*d)+c*d+2*v*(m*d)+2*d+16*(H*d) := by ring
    _ ≤ u*(4000000*W)+c*W+2*v*W+2*W+16*W := by gcongr
    _ = _ := by ring

namespace Setup

variable (P : Setup M A L p)
include P

theorem block_bound : blockCost p L*p.d ≤ blockFactor*p.W :=
  total_cost perTick refillCost (2^90*refillCost+readerCost) p.n #L.items p.H p.d p.W
    P.length P.count P.width P.budget

theorem descent (hx : 0 < x) (hy : y < x) (hu : x ≤ 2^p.N) (hz : M.Z = p.k*(x:ℝ))
    (hr : x ≤ 2^r*x.gcd y) :
    ∃ t, t*p.d ≤ blockFactor*(r+p.W) ∧
      Route (initial M A L p.total x y) t {↑(x.gcd y)} := by
  have hp := P.ops.rate.trans_le P.width
  let m := r/p.W+1
  have hm : r ≤ p.W*m ∧ p.W*m ≤ r+p.W := by
    unfold m
    have h₁ := Nat.mod_add_div r p.W
    have h₂ := Nat.mod_lt r hp
    rw [Nat.mul_succ]
    omega
  have hh : x ≤ M.B^m*x.gcd y := by
    rw [P.base,←pow_mul]
    exact hr.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hm.1))
  refine ⟨_,?_,P.repeat_blocks hx hy hu hz hh⟩
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right m P.block_bound).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hm.2)

end Setup

end ShortGCD.Packed
