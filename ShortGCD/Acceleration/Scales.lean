module

public import ShortGCD.Acceleration.OneBand

@[expose] public section

/-! # The sequence of thresholds

The auxiliary scale doubles on each pass. A factor in the invariant
for the upper threshold absorbs all the polynomial losses.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset Deterministic.Initialization
open scoped Classical

variable {H k l m : ℕ}


def nextCut (H k l : ℕ) := slack H k l * l^2

namespace Scale

variable (q : Scale H k l)
include q

theorem slack_le : k ≤ slack H k l :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) k).trans (budget_le q.lpos (k^2) _)

theorem next_le : l*k ≤ nextCut H k l := by
  rw [mul_comm]
  exact Nat.mul_le_mul q.slack_le (Nat.le_self_pow (by decide) _)

theorem larger : k ≤ nextCut H k l :=
  (Nat.le_mul_of_pos_left k q.lpos).trans q.next_le

theorem top : k ≤ 2^(2*l) := by
  have := q.lpos
  exact (Nat.le_mul_of_pos_right _ (by positivity)).trans q.upper

theorem next : Scale H (nextCut H k l) (2*l) := by
  have h := q.lpos
  refine ⟨by have := q.large; omega,by have := q.opening; omega,by have := q.size; omega,?_,?_⟩
  · rw [Nat.mul_comm 2 l,pow_mul]
    exact (Nat.pow_le_pow_left q.lower _).trans
      ((budget_le h (k^2) (degree H)).trans (budget_le h _ 2))
  · have he : nextCut H k l * (2*(2*l))^(degree H+2) =
        (k*(2*l)^(degree H+2))^2 := by
      unfold nextCut slack
      rw [mul_assoc (k^2),← pow_add,mul_assoc (k^2),← mul_pow,
        show l*(2*(2*l)) = (2*l)^2 by ring,mul_pow k,← pow_mul,← pow_mul,Nat.mul_comm 2 (degree H+2)]
    rw [he,Nat.mul_comm 2 (2*l),pow_mul]
    exact Nat.pow_le_pow_left q.upper _

end Scale

def startScale (H : ℕ) :=
  2^(2*(1024 + (H+2) + sparseSize H + (degree H+2))+2)

theorem initial_scale (H : ℕ) : Scale H (2^startScale H) (startScale H) := by
  let m := 1024 + (H+2) + sparseSize H + (degree H+2)
  let t := 2*m+2
  let l := 2^t
  have hm : m ≤ l := (show m ≤ t by unfold t; omega).trans (Nat.lt_two_pow_self).le
  have h₀ : degree H+2 ≤ m := by unfold m; omega
  change Scale H (2^l) l
  refine ⟨by unfold m at hm; omega,by unfold m at hm; omega,by unfold m at hm; omega,
    le_rfl,?_⟩
  have h₁ : m < 2^m := Nat.lt_two_pow_self
  have h₂ : t+1 ≤ 2^(m+2) := by
    rw [pow_add,show (2:ℕ)^2=4 by decide]
    unfold t
    omega
  have h₃ : (t+1)*(degree H+2) ≤ l := by
    have h₄ := Nat.mul_le_mul h₂ (h₀.trans h₁.le)
    rw [← pow_add,show m+2+m=t by unfold t; omega] at h₄
    exact h₄
  have he : 2*l = 2^(t+1) := (pow_succ' _ _).symm
  rw [he,← pow_mul,← pow_add,← he]
  exact exp_le (by omega)

end ShortGCD.Acceleration
