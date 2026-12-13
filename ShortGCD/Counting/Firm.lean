module

public import ShortGCD.Counting.Profile
public import ShortGCD.Counting.Main

@[expose] public section

/-! # Simultaneous high joint prices for arbitrary competing computations
-/

noncomputable section

namespace ShortGCD.Counting

open Finset Real
open scoped Classical


open Filter Packed.Graph Deterministic

namespace Profile

variable {n l Y : ℕ} {c : Code} {x : Point}

/-- All inputs in this set also meet the explicit short-budget bounds. -/
def firm (n : ℕ) (c : Code) :=
  hard n c \ bad (pairs n) n (11*loss n + 1)

lemma removed (hn : 4 ≤ n) :
    2^(11*loss n+1) * #(bad (pairs n) n (11*loss n + 1)) ≤ 2^(2*n) := by
  let r := 11*loss n+1
  have ht := count (n:=n) (G:=pairs n) (fun _ hx => pairs_box hn hx)
    (Nat.cast_nonneg (α:=ℝ) r)
  have he : (2:ℝ)^r * (#(bad (pairs n) n r):ℝ) ≤ 2^(2*n) := by
    apply (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 2^r)).trans_eq
    rw [←rpow_natCast 2 r,←rpow_add (by norm_num),←rpow_natCast 2 (2*n)]
    congr 1
    push_cast
    ring
  have hr : (r:ℝ) = 11*loss n + 1 := by unfold r; push_cast; rfl
  rw [hr] at he
  exact_mod_cast he

theorem many :
    ∀ᶠ n : ℕ in atTop, ∃ c : Code, c.length ≤ sizeCost (2^n) ∧
      2^(2*n) ≤ 2^(12*loss n) * #(firm n c) := by
  filter_upwards [eventually_ge_atTop 4, many_hard] with n hn hh
  obtain ⟨c,hc,hs⟩ := hh
  have hu := (removed hn).trans hs
  rw [pow_succ,mul_assoc] at hu
  have hi := Nat.le_of_mul_le_mul_left hu (by positivity)
  have he : #(hard n c) ≤ 2 * #(firm n c) := by
    have ht : #(hard n c) - #(bad (pairs n) n (11*loss n + 1)) ≤ #(firm n c) :=
      le_card_sdiff ..
    omega
  refine ⟨c,hc,hs.trans ((Nat.mul_le_mul_left _ he).trans ?_)⟩
  rw [← mul_assoc, ← pow_succ]
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by decide) (by have := loss_pos n; omega)

theorem price (hn : 4 ≤ n) (hx : x ∈ firm n c) {g : Graph l} {a : Flags l}
    (h : Corpus g.support) (ha : g.Valid (pairs n) Y x a) :
    (2*n-2*(11*loss n+1))*log 2 <
      log (g.cost (pairs n) x a) + expense n #(compound g.support) := by
  obtain ⟨hs,hb⟩ := mem_sdiff.mp hx
  exact trade (fun _ hp => pairs_box hn hp) (hard_hit hs).1 hb h ha

end Profile

end ShortGCD.Counting
