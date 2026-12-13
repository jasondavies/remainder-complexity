module

public import ShortGCD.Space.Live
public import ShortGCD.TotalGuess

@[expose] public section

/-! # Depth of a divisor chain

Counting right operands separates the values needed to make a leaf
from every return value of the binary recursion.
-/

namespace ShortGCD.Space
open Search Finset

variable {a b i j k m n t x y : ℕ}

def depth (x : ℕ) : ℕ :=
  if _h : x < 2 then 0 else depth (Nat.unpair (x-2)).2 + 1
termination_by x
decreasing_by
  have h := Nat.right_le_pair (Nat.unpair (x-2)).1 (Nat.unpair (x-2)).2
  rw [Nat.pair_unpair] at h
  omega

@[simp] lemma depth_zero : depth 0 = 0 := by rw [depth]; simp
@[simp] lemma depth_one : depth 1 = 0 := by rw [depth]; simp

@[simp] lemma depth_node (i j : ℕ) : depth (node i j) = depth j+1 := by
  rw [depth,dite_eq_right (show ¬node i j < 2 by have := node_gt_one i j; omega)]
  simp [node]

@[simp] lemma depth_chain (n : ℕ) : depth (chain (n+1)) = n := by
  induction n with
  | zero => exact depth_one
  | succ n ih => rw [chain_next,depth_node,ih]

@[simp] lemma depth_root (n i j : ℕ) : depth (root n i j) = depth j + 2*n + 1 := by
  induction n generalizing i j with
  | zero => simp [root]
  | succ n ih => rw [root,depth_node,ih,depth_node]; omega

lemma tree_depth (hx : x ∈ tree n i j) : depth j + n < depth x := by
  induction n generalizing i j with
  | zero => simp [tree] at hx; simp [hx]
  | succ n ih =>
    simp only [tree,mem_insert,mem_union] at hx
    rcases hx with rfl|hx|hx
    · rw [depth_root]; omega
    · have h := ih hx
      rw [depth_node] at h
      omega
    have h := ih hx
    rw [depth_node] at h
    omega

end ShortGCD.Space
