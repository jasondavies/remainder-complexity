module

public import ShortGCD.Space.Tree
public import ShortGCD.Space.Function
public import ShortGCD.Space.Table

@[expose] public section

/-! # Setting the recursion depth from the two inputs

Within a table of size `cap T` ordinary divisions reach the last
available term after exactly `T` calls. The next remainder is 1,
and the one after it is zero. This makes a clock for the binary
recursion without supplying an index or a third input.
-/

namespace ShortGCD.Space
open Search

variable {i j m n T B d : ℕ}

def chain : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => node (chain n) (chain (n+1))

lemma chain_lt (n : ℕ) : chain n < chain (n+1) := by
  cases n with
  | zero => exact Nat.zero_lt_one
  | succ n => exact node_gt_right ..

lemma chain_strict : StrictMono chain := strictMono_nat_of_lt_succ chain_lt

lemma chain_le (n : ℕ) : chain (n+1) ≤ cap n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change node (chain n) (chain (n+1)) ≤ cap (n+1)
    exact cap_node ((chain_lt n).le.trans ih) ih

lemma cap_lt (n : ℕ) : cap n < chain (n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change node (cap n) (cap n) < node (chain (n+1)) (chain (n+2))
    have h := chain_lt (n+1)
    simp only [node,Nat.pair,lt_self_iff_false,ite_false,h,ite_true]
    have he := Nat.mul_self_le_mul_self ih
    nlinarith

lemma chain_next (k : ℕ) : chain (k+2) = node (chain k) (chain (k+1)) := by rw [chain]

lemma chain_bound (h : i ≤ T+1) : chain i ≤ cap T :=
  (chain_strict.monotone h).trans (chain_le T)

namespace Table

variable (C : Table (cap T) B d)

lemma chain_rem (hd : ∀ k, chain (k+2) ≠ d) (h : m+1 ≤ T) :
    C.val (chain m) % C.val (chain (m+1)) = C.val (chain (m+2)) := by
  have hb := chain_bound (show m+2 ≤ T+1 by omega)
  rw [chain_next] at hb ⊢
  exact C.strict (chain_lt m) hb (by rw [← chain_next]; exact hd m)

lemma last_rem : C.val (chain T) % C.val (chain (T+1)) = 1 :=
  C.drop (chain_lt T) (chain_le T) (by rw [← chain_next]; exact cap_lt T)

lemma after (hd : ∀ k, chain (k+2) ≠ d) (m n : ℕ) (ht : m+2*n+1 = T) :
    let x := C.val (chain m)
    let y := C.val (chain (m+1))
    clock (x%y) (y%(x%y)) = n := by
  dsimp
  induction n generalizing m with
  | zero =>
    have he : m+1 = T := by omega
    rw [C.chain_rem hd he.le,show m+2 = T+1 by omega,he,C.last_rem,clock,dite_eq_left (Or.inr (Nat.mod_one _))]
  | succ n ih =>
    have hv := C.pos (chain_bound (show m+3 ≤ T+1 by omega))
    have hu := C.pos (chain_bound (show m+4 ≤ T+1 by omega))
    have h : ¬(C.val (chain (m+3)) = 0 ∨
        C.val (chain (m+2)) % C.val (chain (m+3)) = 0) := by
      rw [C.chain_rem hd (by omega)]
      exact not_or.mpr ⟨hv.ne',hu.ne'⟩
    rw [C.chain_rem hd (by omega),C.chain_rem hd (by omega),clock,dite_eq_right h]
    exact congrArg Nat.succ (ih (m+2) (by omega))

end Table


lemma root_large (n i j : ℕ) : 1 < root n i j :=
  (node_gt_one ..).trans_le (root_along ..).le

lemma off_chain (n k : ℕ) : chain (k+2) ≠ root (n+1) 0 1 := by
  rw [chain_next,root]
  intro he
  obtain ⟨hl,hr⟩ := node_eq.mp he
  have ha : Along (chain k) (chain (k+1)) := by
    cases k with
    | zero => have := root_large n 0 (node 0 1); change 0 = _ at hl; omega
    | succ k => rw [chain_next]; exact .step .here
  rw [hl,hr] at ha
  exact Nat.zero_ne_one (((root_along ..).trans ha).fork (root_along ..))

namespace Table

variable {N : ℕ} (C : Table N B d)

/-- The only permitted exception is at the very last combination.
No intermediate call encounters this exception. -/
lemma combine_eval (n : ℕ) (h : i < j) (hb : root n i j ≤ N)
    (hd : d = 0 ∨ root n i j ≤ d) :
    combine n (C.val i) (C.val j) = if root n i j = d then 1 else C.val (root n i j) := by
  induction n generalizing i j with
  | zero =>
    rw [root] at hb
    rw [combine,root,C.rem h ((node_gt_right ..).le.trans hb)]
    simp [hb]
  | succ n ih =>
    rw [root] at hb hd ⊢
    have hl := node_gt_left (root n i (node i j)) (root n j (node i j))
    have hr := node_gt_right (root n i (node i j)) (root n j (node i j))
    have hz := (node_gt_right i (node i j)).trans_le (root_along n i (node i j)).le
    have ht := root_large n i (node i j)
    have hw := root_large n j (node i j)
    have hv := node_gt_one i j
    have hzl : node i j ≠ d := by omega
    have hll : root n i (node i j) ≠ d := by omega
    have hrl : root n j (node i j) ≠ d := by omega
    rw [combine,C.strict h (hz.le.trans (hl.le.trans hb)) hzl,
      ih (node_gt_left ..) (hl.le.trans hb) (by omega),ite_eq_right hll,
      ih (node_gt_right ..) (hr.le.trans hb) (by omega),ite_eq_right hrl,
      C.rem (children n h _) (hr.le.trans hb)]
    simp [hb]

theorem test {n : ℕ} (D : Table (cap (2*n+1)) B d)
    (hc : ∀ k, chain (k+2) ≠ d) (hd : d = 0 ∨ root n 0 1 ≤ d) :
    separate (D.val 0) (D.val 1) =
      if root n 0 1 = d then 1 else D.val (root n 0 1) := by
  have ht := D.after hc 0 n (by omega)
  change clock (D.val 0 % D.val 1) (D.val 1 % (D.val 0 % D.val 1)) = n at ht
  rw [separate,value,ht]
  exact D.combine_eval n Nat.zero_lt_one (bound n) hd

theorem ordinary (n : ℕ) (D : Table (cap (2*n+1)) B 0) :
    separate (D.val 0) (D.val 1) = D.val (root n 0 1) := by
  rw [D.test (fun k => by rw [chain_next]; have := node_gt_one (chain k) (chain (k+1)); omega)
    (.inl rfl),ite_eq_right (by have := root_large n 0 1; omega)]

theorem exception (n : ℕ) (D : Table (cap (2*(n+1)+1)) B (root (n+1) 0 1)) :
    separate (D.val 0) (D.val 1) = 1 := by
  rw [D.test (off_chain n) (.inr le_rfl),ite_eq_left rfl]

end Table

end ShortGCD.Space
