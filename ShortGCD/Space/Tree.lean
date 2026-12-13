module

public import ShortGCD.Space.Pebbles

@[expose] public section

/-! # A complete binary tree of distinct remainder expressions

Split an ordered pair `i < j` at `z = node i j` into the pairs
`(i,z)` and `(j,z)`. Recursively combine the two resulting values
by a remainder. Even when many of the intermediate operands are
shared, the two trees of return values are disjoint. Following
successive divisor codes recovers the branch that produced a value.
-/

namespace ShortGCD.Space
open Search Finset

variable {a b c d i j k l m n t z : ℕ}

/-- `a` occurs on the chain of successive right operands of `z`. -/
inductive Along (a : ℕ) : ℕ → Prop
  | here : Along a a
  | step {i j : ℕ} : Along a j → Along a (node i j)

namespace Along

lemma le (h : Along a b) : a ≤ b := by
  induction h with
  | here => exact le_rfl
  | step _ ih => exact ih.trans (node_gt_right ..).le

lemma trans (h : Along a b) (e : Along b c) : Along a c := by
  induction e with
  | here => exact h
  | step _ ih => exact .step ih

lemma unroll (h : Along a (node i j)) : a = node i j ∨ Along a j := by
  generalize he : node i j = d at h
  cases h with
  | here => exact .inl rfl
  | step h =>
    obtain ⟨rfl,rfl⟩ := node_eq.mp he
    exact .inr h

lemma linear (h : Along a z) (e : Along b z) : Along a b ∨ Along b a := by
  induction h with
  | here => exact .inr e
  | step h ih =>
    rcases e.unroll with rfl|he
    · exact .inl (.step h)
    exact ih he

lemma same (h : Along (node i z) (node j z)) : i = j := by
  rcases h.unroll with he|he
  · exact (node_eq.mp he).1
  exact ((node_gt_right i z).not_ge he.le).elim

lemma fork (h : Along (node i z) a) (e : Along (node j z) a) : i = j := by
  rcases h.linear e with h|h
  · exact h.same
  exact h.same.symm

end Along

/-- Code of the return value after `n` levels of branching. -/
def root : ℕ → ℕ → ℕ → ℕ
  | 0,i,j => node i j
  | n+1,i,j => node (root n i (node i j)) (root n j (node i j))

/-- Only the return values, with no charge for creating the leaves. -/
def tree : ℕ → ℕ → ℕ → Finset ℕ
  | 0,i,j => {node i j}
  | n+1,i,j => insert (root (n+1) i j) (tree n i (node i j) ∪ tree n j (node i j))

lemma root_mem (n i j : ℕ) : root n i j ∈ tree n i j := by
  cases n <;> simp [tree,root]

lemma root_along (n i j : ℕ) : Along (node i j) (root n i j) := by
  induction n generalizing i j with
  | zero => exact .here
  | succ n ih =>
    rw [root]
    exact .step ((Along.step .here).trans (ih j (node i j)))

lemma tree_along (he : z ∈ tree n i j) : Along (node i j) z := by
  induction n generalizing i j with
  | zero =>
    rw [tree,mem_singleton] at he
    exact he ▸ .here
  | succ n ih =>
    rw [tree,mem_insert,mem_union] at he
    rcases he with rfl|he|he
    · exact root_along ..
    · exact (Along.step .here).trans (ih he)
    · exact (Along.step .here).trans (ih he)

lemma tree_large (he : z ∈ tree n i j) : 1 < z :=
  (node_gt_one ..).trans_le (tree_along he).le

lemma tree_disjoint (n : ℕ) (h : i < j) (z : ℕ) : Disjoint (tree n i z) (tree n j z) :=
  disjoint_left.mpr fun _ ha hb => h.ne ((tree_along ha).fork (tree_along hb))

/-- The two trees require an additional live value at each level. -/
theorem tree_space (n : ℕ) (h : i < j) : Needs (n+1) (tree n i j) (root n i j) := by
  induction n generalizing i j with
  | zero => exact Needs.one _
  | succ n ih =>
    rw [tree,root]
    exact (ih (node_gt_left ..)).join (ih (node_gt_right ..)) (tree_disjoint n h _)

lemma node_inc (hi : i ≤ k) (hj : j ≤ l) (h : i < k ∨ j < l) :
    node i j < node k l := by
  rcases hi.eq_or_lt with rfl|hi
  · exact Nat.add_lt_add_right (Nat.pair_lt_pair_right _ (h.resolve_left (lt_irrefl _))) _
  rcases hj.eq_or_lt with rfl|hj
  · exact Nat.add_lt_add_right (Nat.pair_lt_pair_left _ hi) _
  exact node_lt hi hj

lemma root_inc (n : ℕ) (hi : i ≤ k) (hj : j ≤ l) (h : i < k ∨ j < l) :
    root n i j < root n k l := by
  induction n generalizing i j k l with
  | zero => exact node_inc hi hj h
  | succ n ih =>
    have he := node_inc hi hj h
    rw [root,root]
    exact node_lt (ih hi he.le (.inr he)) (ih hj he.le (.inr he))

lemma children (n : ℕ) (h : i < j) (z : ℕ) : root n i z < root n j z :=
  root_inc n h.le le_rfl (.inl h)

lemma root_bound (n : ℕ) (hi : i ≤ cap t) (hj : j ≤ cap t) :
    root n i j ≤ cap (t+2*n+1) := by
  induction n generalizing i j t with
  | zero => simpa [root] using cap_node hi hj
  | succ n ih =>
    have hn := cap_node hi hj
    have hl := cap_mono (Nat.le_succ t)
    rw [root,show t+2*(n+1)+1 = (t+1+2*n+1)+1 by omega]
    exact cap_node (ih (hi.trans hl) hn) (ih (hj.trans hl) hn)

lemma bound (n : ℕ) : root n 0 1 ≤ cap (2*n+1) := by
  simpa using root_bound n (Nat.zero_le (cap 0)) (cap_ge 0)

theorem binary (n : ℕ) {P Q : Finset ℕ} (hw : Walk n P Q)
    (hp : P ⊆ {0,1}) : root n 0 1 ∉ Q := by
  intro he
  have hd : Disjoint P (tree n 0 1) := by
    apply disjoint_left.mpr
    intro x hx ht
    have := tree_large ht
    have hx' := hp hx
    simp at hx'
    omega
  exact Nat.not_succ_le_self n ((tree_space n (by decide : 0 < 1)).lower hw hd he)

end ShortGCD.Space
