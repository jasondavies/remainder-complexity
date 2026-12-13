module

public import ShortGCD.Space.Upper
public import ShortGCD.Space.Peak

@[expose] public section

/-! # Examples at a prescribed number of Euclidean divisions

For odd length the last table entry is followed by the unit.
For even length make the chain hit the unit one step earlier.
This exceptional entry has the full return depth and differs
from the root, so no call in the data tree sees the exception.
-/

namespace ShortGCD.Space
open Search TotalGuess Finset

variable {N T d B k n i j m : ℕ}

namespace Table

variable (C : Table (cap T) B d)

lemma length_to (hm : m ≤ T) (hc : ∀ j < m, chain (j+2) ≠ d)
    (ht : C.val (chain m) % C.val (chain (m+1)) = 1) :
    divisions (C.val 0) (C.val 1) = m+2 := by
  have count (i : ℕ) (hi : i ≤ m) :
      divisions (C.val (chain i)) (C.val (chain (i+1))) = m-i+2 := by
    induction hi using Nat.decreasingInduction with
    | self =>
      rw [divisions_step _ (C.pos (chain_bound (by omega))).ne',ht,
        divisions_step _ Nat.one_ne_zero,Nat.mod_one,divisions_zero]
      omega
    | of_succ j hj ih =>
      have h := chain_bound (show j+2 ≤ T+1 by omega)
      have he : C.val (chain j) % C.val (chain (j+1)) = C.val (chain (j+2)) := by
        rw [chain_next] at h ⊢
        exact C.strict (chain_lt j) h (by rw [← chain_next]; exact hc j hj)
      rw [divisions_step _ (C.pos (chain_bound (by omega))).ne',he,ih]
      omega
  exact count 0 (Nat.zero_le m)

lemma odd (D : Table (cap (2*n+1)) B 0) : divisions (D.val 0) (D.val 1) = 2*n+3 := by
  apply D.length_to le_rfl _ D.last_rem
  intro j _
  rw [chain_next]
  exact Nat.ne_of_gt (Nat.zero_lt_one.trans (node_gt_one ..))

lemma even (D : Table (cap (2*n+1)) B (chain (2*n+2))) :
    divisions (D.val 0) (D.val 1) = 2*n+2 := by
  apply D.length_to (Nat.le_succ _) (fun j hj =>
    (chain_strict (show j+2 < 2*n+2 by omega)).ne)
  rw [D.rem (chain_lt _) (chain_bound (by omega)),← chain_next]
  simp

lemma data (D : Table N B d) (n : ℕ) (h : i < j) (hb : root n i j ≤ N)
    (hd : depth (root n i j) ≤ depth d) (hne : root n i j ≠ d) :
    combine n (D.val i) (D.val j) = D.val (root n i j) := by
  induction n generalizing i j with
  | zero =>
    rw [root] at hb hne
    rw [combine,root]
    exact D.strict h hb hne
  | succ n ih =>
    rw [root] at hb hne ⊢
    have hl := node_gt_left (root n i (node i j)) (root n j (node i j))
    have hr := node_gt_right (root n i (node i j)) (root n j (node i j))
    have hz := (node_gt_right i (node i j)).trans_le (root_along n i (node i j)).le
    rw [depth_root] at hd
    have hv : depth (node i j) < depth d := by rw [depth_node]; omega
    have hw (z : ℕ) : depth (root n z (node i j)) < depth d := by
      rw [depth_root,depth_node]; omega
    rw [combine,D.strict h (hz.le.trans (hl.le.trans hb)) (ne_of_apply_ne depth hv.ne),
      ih (node_gt_left ..) (hl.le.trans hb) (hw i).le (ne_of_apply_ne depth (hw i).ne),
      ih (node_gt_right ..) (hr.le.trans hb) (hw j).le (ne_of_apply_ne depth (hw j).ne)]
    exact D.strict (children n h _) hb hne

lemma even_answer (D : Table (cap (2*n+1)) B (chain (2*n+2))) (hn : 0 < n) :
    separate (D.val 0) (D.val 1) = D.val (root n 0 1) := by
  have h₁ := D.pos (cap_ge (2*n+1))
  have h₂ : 0 < D.val 0 % D.val 1 := by
    by_contra! h
    have := D.even
    rw [divisions_step _ h₁.ne',Nat.eq_zero_of_le_zero h,divisions_zero] at this
    omega
  have h := input_count (D.val 0) (D.val 1) h₁ h₂
  rw [D.even] at h
  have hc : clock (D.val 0 % D.val 1) (D.val 1 % (D.val 0 % D.val 1)) = n := by omega
  rw [separate,value,hc]
  apply D.data n Nat.zero_lt_one (bound n)
  · rw [depth_root,depth_one,depth_chain]
    omega
  cases n with
  | zero => omega
  | succ n => exact (off_chain n _).symm

end Table

lemma Table.capacity (C : Table (cap (2*n+1)) B d)
    (he : separate (C.val 0) (C.val 1) = C.val (root n 0 1))
    {P : Finset ℕ} (h : Live B k (C.val 0) (C.val 1) P)
    (hu : separate (C.val 0) (C.val 1) ∈ P) : n+2 ≤ k := by
  rw [he] at hu
  exact peak n (C.walk (cap_ge _) h).2 (empty_subset _) (C.mem.mpr ⟨bound _,hu⟩)

/-- At every division count at least three there are arbitrarily
large coprime inputs attaining the bound, for all storage limits
at once. -/
theorem extremal (B A L : ℕ) (hL : 3 ≤ L) :
    ∃ a b : ℕ, b < a ∧ A < b ∧ Nat.Coprime a b ∧ divisions a b = L ∧
      ∀ k, Live B k a b {separate a b} ↔ L/2+1 ≤ k := by
  let n := L/2-1
  have hn := cap_ge (2*n+1)
  have aux {d : ℕ} (C : Table (cap (2*n+1)) (B+A) d) (hl : divisions (C.val 0) (C.val 1) = L)
      (he : separate (C.val 0) (C.val 1) = C.val (root n 0 1)) :
      ∀ k, Live B k (C.val 0) (C.val 1) {separate (C.val 0) (C.val 1)} ↔ L/2+1 ≤ k := by
    intro k
    constructor
    · intro h
      have ht := C.capacity he (h.raise (Nat.le_add_right B A)) (mem_singleton_self _)
      unfold n at ht
      omega
    intro h
    exact sufficient B _ _ (C.pos hn) (by rwa [hl])
  by_cases ho : L = 2*n+3
  · obtain ⟨C⟩ := table (cap (2*n+1)) (B+A) 0
    exact ⟨_,_,C.order Nat.zero_lt_one hn,by have := C.large hn; omega,
      C.cop Nat.zero_lt_one hn,C.odd.trans ho.symm,aux C (C.odd.trans ho.symm) (C.ordinary _)⟩
  have he : L = 2*n+2 := by unfold n at *; omega
  obtain ⟨C⟩ := table (cap (2*n+1)) (B+A) (chain (2*n+2))
  exact ⟨_,_,C.order Nat.zero_lt_one hn,by have := C.large hn; omega,C.cop Nat.zero_lt_one hn,
    C.even.trans he.symm,aux C (C.even.trans he.symm) (C.even_answer (by omega))⟩

end ShortGCD.Space
