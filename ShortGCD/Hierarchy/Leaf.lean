module

public import ShortGCD.Space.Depth
public import ShortGCD.Search.Count

@[expose] public section

/-! # A third register for a branch off the Euclidean chain

Use six consecutive Euclidean values. The third and sixth have
disjoint pairs of immediate operands. Computing a remainder of
those two values requires three live positions even when both
original inputs can be reloaded.
-/

namespace ShortGCD.Hierarchy

open Search Space Finset

variable {a b c i j l t x : ℕ} {S : Finset ℕ}

lemma pair_needs (h : a < b) : Needs 2 {a,b,node a b} (node a b) := by
  have he := (Needs.one a).join (Needs.one b) (by simp [h.ne])
  rw [show insert (node a b) ({a} ∪ {b} : Finset ℕ) = {a,b,node a b} from by
    ext
    simp only [mem_insert,mem_union,mem_singleton]
    tauto] at he
  exact he

/-- The block starts at Euclidean index `6*i`. -/
def atom (i : ℕ) := node (chain (6*i+2)) (chain (6*i+5))

def triple (j : ℕ) : Finset ℕ := {chain j,chain (j+1),chain (j+2)}

def block (i : ℕ) := insert (atom i) (triple (6*i) ∪ triple (6*i+3))

lemma triple_needs (j : ℕ) : Needs 2 (triple j) (chain (j+2)) := by
  rw [triple,chain_next]
  exact pair_needs (chain_lt _)

lemma mem_triple : x ∈ triple j ↔ ∃ t, j ≤ t ∧ t < j+3 ∧ x = chain t := by
  simp only [triple,mem_insert,mem_singleton]
  refine ⟨?_,?_⟩
  · rintro (rfl|rfl|rfl)
    · exact ⟨_,le_rfl,by omega,rfl⟩
    · exact ⟨j+1,by omega,by omega,rfl⟩
    exact ⟨j+2,by omega,by omega,rfl⟩
  rintro ⟨t,ht,ht',rfl⟩
  rcases (show t = j ∨ t = j+1 ∨ t = j+2 by omega) with rfl|rfl|rfl <;> simp

lemma triples (j : ℕ) : Disjoint (triple j) (triple (j+3)) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨t,_,ht,rfl⟩ := mem_triple.mp hx
  obtain ⟨s,hs,_,he⟩ := mem_triple.mp hy
  exact (chain_strict (ht.trans_le hs)).ne he

theorem atom_needs (i : ℕ) : Needs 3 (block i) (atom i) :=
  (triple_needs (6*i)).join (triple_needs (6*i+3)) (triples _)

lemma atom_strict : StrictMono atom := by
  intro i j h
  exact node_lt (chain_strict (by omega)) (chain_strict (by omega))

lemma atom_off (i t : ℕ) : atom i ≠ chain t := by
  have hm := node_gt_one (chain (6*i+2)) (chain (6*i+5))
  match t with
  | 0 => exact ((Nat.zero_lt_one.trans hm).ne')
  | 1 => exact hm.ne'
  | t+2 =>
    rw [chain_next,atom]
    intro e
    obtain ⟨ha,hb⟩ := node_eq.mp e
    have := chain_strict.injective ha
    have := chain_strict.injective hb
    omega

lemma along_chain (h : Along a (chain t)) : ∃ s, a = chain s := by
  induction t with
  | zero =>
    have he : a ≤ 0 := h.le
    exact ⟨0,Nat.eq_zero_of_le_zero he⟩
  | succ t ih =>
    cases t with
    | zero =>
      have he : a ≤ 1 := h.le
      rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
      · exact ⟨0,rfl⟩
      exact ⟨1,rfl⟩
    | succ t =>
      rw [chain_next] at h
      rcases h.unroll with he|he
      · exact ⟨t+2,he⟩
      exact ih he

lemma atom_not_along (i t : ℕ) : ¬ Along (atom i) (chain t) := by
  intro h
  obtain ⟨s,hs⟩ := along_chain h
  exact atom_off i s hs

lemma atom_unique (ha : Along (atom i) (atom j)) : i = j := by
  rcases ha.unroll with he|he
  · exact atom_strict.injective he
  exact (atom_not_along _ _ he).elim

lemma atom_branch (ha : Along (atom i) x) (hb : Along (atom j) x) : i = j := by
  rcases ha.linear hb with h|h
  · exact atom_unique h
  exact (atom_unique h).symm

end ShortGCD.Hierarchy
