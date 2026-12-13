module

public import ShortGCD.Hierarchy.Leaf

@[expose] public section

/-! # Combining disjoint six-value blocks

At height h, use 2^h successive blocks, in order. The rightmost
branch of each internal node passes through the atom of a unique
block. This distinguishes every subtree from its siblings.
-/

namespace ShortGCD.Hierarchy
open Search Space Finset

variable {h i j x y t k : ℕ} {S : Finset ℕ}

/-- The root and all its data, starting at block i. -/
def tip : ℕ → ℕ → ℕ
  | 0,i => atom i
  | h+1,i => node (tip h i) (tip h (i+2^h))

def forest : ℕ → ℕ → Finset ℕ
  | 0,i => block i
  | h+1,i => insert (tip (h+1) i) (forest h i ∪ forest h (i+2^h))

lemma tip_strict (h : ℕ) : StrictMono (tip h) := by
  induction h with
  | zero => exact atom_strict
  | succ h ih => exact fun _ _ e => node_lt (ih e) (ih (Nat.add_lt_add_right e _))

lemma next_tip (h i : ℕ) : tip h i < tip h (i+2^h) :=
  tip_strict _ (Nat.lt_add_of_pos_right (by positivity))

lemma tip_path (h i : ℕ) : ∃ j, i ≤ j ∧ j < i+2^h ∧ Along (atom j) (tip h i) := by
  induction h generalizing i with
  | zero => exact ⟨i,le_rfl,by simp,.here⟩
  | succ h ih =>
    obtain ⟨j,hl,hr,ha⟩ := ih (i+2^h)
    rw [pow_succ]
    exact ⟨j,by omega,by omega,.step ha⟩

lemma tip_off (h i t : ℕ) : tip h i ≠ chain t := by
  obtain ⟨j,_,_,ha⟩ := tip_path h i
  exact fun e => atom_not_along j t (e ▸ ha)

def Covers (i h x : ℕ) : Prop :=
  (∃ t, 6*i ≤ t ∧ t < 6*(i+2^h) ∧ x = chain t) ∨
    ∃ j, i ≤ j ∧ j < i+2^h ∧ Along (atom j) x

lemma position (e : x ∈ forest h i) : Covers i h x := by
  induction h generalizing i with
  | zero =>
    rw [forest,block,mem_insert,mem_union] at e
    rcases e with rfl|e|e
    · exact .inr (tip_path 0 i)
    · obtain ⟨t,ht,hu,rfl⟩ := mem_triple.mp e
      exact .inl ⟨t,ht,by simp; omega,rfl⟩
    obtain ⟨t,ht,hu,rfl⟩ := mem_triple.mp e
    exact .inl ⟨t,by omega,by simp; omega,rfl⟩
  | succ h ih =>
    rw [forest,mem_insert,mem_union] at e
    rcases e with rfl|e|e
    · exact .inr (tip_path _ _)
    · rw [Covers,pow_succ]
      rcases ih e with ⟨t,ht,hu,he⟩|⟨j,hj,hk,ha⟩
      · exact .inl ⟨t,ht,by omega,he⟩
      exact .inr ⟨j,hj,by omega,ha⟩
    rw [Covers,pow_succ]
    rcases ih e with ⟨t,ht,hu,he⟩|⟨j,hj,hk,ha⟩
    · exact .inl ⟨t,by omega,by omega,he⟩
    exact .inr ⟨j,by omega,by omega,ha⟩

lemma apart (h i : ℕ) : Disjoint (forest h i) (forest h (i+2^h)) := by
  apply disjoint_left.mpr
  intro x hx hy
  rcases position hx with ⟨t,ht,hu,rfl⟩|⟨j,hj,hk,ha⟩
  · rcases position hy with ⟨s,hs,_,he⟩|⟨_,_,_,hb⟩
    · exact (chain_strict (hu.trans_le hs)).ne he
    exact atom_not_along _ _ hb
  rcases position hy with ⟨_,_,_,rfl⟩|⟨_,hl,hr,hb⟩
  · exact atom_not_along _ _ ha
  have := atom_branch ha hb
  omega

theorem required (h i : ℕ) : Needs (h+3) (forest h i) (tip h i) := by
  induction h generalizing i with
  | zero => exact atom_needs _
  | succ h ih => exact (ih i).join (ih (i+2^h)) (apart h i)

lemma tip_mem (h i : ℕ) : tip h i ∈ forest h i := (required h i).mem

theorem impossible (h : ℕ) (hk : k ≤ h+2) (hw : Walk k ∅ S) : tip h 0 ∉ S := by
  intro he
  have := (required h 0).lower hw (by simp) he
  omega

lemma tip_large (h i : ℕ) : 1 < tip h i := by
  cases h <;> exact node_gt_one ..

lemma greatest (he : x ∈ forest h i) : x ≤ tip h i := by
  induction h generalizing i with
  | zero =>
    rw [forest,block,mem_insert,mem_union] at he
    rcases he with rfl|he|he
    · exact le_rfl
    · obtain ⟨t,ht,ht',rfl⟩ := mem_triple.mp he
      exact (chain_strict.monotone (show t ≤ 6*i+2 by omega)).trans (node_gt_left ..).le
    obtain ⟨t,ht,ht',rfl⟩ := mem_triple.mp he
    exact (chain_strict.monotone (show t ≤ 6*i+5 by omega)).trans (node_gt_right ..).le
  | succ h ih =>
    rw [forest,mem_insert,mem_union] at he
    rcases he with rfl|he|he
    · exact le_rfl
    · exact (ih he).trans (node_gt_left ..).le
    exact (ih he).trans (node_gt_right ..).le

lemma triple_card (i : ℕ) : (triple i).card = 3 := by
  have hx := (chain_lt i).ne
  have hy := (chain_lt (i+1)).ne
  have hz := ((chain_lt i).trans (chain_lt (i+1))).ne
  simp [triple,hx,hy,hz]

lemma block_card (i : ℕ) : (block i).card = 7 := by
  have ho (t : ℕ) : atom i ∉ triple t := by
    intro ht
    obtain ⟨s,_,_,hs⟩ := mem_triple.mp ht
    exact atom_off i s hs
  rw [block,card_insert_of_notMem (by simp [ho]),
    card_union_of_disjoint (triples _),triple_card,triple_card]

lemma clear (h i : ℕ) : tip (h+1) i ∉ forest h i ∪ forest h (i+2^h) := by
  intro he
  rcases mem_union.mp he with he|he
  · exact (node_gt_left ..).not_ge (greatest he)
  exact (node_gt_right ..).not_ge (greatest he)

theorem card (h i : ℕ) : (forest h i).card + 1 = 8*2^h := by
  induction h generalizing i with
  | zero => simp [forest,block_card]
  | succ h ih =>
    rw [forest,card_insert_of_notMem (clear h i),card_union_of_disjoint (apart ..),pow_succ]
    have h₁ := ih i
    have h₂ := ih (i+2^h)
    omega

end ShortGCD.Hierarchy
