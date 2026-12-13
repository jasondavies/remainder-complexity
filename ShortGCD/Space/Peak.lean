module

public import ShortGCD.Space.Depth

@[expose] public section

/-! # The two operands just before a leaf is made

A width bound that counts only return values loses one register.
We charge the data operands at the cut preceding a fresh leaf.
This cut can equal the last empty position of the leaf's subtree.
The two children have different last empty positions because a
move can introduce at most one new label.
-/

namespace ShortGCD.Space

open Search Finset

variable {a b i j k l n d m r : ℕ} {A B P Q S : Finset ℕ} {u : ℕ → Finset ℕ}

def PairAt (d : ℕ) (P : Finset ℕ) : Prop :=
  ∃ i ∈ P, ∃ j ∈ P, i < j ∧ depth i ≤ d ∧ depth j ≤ d

/-- Simultaneous occupancy of part of a return tree and two shallow
values, before the last position of an interval. -/
def Before (k d : ℕ) (A : Finset ℕ) (a : ℕ) : Prop :=
  ∀ {u : ℕ → Finset ℕ}, Path u → ∀ {m n}, m ≤ n →
    Disjoint (u m) A → a ∈ u n →
    ∃ t, m ≤ t ∧ t < n ∧ k ≤ (u t ∩ A).card ∧ PairAt d (u t)

lemma distinct_empty (hd : Disjoint A B) (hu : Path u)
    (hi : i ≤ n) (ei : Disjoint (u i) A) (si : ∀ t, i < t → t ≤ n → (u t ∩ A).Nonempty)
    (ej : Disjoint (u j) B) (sj : ∀ t, j < t → t ≤ n → (u t ∩ B).Nonempty)
    (ea : a ∈ u n) (ha : a ∈ A) : i ≠ j := by
  rintro rfl
  have hl : i < n := hi.lt_of_ne (fun he => disjoint_left.mp ei (he.symm ▸ ea) ha)
  obtain ⟨x,hx⟩ := si (i+1) (Nat.lt_succ_self i) hl
  obtain ⟨y,hy⟩ := sj (i+1) (Nat.lt_succ_self i) hl
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  obtain ⟨hy,hy'⟩ := mem_inter.mp hy
  have he := (hu i).one hx (fun h => disjoint_left.mp ei h hx')
    hy (fun h => disjoint_left.mp ej h hy')
  exact disjoint_left.mp hd hx' (he.symm ▸ hy')

lemma Before.together (ha : Before k d A a) (hb : Before k d B b) (ha' : a ∈ A)
    (hA : A ⊆ S) (hB : B ⊆ S) (hd : Disjoint A B)
    (hu : Path u) (hle : m ≤ n) (he : Disjoint (u m) S)
    (ea : a ∈ u n) (eb : b ∈ u n) :
    ∃ t, m ≤ t ∧ t < n ∧ k+1 ≤ (u t ∩ S).card ∧ PairAt d (u t) := by
  obtain ⟨i,hi,hi',ei,si⟩ := last_empty hle (he.mono_right hA)
  obtain ⟨j,hj,hj',ej,sj⟩ := last_empty hle (he.mono_right hB)
  rcases lt_or_gt_of_ne (distinct_empty hd hu hi' ei si ej sj ea ha') with hij|hji
  · obtain ⟨t,ht,ht',hc,hp⟩ := hb hu hj' ej eb
    have := two_counts hA hB hd (u t)
    have := card_pos.mpr (si t (hij.trans_le ht) ht'.le)
    exact ⟨t,hj.trans ht,ht',by omega,hp⟩
  obtain ⟨t,ht,ht',hc,hp⟩ := ha hu hi' ei ea
  have := two_counts hA hB hd (u t)
  have := card_pos.mpr (sj t (hji.trans_le ht) ht'.le)
  exact ⟨t,hi.trans ht,ht',by omega,hp⟩

lemma Before.join (ha : Before k d A a) (hb : Before k d B b) (ha' : a ∈ A)
    (hd : Disjoint A B) : Before (k+1) d (insert (node a b) (A ∪ B)) (node a b) := by
  intro u hu m n hmn he hf
  have hn : node a b ∉ u m := fun e => disjoint_left.mp he e (mem_insert_self ..)
  obtain ⟨t,ht,ht',ea,eb⟩ := hu.both hmn hn hf
  obtain ⟨s,hs,hs',hc,hp⟩ := ha.together hb ha' (subset_union_left.trans (subset_insert ..))
    (subset_union_right.trans (subset_insert ..)) hd hu ht he ea eb
  exact ⟨s,hs,hs'.trans ht',hc,hp⟩

theorem before (n : ℕ) (h : i < j) (hd : depth i ≤ depth j) :
    Before n (depth j+n) (tree n i j) (root n i j) := by
  induction n generalizing i j with
  | zero =>
    rw [tree,root]
    intro u hu m k hm he hf
    have hn : node i j ∉ u m := fun e => disjoint_left.mp he e (mem_singleton_self _)
    obtain ⟨t,ht,ht',hi,hj⟩ := hu.both hm hn hf
    exact ⟨t,ht,ht',Nat.zero_le _,i,hi,j,hj,h,hd,le_rfl⟩
  | succ n ih =>
    rw [tree,root,show depth j+(n+1) = depth (node i j)+n by rw [depth_node]; omega]
    exact Before.join (ih (node_gt_left i j) (by rw [depth_node]; omega))
      (ih (node_gt_right i j) (by rw [depth_node]; omega)) (root_mem ..) (tree_disjoint n h _)

lemma PairAt.count (h : PairAt d P) (hl : ∀ x ∈ S, d < depth x) :
    (P ∩ S).card + 2 ≤ P.card := by
  obtain ⟨x,hx,y,hy,hxy,hx',hy'⟩ := h
  have hd : Disjoint (P ∩ S) {x,y} := by
    apply disjoint_left.mpr
    intro z hz he
    have := hl z (mem_inter.mp hz).2
    simp at he
    rcases he with rfl|rfl <;> omega
  have hs : P ∩ S ∪ {x,y} ⊆ P :=
    union_subset inter_subset_left (insert_subset hx (singleton_subset_iff.mpr hy))
  have hb := card_le_card hs
  rw [card_union_of_disjoint hd,card_pair hxy.ne] at hb
  exact hb

theorem peak (n : ℕ) (hw : Walk k P Q) (hp : P ⊆ {0,1})
    (hr : root n 0 1 ∈ Q) : n+2 ≤ k := by
  have hd : Disjoint P (tree n 0 1) := by
    apply disjoint_left.mpr
    intro x hx ht
    have := tree_large ht
    have hx' := hp hx
    simp at hx'
    omega
  obtain ⟨u,hu,hk,rfl,m,rfl⟩ := hw.path
  obtain ⟨t,_,_,ht,hp'⟩ := before n Nat.zero_lt_one (by simp) hu (Nat.zero_le _) hd hr
  have h := hp'.count (S := tree n 0 1) (fun _ he => tree_depth he)
  exact (Nat.add_le_add_right ht 2).trans (h.trans (hk t))

end ShortGCD.Space
