module

public import ShortGCD.Search.Cost

@[expose] public section

/-! # Counting distinct remainder terms with sharing

Let `terms h` include the two inputs and every unordered binary
term with at most `h` distinct non-input subterms. The set `level h`
contains the roots of exact cost `h`, taking the second input as
the sole level-zero root. Every earlier node is needed to evaluate
all the roots of level `h`. Already that last level has size ≥ h!.
-/

namespace ShortGCD.Search
open Finset

variable {i j k h n d : ℕ} {S V : Finset ℕ}

lemma Closed.size (h : Closed S) : 2 ≤ S.card :=
  one_lt_card.mpr ⟨0,h.left,1,h.right,by decide⟩

lemma Cone.unique (h : Cone i S) (e : Cone i V) : S = V :=
  Subset.antisymm (h.least _ e.toClosed e.root) (e.least _ h.toClosed h.root)

lemma Closed.cone (hc : Closed S) (e : i ∈ S) (hi : 0 < i) : ∃ U, Cone i U := by
  suffices ∀ i ∈ S, 0 < i → ∃ U, Cone i U from this i e hi
  refine hc.induction (P := fun S => ∀ i ∈ S, 0 < i → ∃ U, Cone i U) ?_ ?_
  · intro i he hi
    have : i = 1 := by simp at he; omega
    subst i
    exact ⟨_,Cone.start⟩
  · intro S _ i hi j hj hij _ ih k hk hp
    rcases mem_insert.mp hk with rfl|hk
    · obtain ⟨U,hu⟩ := ih j hj (by omega)
      rcases i.eq_zero_or_pos with rfl|hi'
      · exact ⟨_,hu.extend hu.left hij⟩
      obtain ⟨V,hv⟩ := ih i hi hi'
      exact ⟨_,hv.join hu hij⟩
    exact ih k hk hp

open scoped Classical

noncomputable def terms (h : ℕ) : Finset ℕ :=
  (range (cap h+1)).filter (fun d => ∃ S, History h S ∧ d ∈ S)

noncomputable def level (h : ℕ) : Finset ℕ :=
  (terms h).filter (fun d => ∃ S, Cone d S ∧ S.card = h+2)

/-- The number of non-input terms of cost at most `h`. -/
noncomputable def W (h : ℕ) := (terms h).card-2

lemma mem_terms : d ∈ terms h ↔ ∃ S, History h S ∧ d ∈ S := by
  refine ⟨fun he => (mem_filter.mp he).2,fun ⟨S,hs,hd⟩ => ?_⟩
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (hs.bound hd)),_,hs,hd⟩

lemma mem_level : d ∈ level h ↔ ∃ S, Cone d S ∧ S.card = h+2 := by
  refine ⟨fun he => (mem_filter.mp he).2,fun ⟨S,hs,hd⟩ => ?_⟩
  exact mem_filter.mpr
    ⟨mem_terms.mpr ⟨S,hs.history.mono (by omega),hs.root⟩,S,hs,hd⟩

lemma level_subset (h : ℕ) : level h ⊆ terms h := filter_subset ..

lemma terms_closed (h : ℕ) : Closed (terms h) := by
  have hstart := History.start.mono (Nat.zero_le h)
  refine ⟨mem_terms.mpr ⟨_,hstart,hstart.left⟩,mem_terms.mpr ⟨_,hstart,hstart.right⟩,?_⟩
  intro i hi hp
  obtain ⟨S,hs,he⟩ := mem_terms.mp hi
  obtain ⟨j,hj,k,hk,hl,eq⟩ := hs.parents he hp
  exact ⟨j,mem_terms.mpr ⟨_,hs,hj⟩,k,mem_terms.mpr ⟨_,hs,hk⟩,hl,eq⟩

theorem terms_card (h : ℕ) : (terms h).card = W h + 2 :=
  (Nat.sub_add_cancel (terms_closed h).size).symm

lemma terms_zero : terms 0 = {0,1} := by
  ext i
  rw [mem_terms]
  refine ⟨fun ⟨S,hs,hi⟩ => ?_,fun a => ⟨_,History.start,a⟩⟩
  have := hs.bound hi
  simp [cap] at this ⊢
  omega

lemma level_gt (e : d ∈ level h) (hh : 0 < h) : 1 < d := by
  obtain ⟨S,hs,hc⟩ := mem_level.mp e
  by_contra! hl
  have hi : S ⊆ {0,1} := by
    intro i hi
    have := hs.top i hi
    simp
    omega
  have hb := card_le_card hi
  simp at hb
  omega

lemma level_extend (hs : Cone d S) (hc : S.card = h+2) (hi : i ∈ S) (hne : i ≠ d) :
    node i d ∈ level (h+1) := by
  have hl := lt_of_le_of_ne (hs.top i hi) hne
  have he : node i d ∉ S := fun e => (node_gt_right i d).not_ge (hs.top _ e)
  exact mem_level.mpr ⟨_,hs.extend hi hl,by rw [card_insert_of_notMem he]; omega⟩

lemma level_cover (hs : Closed S) (hc : level h ⊆ S) (e : i ∈ level k) (hle : k ≤ h) :
    i ∈ S := by
  induction hle using Nat.decreasingInduction generalizing i with
  | self => exact hc e
  | of_succ n _ ih =>
    obtain ⟨U,hu,he⟩ := mem_level.mp e
    have hl := hu.top 1 hu.right
    exact (hs.split (ih (level_extend hu he hu.left (by omega)))).2.1

theorem terms_cover (hs : Closed S) (hc : level h ⊆ S) : terms h ⊆ S := by
  intro i he
  obtain ⟨V,hv,hi⟩ := mem_terms.mp he
  rcases i.eq_zero_or_pos with rfl|hip
  · exact hs.left
  obtain ⟨U,hu⟩ := hv.toClosed.cone hi hip
  have hle := (card_le_card (hu.least _ hv.toClosed hi)).trans hv.card
  exact level_cover hs hc
    (mem_level.mpr ⟨U,hu,(Nat.sub_add_cancel hu.size).symm⟩) (by omega)

/-- A list of fewer than `W h` calls always misses a root of exact cost `h`. -/
theorem missed (hs : History n S) (hl : n < W h) : ∃ i ∈ level h, i ∉ S := by
  by_contra! h'
  have he := (card_le_card (terms_cover hs.toClosed h')).trans hs.card
  rw [terms_card] at he
  omega

theorem level_growth (h : ℕ) : (level h).card * (h+1) ≤ (level (h+1)).card := by
  have ex : ∀ d ∈ level h, ∃ S, Cone d S ∧ S.card = h+2 := fun _ he => mem_level.mp he
  choose! S hs hc using ex
  let next (d : ℕ) := ((S d).erase d).image (fun i => node i d)
  have hd : (level h : Set ℕ).PairwiseDisjoint next := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro k hi hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,he⟩ := mem_image.mp hj
    exact hne (node_eq.mp he).2.symm
  have hsub : (level h).biUnion next ⊆ level (h+1) := by
    intro k hk
    obtain ⟨d,he,hy⟩ := mem_biUnion.mp hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact level_extend (hs d he) (hc d he) (mem_erase.mp hi).2 (mem_erase.mp hi).1
  have size (d) (he : d ∈ level h) : (next d).card = h+1 := by
    unfold next
    rw [card_image_of_injective _ (show Function.Injective (fun i => node i d) from
      fun _ _ e => (node_eq.mp e).1),card_erase_of_mem (hs d he).root,hc d he]
    omega
  have := card_le_card hsub
  rwa [card_biUnion hd,sum_const_nat size] at this

theorem level_factorial (h : ℕ) : h.factorial ≤ (level h).card := by
  induction h with
  | zero =>
    exact card_pos.mpr ⟨1,mem_level.mpr ⟨_,Cone.start,by simp⟩⟩
  | succ h ih =>
    rw [Nat.factorial_succ,Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ ih).trans (level_growth h)

theorem factorial_lower (hh : 0 < h) : h.factorial ≤ W h := by
  have hs : insert 0 (insert 1 (level h)) ⊆ terms h :=
    insert_subset (terms_closed h).left (insert_subset (terms_closed h).right (level_subset _))
  have hn : 1 ∉ level h := fun e => (lt_irrefl _ (level_gt e hh))
  have hz : 0 ∉ level h := fun e => by have := level_gt e hh; omega
  have he := card_le_card hs
  rw [card_insert_of_notMem (by simp [hz]),card_insert_of_notMem hn,terms_card] at he
  have := level_factorial h
  omega

theorem terms_succ (h : ℕ) : terms (h+1) = terms h ∪ level (h+1) := by
  ext i
  rw [mem_union]
  refine ⟨fun he => ?_,?_⟩
  · obtain ⟨V,hv,hi⟩ := mem_terms.mp he
    rcases i.eq_zero_or_pos with rfl|hip
    · exact .inl (terms_closed h).left
    obtain ⟨U,hu⟩ := hv.toClosed.cone hi hip
    have hle := (card_le_card (hu.least _ hv.toClosed hi)).trans hv.card
    by_cases hc : U.card ≤ h+2
    · exact .inl (mem_terms.mpr ⟨U,hu.history.mono (by omega),hu.root⟩)
    exact .inr (mem_level.mpr ⟨U,hu,by omega⟩)
  rintro (he|he)
  · obtain ⟨S,hs,hi⟩ := mem_terms.mp he
    exact mem_terms.mpr ⟨S,hs.mono (Nat.le_succ _),hi⟩
  exact level_subset _ he

theorem W_succ (h : ℕ) : W (h+1) = W h + (level (h+1)).card := by
  have hd : Disjoint (terms h) (level (h+1)) := by
    apply disjoint_left.mpr
    intro i hi he
    obtain ⟨V,hv,hi⟩ := mem_terms.mp hi
    obtain ⟨U,hu,hc⟩ := mem_level.mp he
    have := (card_le_card (hu.least _ hv.toClosed hi)).trans hv.card
    omega
  have he := terms_card (h+1)
  rw [terms_succ,card_union_of_disjoint hd,terms_card] at he
  omega

@[simp] theorem W_zero : W 0 = 0 := by simp [W,terms_zero]

theorem h_le_W (h : ℕ) : h ≤ W h := by
  induction h with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    rw [W_succ]
    have := (Nat.factorial_pos (h+1)).trans_le (level_factorial _)
    omega

end ShortGCD.Search
