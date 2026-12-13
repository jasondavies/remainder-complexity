module

public import ShortGCD.Search.Rename

@[expose] public section

/-! # Charging a second call for each possible answer

With only the zero test a program has to use a candidate, or a
value depending on it, as a divisor. A dividend can carry the
candidate forward without revealing its identity. Mark each code
by the first term of the target level encountered on the chain of
dividends. One divisor thus tests at most one remaining candidate.
-/

namespace ShortGCD.Search
open Finset
open scoped Classical

variable {h i j d n : ℕ} {S L U : Finset ℕ}

noncomputable def tag (h i : ℕ) : ℕ :=
  if i ∈ level h then i else
  if _hi : i ≤ 1 then 0 else tag h (Nat.unpair (i-2)).1
termination_by i
decreasing_by
  have := Nat.unpair_left_le (i-2)
  omega

lemma tag_node (h i j : ℕ) :
    tag h (node i j) = if node i j ∈ level h then node i j else tag h i := by
  rw [tag,dite_eq_right (node_gt_one i j).not_ge]
  simp only [node,Nat.add_sub_cancel,Nat.unpair_pair]
  by_cases hq : Nat.pair i j + 2 ∈ level h <;> simp [hq]

lemma tag_left (h : ℕ) : tag h 0 = 0 := by rw [tag]; simp

lemma tag_right (hh : 0 < h) : tag h 1 = 0 := by
  have he : 1 ∉ level h := fun e => (lt_irrefl _ (level_gt e hh))
  rw [tag]; simp [he]

lemma Closed.tag_mem (hs : Closed S) (hi : i ∈ S) (h : ℕ) : tag h i ∈ S := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [tag]
    split
    · exact hi
    split
    · exact hs.left
    next h1 =>
      obtain ⟨j,hj,k,_,_,rfl⟩ := hs.parents hi (by omega)
      simpa only [node,Nat.add_sub_cancel,Nat.unpair_pair] using ih j (node_gt_left j k) hj

lemma Cone.erase (hs : Cone d S) (hd : 1 < d) : Closed (S.erase d) := by
  refine ⟨mem_erase.mpr ⟨by omega,hs.left⟩,mem_erase.mpr ⟨hd.ne,hs.right⟩,?_⟩
  intro i hi hp
  have he := (mem_erase.mp hi).2
  obtain ⟨j,hj,k,hk,hl,rfl⟩ := hs.parents he hp
  have hle := hs.top _ he
  exact ⟨j,mem_erase.mpr ⟨((node_gt_left ..).trans_le hle).ne,hj⟩,
    k,mem_erase.mpr ⟨((node_gt_right ..).trans_le hle).ne,hk⟩,hl,rfl⟩

lemma small_tag (hs : Closed S) (hc : S.card < h+2) (hi : i ∈ S) :
    tag h i ∉ level h := by
  intro e
  obtain ⟨V,hv,he⟩ := mem_level.mp e
  have := card_le_card (hv.least S hs (hs.tag_mem hi h))
  omega

lemma parents_small (he : node i j ∈ terms h) :
    ∃ S, Closed S ∧ S.card < h+2 ∧ i ∈ S ∧ j ∈ S := by
  obtain ⟨V,hv,hn⟩ := mem_terms.mp he
  obtain ⟨U,hu⟩ := hv.toClosed.cone hn (by have := node_gt_one i j; omega)
  have hle := (card_le_card (hu.least V hv.toClosed hn)).trans hv.card
  obtain ⟨hi,hj,_⟩ := hu.split hu.root
  refine ⟨_,hu.erase (node_gt_one ..),?_,mem_erase.mpr ⟨(node_gt_left ..).ne,hi⟩,
    mem_erase.mpr ⟨(node_gt_right ..).ne,hj⟩⟩
  rw [card_erase_of_mem hu.root]
  omega

lemma tags_small (he : node i j ∈ terms h) :
    tag h i ∉ level h ∧ tag h j ∉ level h := by
  obtain ⟨_,hs,hc,hi,hj⟩ := parents_small he
  exact ⟨small_tag hs hc hi,small_tag hs hc hj⟩

/-- `S` records all strict queries and `L` records the tested tags.
The two contributions to cost are disjoint. -/
structure Record (h n : ℕ) (S L : Finset ℕ) : Prop extends History n S where
  tested : L ⊆ S
  possible : L ⊆ level h
  count : (S ∩ terms h).card + L.card ≤ n+2

lemma Record.start (h : ℕ) : Record h 0 {0,1} ∅ := by
  refine ⟨History.start,empty_subset _,empty_subset _,?_⟩
  simpa using card_le_card (inter_subset_left (s₁ := ({0,1} : Finset ℕ)) (s₂ := terms h))

lemma Record.missed (hs : Record h n S L) (hn : n < W h + (level h).card) :
    ∃ d ∈ level h, d ∉ L := by
  by_contra! hall
  have he := terms_cover hs.toClosed (Subset.trans hall hs.tested)
  have hc := hs.count
  rw [inter_eq_right.mpr he,terms_card] at hc
  have := card_le_card (show level h ⊆ L from hall)
  omega

lemma Record.spend (hs : Record h n S L) (hj : j ∈ S)
    (hu : History (n+1) U) (hsu : S ⊆ U)
    (hused : U ∩ terms h = S ∩ terms h ∨ tag h j ∉ level h ∧
      (U ∩ terms h).card ≤ (S ∩ terms h).card+1) :
    ∃ L', Record h (n+1) U L' ∧ L ⊆ L' ∧
      ∀ d ∈ level h, d ∉ L' → tag h j ≠ d := by
  have hc := hs.count
  by_cases ht : tag h j ∈ level h
  · have he := hused.resolve_right (fun e => e.1 ht)
    refine ⟨insert (tag h j) L,⟨hu,insert_subset (hsu (hs.toClosed.tag_mem hj h))
      (hs.tested.trans hsu),insert_subset ht hs.possible,?_⟩,subset_insert ..,?_⟩
    · have := card_insert_le (tag h j) L
      rw [he]
      omega
    rintro d _ hd rfl
    exact hd (mem_insert_self ..)
  · refine ⟨L,⟨hu,hs.tested.trans hsu,hs.possible,?_⟩,subset_rfl,?_⟩
    · rcases hused with he|⟨_,he⟩
      · rw [he]
        omega
      omega
    exact fun _ hd _ he => ht (he ▸ hd)

lemma Record.strict (hs : Record h n S L) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) :
    ∃ L', Record h (n+1) (insert (node i j) S) L' ∧ L ⊆ L' ∧
      ∀ d ∈ level h, d ∉ L' → tag h j ≠ d := by
  apply hs.spend hj (hs.toHistory.push hi hj hij) (subset_insert ..)
  by_cases he : node i j ∈ terms h
  · refine .inr ⟨(tags_small he).2,?_⟩
    rw [insert_inter_of_mem he]
    exact card_insert_le ..
  exact .inl (insert_inter_of_notMem he)

end ShortGCD.Search
