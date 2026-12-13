module

public import ShortGCD.Search.Sort
public import ShortGCD.Search.Tags

@[expose] public section

/-! # It suffices to sort terms two levels below the target

If one operand already needs `h-1` calls in a term of size `h`,
the other operand must be one of its subterms. Its order relative
to the first is therefore known. Sorting the terms of size at
most `h-2` covers all remaining cases.
-/

namespace ShortGCD.Search.Context
open Finset

variable {W V : Context} {d i j h k : ℕ} {S : Finset ℕ}

lemma parent_bound (p : Input) (i j : ℕ) :
    term (node i j) p ≤ term i p ∧ term (node i j) p ≤ term j p := by
  unfold term
  rw [Query.eval_node,← le_min_iff,Query.combine]
  split
  · exact Nat.zero_le _
  exact (Nat.mod_lt _ (Nat.pos_of_ne_zero (by assumption))).le

lemma input_bound (p : Input) (hs : Closed S) (hd : d ∈ S) (hp : 1 < d) :
    term d p ≤ term 0 p ∧ term d p ≤ term 1 p := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    obtain ⟨i,_,j,hj,hij,rfl⟩ := hs.parents hd hp
    have he := parent_bound p i j
    by_cases h1 : 1 < j
    · have hj' := ih j (node_gt_right ..) hj h1
      exact ⟨he.2.trans hj'.1,he.2.trans hj'.2⟩
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    rw [hi0,hj1] at he ⊢
    exact he

lemma subterm (p : Input) (hs : Cone d S) (hd : 1 < d) (hi : i ∈ S) :
    term d p ≤ term i p := by
  let U := S.filter (fun k => term d p ≤ term k p)
  have he := input_bound p hs.toClosed hs.root hd
  have hu : Closed U := by
    refine ⟨mem_filter.mpr ⟨hs.left,he.1⟩,mem_filter.mpr ⟨hs.right,he.2⟩,?_⟩
    intro k hk hp
    obtain ⟨hk,hb⟩ := mem_filter.mp hk
    obtain ⟨x,hx,y,hy,hxy,rfl⟩ := hs.parents hk hp
    have hl := parent_bound p x y
    exact ⟨x,mem_filter.mpr ⟨hx,hb.trans hl.1⟩,y,mem_filter.mpr ⟨hy,hb.trans hl.2⟩,hxy,rfl⟩
  exact (mem_filter.mp (hs.least U hu (mem_filter.mpr ⟨hs.root,le_rfl⟩) hi)).2

lemma big_parent (hs : Closed S) (hc : S.card < h+2+2) (hi : i ∈ S) (hn : i ∉ terms h) :
    Cone i S ∧ 1 < i := by
  have hp : 1 < i := by
    by_contra! hl
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact hn (terms_closed _).left
    exact hn (terms_closed _).right
  obtain ⟨U,hu⟩ := hs.cone hi (by omega)
  have hsize : h+2 < U.card := by
    by_contra! he
    exact hn (mem_terms.mpr ⟨U,hu.history.mono (by omega),hu.root⟩)
  have he := eq_of_subset_of_card_le (hu.least S hs hi) (by omega)
  exact ⟨he ▸ hu,hp⟩

def Ordered (W : Context) (h : ℕ) :=
  ∀ i ∈ terms h, ∀ j ∈ terms h, W.Comparable (term i) (term j)

lemma position (hn : node i j ∈ level (h+2)) (ho : W.Ordered h) :
    i ∈ terms (h+1) ∧ j ∈ terms (h+1) ∧ W.Comparable (term i) (term j) := by
  obtain ⟨S,hs,hc,hi,hj⟩ := parents_small (level_subset _ hn)
  have hb := hs.history.mono (show S.card-2 ≤ h+1 by omega)
  refine ⟨mem_terms.mpr ⟨S,hb,hi⟩,mem_terms.mpr ⟨S,hb,hj⟩,?_⟩
  by_cases hi' : i ∈ terms h
  · by_cases hj' : j ∈ terms h
    · exact ho i hi' j hj'
    obtain ⟨hu,hj''⟩ := big_parent hs hc hj hj'
    exact .inr (fun p _ => subterm p hu hj'' hi)
  obtain ⟨hu,hi''⟩ := big_parent hs hc hi hi'
  exact .inl (fun p _ => subterm p hu hi'' hj)

lemma Ordered.persist (ho : W.Ordered h) (hv : W.Extends V) : V.Ordered h :=
  fun i hi j hj => (ho i hi j hj).persist hv

lemma last (hr : W.Ready (terms (h+1))) (ho : W.Ordered h) (hs : S ⊆ level (h+2)) :
    W.Plan S.card (fun V => V.Ready S) := by
  induction S using Finset.induction_on with
  | empty =>
    apply Plan.done
    intro i hi
    simp at hi
  | @insert d S hn ih =>
    rw [card_insert_of_notMem hn]
    have hd := hs (mem_insert_self ..)
    obtain ⟨i,_,j,_,_,rfl⟩ := (terms_closed _).parents (level_subset _ hd)
      (level_gt hd (by omega))
    obtain ⟨hi,hj,he⟩ := position hd ho
    apply (ih ((subset_insert ..).trans hs)).bind
    intro V hv hv'
    apply (Plan.known ((hr i hi).persist hv) ((hr j hj).persist hv)
      (he.persist hv)).weaken le_rfl
    intro U hu hm k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact has_node hm
    exact (hv' k hk).persist hu

lemma order (hr : W.Ready (terms (h+1))) (hk : (terms h).card ≤ 2^k) :
    W.Plan (2*k*(terms h).card) (fun V => V.Ordered h) := by
  have he : terms h ⊆ terms (h+1) := by rw [terms_succ]; exact subset_union_left
  have hl : W.Loaded (terms h).toList :=
    fun i hi => hr i (he (mem_toList.mp hi))
  apply (sort hl (n := k) (by simpa using hk)).weaken (by simp)
  rintro V _ ⟨u,hu,hv⟩ i hi j hj
  exact hv.comparable (hu.mem_iff.mpr (mem_toList.mpr hi))
    (hu.mem_iff.mpr (mem_toList.mpr hj))

/-- Evaluate all terms up to the cutoff, using a single call per
term in the largest layer. -/
theorem generate (W : Context) (hk : (terms h).card ≤ 2^k) :
    W.Plan (3*ShortGCD.Search.W (h+1) + (2*k*(terms h).card + (level (h+2)).card))
      (fun V => V.Ready (terms (h+2))) := by
  apply (prepare W (terms_closed (h+1))).bind
  intro V _ hv
  apply (order hv hk).bind
  intro U hu ho
  apply (last (hv.persist hu) ho (Subset.refl _)).weaken le_rfl
  intro R hr hR i hi
  rw [terms_succ] at hi
  rcases mem_union.mp hi with hi|hi
  · exact (hv i hi).persist (hu.trans hr)
  exact hR _ hi

end ShortGCD.Search.Context
