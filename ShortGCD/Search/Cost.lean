module

public import ShortGCD.Search.Free

@[expose] public section

/-! # The first exceptional remainder and exact generation cost

On the pairs represented by a chart, obtaining the gcd within
the time horizon requires computing every subterm of the
exceptional code. One call per distinct non-input subterm suffices.
-/

namespace ShortGCD.Search
open Finset

variable {i j k n d T g x y : ℕ} {S U V : Finset ℕ}

lemma Closed.induction {P : Finset ℕ → Prop} (h : Closed S) (base : P {0,1})
    (step : ∀ S, Closed S → ∀ i ∈ S, ∀ j ∈ S, i < j → node i j ∉ S →
      P S → P (insert (node i j) S)) : P S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let hn : S.Nonempty := ⟨1,h.right⟩
    let m := S.max' hn
    have hm : m ∈ S := max'_mem S hn
    have le (x) (hx : x ∈ S) : x ≤ m := le_max' S _ hx
    by_cases h1 : 1 < m
    · have fact {x} (hx : x ∈ S) (hl : x < m) : x ∈ S.erase m :=
        mem_erase.mpr ⟨hl.ne,hx⟩
      have he : Closed (S.erase m) := by
        refine ⟨fact h.left (by omega),fact h.right h1,?_⟩
        intro x hx hx'
        have hxs := mem_of_mem_erase hx
        obtain ⟨i,hi,j,hj,hij,rfl⟩ := h.parents hxs hx'
        exact ⟨_,fact hi ((node_gt_left i j).trans_le (le _ hxs)),
          _,fact hj ((node_gt_right i j).trans_le (le _ hxs)),hij,rfl⟩
      obtain ⟨i,hi,j,hj,hij,e⟩ := h.parents hm h1
      have gi : i < m := e.symm ▸ node_gt_left i j
      have gj : j < m := e.symm ▸ node_gt_right i j
      have hw : node i j ∉ S.erase m := by simp [← e]
      have ph := step _ he _ (fact hi gi) _ (fact hj gj) hij hw (ih _ (erase_ssubset hm) he)
      rwa [← e,insert_erase hm] at ph
    · have hs : S = {0,1} := by
        ext x
        simp only [mem_insert,mem_singleton]
        refine ⟨fun hx => ?_,?_⟩
        · have := le x hx
          omega
        rintro (rfl|rfl)
        · exact h.left
        · exact h.right
      rwa [hs]

lemma Closed.history (h : Closed S) : History (S.card-2) S := by
  refine h.induction (P := fun U => History (U.card-2) U) ?_ ?_
  · simpa using History.start
  · intro S h i hi j hj hij hx ih
    have h2 : 2 ≤ S.card := by
      have := card_le_card (show ({0,1} : Finset ℕ) ⊆ S by
        simp only [insert_subset_iff,singleton_subset_iff]
        exact ⟨h.left,h.right⟩)
      simpa using this
    rw [card_insert_of_notMem hx,show S.card+1-2 = (S.card-2)+1 by omega]
    exact ih.push hi hj hij

namespace Chart

variable (C : Chart T d g)

/-- Evaluate the strict calls of a closed set in dependency order,
stopping at the exception. -/
lemma evaluate (hd : 1 < d) (h : Closed S) (ht : S.card-2 ≤ T) :
    ∃ k ≤ S.card-2, ∃ V, Derives {C.val 0,C.val 1} k V ∧
      (g ∈ V ∨ d ∉ S ∧ ∀ i ∈ S, C.val i ∈ V) := by
  revert ht
  refine h.induction (P := fun S => S.card-2 ≤ T →
      ∃ k ≤ S.card-2, ∃ V, Derives {C.val 0,C.val 1} k V ∧
        (g ∈ V ∨ d ∉ S ∧ ∀ i ∈ S, C.val i ∈ V)) ?_ ?_
  · intro _
    refine ⟨0,Nat.zero_le _,_,.refl _,.inr ⟨?_,?_⟩⟩
    · simp
      omega
    · intro i hi
      simp at hi
      rcases hi with rfl|rfl <;> simp
  · intro S h i hi j hj hij hx ih ht
    rw [card_insert_of_notMem hx] at ht ⊢
    have hS : S.card-2 ≤ T := by omega
    obtain ⟨k,hk,V,hV,hres⟩ := ih hS
    rcases hres with hg|⟨hne,hmem⟩
    · exact ⟨k,by omega,V,hV,.inl hg⟩
    have hh := ((h.push hi hj hij).history.mono (show (insert (node i j) S).card-2 ≤ T by
      rw [card_insert_of_notMem hx]; exact ht))
    have he := C.rem hij (hh.bound (mem_insert_self ..))
    refine ⟨k+1,?_,_,hV.step (hmem i hi) (hmem j hj)
      (C.positive ((h.history.mono hS).bound hj)),?_⟩
    · have h2 : 2 ≤ S.card := one_lt_card.mpr ⟨0,h.left,1,h.right,by decide⟩
      omega
    rw [he]
    split
    · exact .inl (mem_insert_self ..)
    next hd' =>
      refine .inr ⟨by simp [Ne.symm hd',hne],fun l hl => ?_⟩
      rcases mem_insert.mp hl with rfl|hl
      · exact mem_insert_self ..
      exact mem_insert_of_mem (hmem _ hl)

lemma upper (hd : 1 < d) (h : Closed S) (he : d ∈ S) (ht : S.card-2 ≤ T) :
    G (C.val 0) (C.val 1) ≤ S.card-2 := by
  obtain ⟨k,hk,V,hV,hres⟩ := C.evaluate hd h ht
  apply G_le
  rw [C.gcd]
  exact ⟨k,V,hk,hV,hres.resolve_right (fun h => h.1 he)⟩

variable {C : Chart T d g}

lemma Holds.mono (h : C.Holds S x) (hs : S ⊆ U) : C.Holds U x := by
  rcases h with h|⟨i,hi,rfl⟩
  · exact .inl h
  exact .inr ⟨i,hs hi,rfl⟩

lemma Holds.ne (h : C.Holds S x) (hs : History n S) (ht : n ≤ T) : x ≠ g := by
  rcases h with rfl|⟨i,hi,rfl⟩
  · exact C.pos.ne
  exact (C.large ((hs.mono ht).bound hi)).ne'

/-- A single call adjoins at most one code, with both parents already
present. A zero or a copy requires no new code. -/
theorem next (hs : History n S) (ht : n < T)
    (hx : C.Holds S x) (hy : C.Holds S y) (hp : 0 < y) :
    ∃ U, History (n+1) U ∧ S ⊆ U ∧ (d ∈ U ∨ C.Holds U (x%y)) := by
  rcases hy with rfl|⟨j,hj,rfl⟩
  · omega
  rcases hx with rfl|⟨i,hi,rfl⟩
  · exact ⟨S,hs.mono (Nat.le_succ _),subset_rfl,.inr (.inl (by simp))⟩
  rcases lt_trichotomy i j with h|rfl|h
  · have hu := hs.push hi hj h
    refine ⟨_,hu,subset_insert ..,?_⟩
    rw [C.rem h ((hu.mono ht).bound (mem_insert_self ..))]
    split
    next he =>
      exact .inl (by rw [← he]; exact mem_insert_self ..)
    next => exact .inr (.inr ⟨_,mem_insert_self ..,rfl⟩)
  · exact ⟨S,hs.mono (Nat.le_succ _),subset_rfl,.inr (.inl (by simp))⟩
  · have he := Nat.mod_eq_of_lt (C.order h ((hs.mono ht.le).bound hi))
    exact ⟨S,hs.mono (Nat.le_succ _),subset_rfl,.inr (.inr ⟨i,hi,he⟩)⟩

theorem record (C : Chart T d g) (h : Derives {C.val 0,C.val 1} n V) (ht : n ≤ T) :
    ∃ S, History n S ∧ (d ∈ S ∨ ∀ x ∈ V, C.Holds S x) := by
  induction h with
  | refl =>
    refine ⟨_,History.start,.inr (fun x hx => ?_)⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact .inr ⟨0,by simp,rfl⟩
    exact .inr ⟨1,by simp,mem_singleton.mp hx⟩
  | @step V n x y h hx hy hp ih =>
    obtain ⟨S,hs,he|hS⟩ := ih (by omega)
    · exact ⟨S,hs.mono (Nat.le_succ _),.inl he⟩
    obtain ⟨U,hu,hsu,he|hU⟩ := next hs ht (hS x hx) (hS y hy) hp
    · exact ⟨U,hu,.inl he⟩
    refine ⟨U,hu,.inr (fun z hz => ?_)⟩
    rcases mem_insert.mp hz with rfl|hz
    · exact hU
    exact (hS _ hz).mono hsu

theorem lower (C : Chart T d g) (ht : G (C.val 0) (C.val 1) ≤ T) :
    ∃ S, History (G (C.val 0) (C.val 1)) S ∧ d ∈ S := by
  obtain ⟨n,V,hn,hV,hg⟩ := generates_G (C.val 0) (C.val 1)
  rw [C.gcd] at hg
  obtain ⟨S,hs,he|hS⟩ := C.record hV (hn.trans ht)
  · exact ⟨S,hs.mono hn,he⟩
  exact ((hS _ hg).ne hs (hn.trans ht) rfl).elim

end Chart

/-- Exactly the distinct subterms, including both input codes. -/
structure Cone (d : ℕ) (S : Finset ℕ) : Prop extends Closed S where
  root : d ∈ S
  top : ∀ i ∈ S, i ≤ d
  least : ∀ U, Closed U → d ∈ U → S ⊆ U

lemma Cone.start : Cone 1 {0,1} :=
  ⟨Closed.start,by simp,by simp,fun _ h _ => by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨h.left,h.right⟩⟩

lemma Cone.extend (h : Cone d S) (e : i ∈ S) (hl : i < d) :
    Cone (node i d) (insert (node i d) S) := by
  refine ⟨h.toClosed.push e h.root hl,mem_insert_self ..,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact le_rfl
    exact (h.top _ hj).trans (node_gt_right ..).le
  · intro U hu hd
    exact insert_subset hd (h.least U hu (hu.split hd).2.1)

lemma Cone.join (h : Cone i S) (h' : Cone j U) (hl : i < j) :
    Cone (node i j) (insert (node i j) (S ∪ U)) := by
  have hu : Closed (S ∪ U) := by
    refine ⟨mem_union_left _ h.left,mem_union_left _ h.right,?_⟩
    intro x hx hp
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨u,hu,v,hv,uv,rfl⟩ := h.parents hx hp
      exact ⟨u,mem_union_left _ hu,v,mem_union_left _ hv,uv,rfl⟩
    obtain ⟨u,hu,v,hv,uv,rfl⟩ := h'.parents hx hp
    exact ⟨u,mem_union_right _ hu,v,mem_union_right _ hv,uv,rfl⟩
  refine ⟨hu.push (mem_union_left _ h.root) (mem_union_right _ h'.root) hl,
    mem_insert_self ..,?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact le_rfl
    rcases mem_union.mp hx with hx|hx
    · exact (h.top _ hx).trans (node_gt_left ..).le
    exact (h'.top _ hx).trans (node_gt_right ..).le
  · intro V hv he
    obtain ⟨hi,hj,_⟩ := hv.split he
    exact insert_subset he (union_subset (h.least V hv hi) (h'.least V hv hj))

theorem exact_cost (C : Chart T d g) (hd : 1 < d) (hs : Cone d S) (ht : S.card-2 ≤ T) :
    G (C.val 0) (C.val 1) = S.card-2 := by
  have h := C.upper hd hs.toClosed hs.root ht
  obtain ⟨U,hu,he⟩ := C.lower (h.trans ht)
  have hcard := (card_le_card (hs.least _ hu.toClosed he)).trans hu.card
  omega

end ShortGCD.Search
