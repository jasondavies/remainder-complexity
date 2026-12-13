module

public import ShortGCD.Search.FinalLayer

@[expose] public section

/-! # Selecting a candidate with one remainder per term

Start with the second input, assumed positive. A new positive
candidate replaces the current one if it divides it. Every value
is a multiple of the gcd, so the first occurrence of the gcd wins
permanently. Finally test divisibility of the two inputs and fall
back to ordinary Euclid if a test fails.
-/

namespace ShortGCD.Search.Context
open Finset

variable {V U : Context} {i h k : ℕ} {S : Finset ℕ} {x y : Quantity}

lemma multiples (hs : Closed S) (p : Input) :
    ∀ i ∈ S, answer p ∣ term i p := by
  refine hs.induction (P := fun T => ∀ i ∈ T, answer p ∣ term i p) ?_ ?_
  · intro j hj
    simp at hj
    rcases hj with rfl|rfl
    · simpa [term,answer] using Nat.gcd_dvd_left p.1 p.2
    · simpa [term,answer] using Nat.gcd_dvd_right p.1 p.2
  intro T _ a ha b hb _ _ ih i hi
  rcases mem_insert.mp hi with rfl|hi
  · obtain ⟨ha,hb⟩ := And.intro (ih _ ha) (ih _ hb)
    unfold term at ha hb ⊢
    rw [Query.eval_node,Query.combine]
    split
    · exact dvd_zero _
    rcases le_total (Query.eval p.1 p.2 a) (Query.eval p.1 p.2 b) with hl|hl
    · rw [max_eq_right hl,min_eq_left hl]
      exact (Nat.dvd_mod_iff ha).mpr hb
    rw [max_eq_left hl,min_eq_right hl]
    exact (Nat.dvd_mod_iff hb).mpr ha
  exact ih _ hi

lemma occurrence (p : Input) (hp : 0 < p.2) (hc : cost p ≤ h) :
    ∃ i ∈ terms h, term i p = answer p := by
  obtain ⟨n,S,hn,hd,hg⟩ := generates_G p.1 p.2
  obtain ⟨T,ht,he⟩ := Query.label hd
  obtain ⟨i,hi,ei⟩ := he _ hg (Nat.gcd_pos_of_pos_right _ hp)
  exact ⟨i,mem_terms.mpr ⟨T,ht.mono (hn.trans hc),hi⟩,ei⟩

structure Best (V : Context) (S : Finset ℕ) (x : Quantity) : Prop where
  has : V.Has x
  positive : V.Fact fun p => 0 < x p
  multiple : V.Fact fun p => answer p ∣ x p
  wins : ∀ p, V.allowed p → ∀ i ∈ S, term i p = answer p → x p = answer p

lemma Best.persist (hx : V.Best S x) (he : V.Extends U) : U.Best S x :=
  ⟨hx.has.persist he,hx.positive.persist he,hx.multiple.persist he,
    fun p hp => hx.wins p (he.subset _ hp)⟩

lemma Best.keep (hx : V.Best S x) (hn : V.Fact fun p => term i p ≠ answer p) :
    V.Best (insert i S) x := by
  refine ⟨hx.has,hx.positive,hx.multiple,?_⟩
  intro p hp j hj he
  rcases mem_insert.mp hj with rfl|hj
  · exact (hn p hp he).elim
  exact hx.wins p hp _ hj he

lemma Best.replace (hx : V.Best S x) (hy : V.Has (term i))
    (hp : V.Fact fun p => 0 < term i p) (hm : V.Fact fun p => answer p ∣ term i p)
    (hd : V.Fact fun p => term i p ∣ x p) : V.Best (insert i S) (term i) := by
  refine ⟨hy,hp,hm,?_⟩
  intro p ep j hj he
  rcases mem_insert.mp hj with rfl|hj
  · exact he
  exact Nat.dvd_antisymm ((hx.wins p ep j hj he) ▸ hd p ep) (hm p ep)

theorem select_subset (hr : V.Ready S) (hs : S ⊆ terms h) :
    V.Plan S.card (fun U => ∃ x, U.Best S x) := by
  induction S using Finset.induction_on with
  | empty =>
    apply Plan.done
    exact ⟨Prod.snd,V.has_right,V.pos,fun _ _ => Nat.gcd_dvd_right ..,by simp⟩
  | @insert i S hn ih =>
    rw [card_insert_of_notMem hn]
    have hi := hs (mem_insert_self ..)
    apply (ih (fun j hj => hr j (mem_insert_of_mem hj)) ((subset_insert ..).trans hs)).bind
    rintro R he ⟨x,hx⟩
    have hy := (hr _ (mem_insert_self ..)).persist he
    apply Plan.split hy
    · intro U hu hz
      apply Plan.done
      refine ⟨x,(hx.persist hu).keep ?_⟩
      intro p ep
      have hp : 0 < answer p := Nat.gcd_pos_of_pos_right _ (U.pos p ep)
      exact (hz p ep).trans_ne hp.ne
    intro U hu hp
    have hxu := hx.persist hu
    have hyu := hy.persist hu
    rw [show 1 = 1+0 from rfl]
    apply (Plan.rem hxu.has hyu hp).bind
    intro T ht hm
    apply Plan.split hm
    · intro A ha hz
      apply Plan.done
      have hu' := ht.trans ha
      refine ⟨_,(hxu.persist hu').replace (hyu.persist hu') (hp.persist hu') ?_ ?_⟩
      · exact fun p _ => multiples (terms_closed _) p i hi
      exact fun p ep => Nat.dvd_of_mod_eq_zero (hz p ep)
    intro A ha hnz
    apply Plan.done
    have hx' := hxu.persist (ht.trans ha)
    refine ⟨x,hx'.keep ?_⟩
    intro p ep heq
    have hd : term i p ∣ x p := heq.symm ▸ hx'.multiple p ep
    exact (Nat.mod_eq_zero_of_dvd hd).not_gt (hnz p ep)

theorem select (hr : V.Ready (terms h)) (hs : S ⊆ terms h) :
    V.Plan S.card (fun U => ∃ x, U.Best S x) :=
  select_subset (fun j hj => hr j (hs hj)) hs

lemma Best.correct {p : Input} (hx : V.Best (terms h) x) (ep : V.allowed p) (hc : cost p ≤ h) :
    x p = answer p := by
  obtain ⟨i,hi,he⟩ := occurrence _ (V.pos p ep) hc
  exact hx.wins p ep _ hi he

lemma verify (hx : V.Best (terms h) x) : V.Solves h 2 := by
  apply (Plan.rem V.has_left hx.has hx.positive).solves h 1
  intro U hu hm
  apply branch hm
  · intro T ht ha
    have hx' := hx.persist (hu.trans ht)
    apply (Plan.rem T.has_right hx'.has hx'.positive).solves h 0
    intro R hr hn
    apply branch hn
    · intro A hA hb
      have hw := hx'.persist (hr.trans hA)
      apply give hw.has
      intro p ep
      exact Nat.dvd_antisymm (Nat.dvd_gcd
        (Nat.dvd_of_mod_eq_zero (ha p (hr.subset _ (hA.subset _ ep))))
        (Nat.dvd_of_mod_eq_zero (hb p ep))) (hw.multiple p ep)
    intro A hA hb
    have hw := hx'.persist (hr.trans hA)
    apply slow
    intro p ep
    apply lt_of_not_ge
    intro hc
    have he : 0 < p.2 % x p := hb p ep
    rw [hw.correct ep hc,answer,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)] at he
    omega
  intro T ht ha
  have hw := hx.persist (hu.trans ht)
  apply slow
  intro p ep
  apply lt_of_not_ge
  intro hc
  have he : 0 < p.1 % x p := ha p ep
  rw [hw.correct ep hc,answer,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)] at he
  omega

lemma finish (hr : V.Ready (terms h)) : V.Solves h ((terms h).card+2) := by
  apply (select hr (Finset.Subset.refl _)).solves h 2
  rintro U _ ⟨x,hx⟩
  exact verify hx

end ShortGCD.Search.Context
