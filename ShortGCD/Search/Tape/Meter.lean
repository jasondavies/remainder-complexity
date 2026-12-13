module

public import ShortGCD.Search.Query
public import ShortGCD.Search.Probe

@[expose] public section

/-! # Prefixes of the ordinary run and the cost of testing a candidate
-/

noncomputable section

namespace ShortGCD.Search

open Finset
open scoped Classical

namespace Tape

/-- The index w is 0 for comparisons and 1 for zero tests alone. The
level h candidates in L have already been distinguished. -/
structure Meter (w h n : ℕ) (S L : Finset ℕ) : Prop extends History n S where
  mode : w ≤ 1
  tested : L ⊆ S
  possible : L ⊆ level h
  count : (S ∩ terms h).card + w * L.card ≤ n+2

variable {w h n : ℕ} {S L U : Finset ℕ}

lemma Meter.free (hs : History n S) (h : ℕ) : Meter 0 h n S (S ∩ level h) :=
  ⟨hs,by decide,inter_subset_left,inter_subset_right,by
    simpa using (card_le_card (inter_subset_left (s₁:=S) (s₂:=terms h))).trans hs.card⟩

lemma Meter.blind (hs : Record h n S L) : Meter 1 h n S L :=
  ⟨hs.toHistory,le_rfl,hs.tested,hs.possible,by simpa using hs.count⟩

lemma Meter.start (hw : w ≤ 1) (h : ℕ) : Meter w h 0 {0,1} ∅ :=
  ⟨History.start,hw,empty_subset _,empty_subset _,by
    simpa using (Record.start h).count⟩

/-- Every collection of r>0 distinct last-level terms forces at least
h-1 earlier calls, even if all r share their proper subterms. -/
lemma prefix_size (hh : 0 < h) (hs : Closed S) (hu : U ⊆ S)
    (hl : U ⊆ level h) (hn : U.Nonempty) :
    h+1 + U.card ≤ (S ∩ terms h).card := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨V,hv,hc⟩ := mem_level.mp (hl hi)
  let R := V.erase i
  have he : R.card = h+1 := by
    unfold R
    rw [card_erase_of_mem hv.root,hc]
    omega
  have hR : Closed R := hv.erase (level_gt (hl hi) hh)
  have hd : Disjoint R U := by
    refine disjoint_left.mpr ?_
    intro j hj hj'
    obtain ⟨W,hw,hw'⟩ := mem_level.mp (hl hj')
    have := card_le_card (hw.least _ hR hj)
    omega
  have hsub : R ∪ U ⊆ S ∩ terms h := by
    intro j hj
    rcases mem_union.mp hj with e|e
    · have hm := (mem_erase.mp e).2
      exact mem_inter.mpr ⟨hv.least _ hs (hu hi) hm,
        hv.least _ (terms_closed _) (level_subset _ (hl hi)) hm⟩
    exact mem_inter.mpr ⟨hu e,level_subset _ (hl e)⟩
  simpa only [card_union_of_disjoint hd,he] using card_le_card hsub

lemma Meter.nonempty (m : Meter w h n S L) (hh : 0 < h) (hs : U ⊆ S)
    (hl : U ⊆ level h) (hn : U.Nonempty) :
    h-1 + U.card + w*L.card ≤ n := by
  have := prefix_size hh m.toClosed hs hl hn
  have := m.count
  omega

lemma Meter.price (m : Meter w h n S L) (hh : 0 < h) (hn : L.Nonempty) :
    h-1 + (w+1)*L.card ≤ n := by
  have := m.nonempty hh m.tested m.possible hn
  rw [add_mul,one_mul]
  omega

lemma Meter.complete (m : Meter w h n S L) (hs : level h ⊆ S) :
    W h + w * L.card ≤ n := by
  have hc := m.count
  rw [inter_eq_right.mpr (terms_cover m.toClosed hs),terms_card] at hc
  omega

lemma earlier (hh : 0 < h) : h-1 + (level h).card ≤ W h := by
  have hn := card_pos.mp ((Nat.factorial_pos h).trans_le (level_factorial h))
  have hs := prefix_size hh (terms_closed h) (level_subset h) (Subset.refl _) hn
  rw [inter_self,terms_card] at hs
  omega

end Tape

end ShortGCD.Search
