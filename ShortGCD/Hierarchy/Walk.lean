module

public import ShortGCD.Hierarchy.Trace
public import ShortGCD.Space.Pebbles
public import ShortGCD.Search.Cost

@[expose] public section

/-! # Lower bounds from time and storage on the graph -/

namespace ShortGCD.Hierarchy

open Finset Search Space

variable {S A F P Q T : Finset ℕ} {k n t d x y : ℕ}

lemma Trace.walk (h : Trace (graphGate S) F k A t P) (hf : F ⊆ {0,1}) :
    Walk k A P := by
  induction h with
  | start hp => exact .refl _ hp
  | @drop P Q t h hs ih =>
    exact ih.trans (.step h.bound ⟨fun hx hn => (hn (hs hx)).elim,
      fun hx hn => (hn (hs hx)).elim⟩ (.refl _ ((card_le_card hs).trans h.bound)))
  | @read P Q t x h hx hs hk ih =>
    have e {i} (hi : i ∈ Q) (ne : i ∉ P) : i = x := (mem_insert.mp (hs hi)).resolve_right ne
    refine ih.trans (.step h.bound ⟨?_,?_⟩ (.refl _ hk))
    · exact fun hu hn hv hm => (e hu hn).trans (e hv hm).symm
    intro i hi hn hp
    rw [e hi hn] at hp
    have := hf hx
    simp at this
    omega
  | @step P Q t x y z h hx hy ho hs hk ih =>
    have e {i} (hi : i ∈ Q) (ne : i ∉ P) : i = z := (mem_insert.mp (hs hi)).resolve_right ne
    refine ih.trans (.step h.bound ⟨?_,?_⟩ (.refl _ hk))
    · exact fun hu hn hv hm => (e hu hn).trans (e hv hm).symm
    exact fun hi hn _ => ⟨x,hx,y,hy,(e hi hn).trans ho.2.1⟩

lemma inputs (hk : 2 ≤ k) : Walk k ∅ {0,1} := by
  refine .step (by simp) (Q:={0}) ?_ (.step (by simp; omega) ?_ (.refl _ (by simpa)))
  · constructor
    · simp
    simp
  constructor
  · simp; intros; omega
  simp

lemma Trace.start_bound {op : Gate} (h : Trace op F k A t P) : A.card ≤ k := by
  induction h with
  | start hp => exact hp
  | drop _ _ ih | read _ _ _ _ ih | step _ _ _ _ _ _ ih => exact ih

lemma Reach.walk (h : Reach (graphGate S) {0,1} F k t d) (hf : F ⊆ {0,1}) :
    ∃ P, Walk k ∅ P ∧ d ∈ P := by
  obtain ⟨n,_,P,hp,hd⟩ := h
  have hk := hp.start_bound
  simp at hk
  exact ⟨P,(inputs hk).trans (hp.walk hf),hd⟩

lemma Reach.time (h : Reach (graphGate S) {0,1} F k t d)
    (hc : Cone d S) (hf : F ⊆ {0,1}) : S.card-2 ≤ t := by
  obtain ⟨n,hn,P,hp,hd⟩ := h
  obtain ⟨U,hu,he⟩ := hp.history hf
  have := (card_le_card (hc.least U hu.toClosed (he hd))).trans hu.card
  omega

/-- Evaluating in topological order never requires reloads. -/
lemma topological (hc : Closed S) :
    Trace (graphGate S) ∅ S.card {0,1} (S.card-2) S := by
  suffices ∀ T, Closed T → T ⊆ S →
      Trace (graphGate S) ∅ S.card {0,1} (T.card-2) T from this S hc (Subset.refl _)
  intro T ht
  refine ht.induction (P := fun U => U ⊆ S →
    Trace (graphGate S) ∅ S.card {0,1} (U.card-2) U) ?_ ?_
  · intro h
    have eq : #({0,1} : Finset ℕ)-2 = 0 := by simp
    rw [eq]
    exact .start _ (card_le_card h)
  intro U hu i hi j hj hlt hne ih he
  have b : 2 ≤ U.card := one_lt_card.mpr ⟨i,hi,j,hj,hlt.ne⟩
  have eq : (insert (node i j) U).card-2 = U.card-2+1 := by
    rw [card_insert_of_notMem hne]
    omega
  rw [eq]
  exact (ih ((subset_insert ..).trans he)).step hi hj
    ⟨hlt,rfl,he (mem_insert_self ..)⟩ (Subset.refl _) (card_le_card he)

lemma cone_reach (h : Cone d S) : Reach (graphGate S) {0,1} ∅ S.card (S.card-2) d :=
  ⟨_,le_rfl,S,topological h.toClosed,h.root⟩

end ShortGCD.Hierarchy
