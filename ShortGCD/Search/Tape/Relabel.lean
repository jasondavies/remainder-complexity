module

public import ShortGCD.Search.Tape.Meter

@[expose] public section

/-! # Transferring one choice with a fixed random tape
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Tape

open Query

variable {w h n T g d i j x y : ℕ} {S L : Finset ℕ} {s : Store}
  {C : Chart T 0 g} {D : Chart T d g}

def obs (w : ℕ) (s t : Store) : Prop :=
  if w = 0 then Agree s t else ∀ i, s i = 0 ↔ t i = 0

def subst (w h : ℕ) (C : Chart T 0 g) (D : Chart T d g) :=
  if w = 0 then C.rename D else C.shift D h

lemma observes (D : Chart T d g) (h w : ℕ) (hs : History n S) (ht : n ≤ T)
    (hv : ∀ i, C.Holds S (s i)) :
    obs w (subst w h C D ∘ s) s := by
  unfold obs subst
  split
  · exact ⟨fun i => (hv i).zero D hs ht,fun i => (hv i).one D hs ht,
      fun i j => (hv i).lt D (hv j) hs ht⟩
  exact fun i => (hv i).shift_zero_iff D h hs ht

lemma init_subst (C : Chart T 0 g) (D : Chart T d g) (w : ℕ)
    (hd : d ∈ level h) (hh : 0 < h) :
    subst w h C D ∘ init (C.val 0) (C.val 1) = init (D.val 0) (D.val 1) := by
  ext i
  simp only [Function.comp_apply,init,subst]
  split <;> split
  · exact C.rename_code D (Nat.zero_le _)
  · exact C.rename_code D (cap_ge _)
  · exact C.shift_left D hd hh
  · exact C.shift_right D hd hh

/-- A single call preserves the substitution for every term outside
the enlarged set L'. -/
lemma Meter.step (m : Meter w h n S L) (ht : n < T)
    (hx : C.Holds S x) (hy : C.Holds S y) (hp : 0 < y) :
    ∃ U L', Meter w h (n+1) U L' ∧ S ⊆ U ∧ L ⊆ L' ∧ C.Holds U (x%y) ∧
      ∀ d ∈ level h, ∀ D : Chart T d g, d ∉ L' →
        subst w h C D (x%y) = subst w h C D x % subst w h C D y := by
  have hw := m.mode
  rcases show w = 0 ∨ w = 1 by omega with rfl|rfl
  · obtain ⟨U,hu,hv,hz,he⟩ := Chart.extend m.toHistory ht hx hy
    refine ⟨U,_,Meter.free hu h,hv,?_,hz,?_⟩
    · exact fun _ hi => mem_inter.mpr ⟨hv (m.tested hi),m.possible hi⟩
    exact fun _ hd D hn => he D (fun e => hn (mem_inter.mpr ⟨e,hd⟩))
  have hr : Record h n S L := ⟨m.toHistory,m.tested,m.possible,by simpa using m.count⟩
  obtain ⟨U,A,hu,hv,hl,hz,he⟩ := Chart.probe hr ht hx hy hp
  exact ⟨_,_,Meter.blind hu,hv,hl,hz,he⟩

/-- A return without another query can identify at most one extra
term with zero tests. With comparisons it cannot succeed at all. -/
lemma return_support (hs : History n S) (ht : n ≤ T)
    (hx : C.Holds S x) (h w : ℕ) :
    ∃ K : Finset ℕ, K ⊆ S ∧ K.card ≤ w ∧
      ∀ d, ∀ D : Chart T d g, subst w h C D x = g → d ∈ K := by
  by_cases hw : w = 0
  · refine ⟨∅,empty_subset _,by simp,?_⟩
    intro d D he
    rw [subst,ite_eq_left hw] at he
    exact ((hx.transfer D hs ht).ne hs ht he).elim
  rcases hx with rfl|⟨i,hi,rfl⟩
  · refine ⟨∅,empty_subset _,by simp,?_⟩
    intro d D he
    simp only [subst,ite_eq_right hw,Chart.shift_zero] at he
    exact (D.pos.ne he).elim
  refine ⟨{tag h i},singleton_subset_iff.mpr (hs.toClosed.tag_mem hi _),by simp; omega,?_⟩
  intro d D he
  have hb := (hs.mono ht).bound hi
  rw [subst,ite_eq_right hw,C.shift_code D h hb,Chart.image] at he
  split at he
  next e => exact mem_singleton.mpr e.symm
  exact ((D.large hb).ne' he).elim

end Tape

end ShortGCD.Search
