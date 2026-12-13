module

public import ShortGCD.Search.Tape.Relabel

@[expose] public section

/-! # A common ordinary run for a fixed random tape
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Tape

open Query

/-- Return one stored value or ask for the remainder of two stored
values. The next free location is n+2 after n calls. -/
inductive Action where
  | give : ℕ → Action
  | ask : ℕ → ℕ → Action

/-- A deterministic policy after fixing the random tape. Fresh slots
retain the entire transcript, including repeated results. -/
structure Policy (w : ℕ) where
  choose : ℕ → Store → Action
  stable : ∀ n {s t}, obs w s t → choose n s = choose n t
  valid : ∀ n s i j, choose n s = .ask i j → 0 < s j

def push (s : Store) (n i j : ℕ) : Store := Function.update s (n+2) (s i % s j)

/-- Capped cost c and answer v for a run resumed after n calls. At
time T the answer is arbitrary, even if it has not yet been computed. -/
inductive Run {w : ℕ} (P : Policy w) (T c v : ℕ) : ℕ → Store → Prop where
  | cut {s} : T = c → Run P T c v T s
  | give {n s i} : n < T → P.choose n s = .give i → n = c → s i = v → Run P T c v n s
  | ask {n s i j} : n < T → P.choose n s = .ask i j →
      Run P T c v (n+1) (push s n i j) → Run P T c v n s

variable {w h n T g d i j c v : ℕ} {S L : Finset ℕ} {s : Store}
  {P : Policy w} {C : Chart T 0 g} {D : Chart T d g}

lemma Run.elapsed (r : Run P T c v n s) : n ≤ c := by
  induction r with
  | cut e => exact e.le
  | give _ _ e _ => exact e.le
  | ask _ _ _ ih => omega

lemma Run.answer (r : Run P T c v n s) (ht : n < T)
    (he : P.choose n s = .give i) : s i = v := by
  cases r with
  | cut => omega
  | give _ e _ ha =>
    rw [e] at he
    exact Action.give.inj he ▸ ha
  | ask _ e => simp [e] at he

lemma Run.resume (r : Run P T c v n s) (ht : n < T)
    (he : P.choose n s = .ask i j) : Run P T c v (n+1) (push s n i j) := by
  cases r with
  | cut => omega
  | give _ e => simp [e] at he
  | ask _ e h =>
    rw [e] at he
    obtain ⟨rfl,rfl⟩ := Action.ask.inj he
    exact h

/-- Charge every stopped exceptional input, even if it guessed a
correct final value in the zero-test model. -/
def hits (h g : ℕ) (v : ℕ → ℕ) := (level h).filter fun i => v i = g

def Report (w h g u : ℕ) (t v : ℕ → ℕ) :=
  ∃ n S L, n ≤ u ∧ Meter w h n S L ∧
    ((n = u ∧ ∀ d ∈ level h, d ∉ L → u < t d) ∨
      (L ∪ hits h g v ⊆ S ∧ (L ∪ hits h g v).card ≤ L.card+w))

variable {u : ℕ} {t a : ℕ → ℕ} {F : ∀ d, Chart T d g}

/-- No conditions on the continuation after the ordinary and
exceptional computations first diverge. -/
def Live (P : Policy w) (h n : ℕ) (C : Chart T 0 g) (F : ∀ d, Chart T d g)
    (s : Store) (L : Finset ℕ) (t a : ℕ → ℕ) : Prop :=
  ∀ d ∈ level h, d ∉ L → Run P T (t d) (a d) n (subst w h C (F d) ∘ s)

lemma Live.stop (r : Live P h n C F s L t a) (m : Meter w h n S L) (hu : n ≤ u)
    (ht : n < T) (hv : ∀ i, C.Holds S (s i))
    (he : P.choose n s = .give i) : Report w h g u t a := by
  obtain ⟨K,hK,hc,ha⟩ := return_support m.toHistory ht.le (hv i) h w
  have hs : L ∪ hits h g a ⊆ L ∪ K := by
    intro d hd
    by_cases hn : d ∈ L
    · exact mem_union_left _ hn
    obtain ⟨hd,hg⟩ := mem_filter.mp ((mem_union.mp hd).resolve_left hn)
    have e := P.stable n (observes (F d) h w m.toHistory ht.le hv)
    have hv' := (r d hd hn).answer ht (e.trans he)
    exact mem_union_right _ (ha d (F d) (hv'.trans hg))
  exact ⟨n,S,L,hu,m,.inr ⟨hs.trans (union_subset m.tested hK),
    (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left hc _))⟩⟩

lemma Live.advance (r : Live P h n C F s L t a) (m : Meter w h n S L)
    (ht : n < T) (hv : ∀ i, C.Holds S (s i))
    (he : P.choose n s = .ask i j) :
    ∃ U A, Meter w h (n+1) U A ∧ (∀ k, C.Holds U (push s n i j k)) ∧
      Live P h (n+1) C F (push s n i j) A t a := by
  obtain ⟨U,A,hm,hS,hL,hz,ha⟩ := m.step ht (hv i) (hv j) (P.valid _ _ _ _ he)
  refine ⟨U,A,hm,?_,?_⟩
  · intro k
    simp only [push,Function.update_apply]
    split
    · exact hz
    exact (hv k).mono hS
  intro d hd hn
  have e := P.stable n (observes (F d) h w m.toHistory ht.le hv)
  have hr := (r d hd (fun h => hn (hL h))).resume ht (e.trans he)
  have eq : push (subst w h C (F d) ∘ s) n i j = subst w h C (F d) ∘ push s n i j := by
    ext k
    simp only [Function.comp_apply,push,Function.update_apply]
    split
    · exact (ha _ hd (F d) hn).symm
    rfl
  rwa [eq] at hr

lemma Live.report {n : ℕ} {s : Store} {S L : Finset ℕ}
    (r : Live P h n C F s L t a) (m : Meter w h n S L)
    (hv : ∀ i, C.Holds S (s i)) (ht : u < T) (hu : n ≤ u) :
    Report w h g u t a := by
  have hn := hu.trans_lt ht
  cases he : P.choose n s with
  | give i => exact r.stop m hu hn hv he
  | ask i j =>
    by_cases en : n = u
    · subst u
      refine ⟨n,S,L,le_rfl,m,.inl ⟨rfl,?_⟩⟩
      intro d hd hL
      have e := P.stable n (observes (F d) h w m.toHistory hn.le hv)
      exact ((r d hd hL).resume hn (e.trans he)).elapsed
    obtain ⟨U,A,hm,hv',hr⟩ := r.advance m hn hv he
    exact hr.report hm hv' ht (by omega)
termination_by u-n
decreasing_by omega

def Costs (P : Policy w) (h : ℕ) (F : ∀ d, Chart T d g) (t a : ℕ → ℕ) : Prop :=
  ∀ d ∈ level h, Run P T (t d) (a d) 0 (init ((F d).val 0) ((F d).val 1))

theorem Costs.prefix (r : Costs P h F t a) (hh : 0 < h) (hw : w ≤ 1) (hu : u < T) :
    Report w h g u t a := by
  obtain ⟨C,_⟩ := chart T 0 0 (F 0).pos
  let s := init (C.val 0) (C.val 1)
  have hv (i) : C.Holds {0,1} (s i) := by
    unfold s init
    split
    · exact .inr ⟨0,by simp,rfl⟩
    exact .inr ⟨1,by simp,rfl⟩
  have hr : Live P h 0 C F s ∅ t a := by
    intro d hd _
    unfold s
    rw [init_subst C (F d) w hd hh]
    exact r d hd
  exact hr.report (Meter.start hw h) hv hu (Nat.zero_le _)

end Tape

end ShortGCD.Search
