module

public import ShortGCD.Deterministic.Margins

@[expose] public section

/-! # Counting moves across safe positions

Record only the multiplier of each move in the list. Its proof
supplies a choice of Euclidean operand and the exact new center.
Every safe index crossed is charged to a small multiplier.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open scoped Classical

variable {e v : ℕ → ℕ} {k h N C X Y i g D M : ℕ} {ms : List ℕ}

def limit (k : ℕ) := 2^budget k
def cap (k : ℕ) := 2^(36*k)
def safeBelow (v : ℕ → ℕ) (k C : ℕ) :=
  (sites (bits v) k (width k) (reach k)).filter (fun j => v j ≤ C)

def cheap (k : ℕ) (ms : List ℕ) := ∑ n ∈ range (cap k+1), ms.count n

lemma cheap_nil (k : ℕ) : cheap k [] = 0 := by simp [cheap]

lemma cheap_cons (k M : ℕ) (ms : List ℕ) :
    cheap k (M::ms) = cheap k ms + if M ≤ cap k then 1 else 0 := by
  simp only [cheap,List.count_cons,beq_iff_eq,sum_add_distrib]
  simp

lemma step_count (H : Vicinity v k C i g D) {j : ℕ} (hm : Move C (v j) (2^D) M X) :
    #(safeBelow v k C) ≤ #(safeBelow v k X) + (301*k)*(if M ≤ cap k then 1 else 0) := by
  let S := if M ≤ cap k then Icc i (i+300*k) else ∅
  have hs : safeBelow v k C ⊆ safeBelow v k X ∪ S := by
    intro t ht
    obtain ⟨ha,hb⟩ := mem_filter.mp ht
    by_cases hx : v t ≤ X
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,hx⟩)
    obtain ⟨hr,hg⟩ := mem_filter.mp ha
    have hr' := (mem_range.mp hr).trans_le (le_trans (Nat.le_succ _) (reach_room H.large))
    obtain ⟨hd,hl,hu⟩ := H.crossing hm.margin hr' hg (by omega) hb
    have hv : M ≤ cap k := by
      apply hm.bound.trans
      rw [← pow_mul]
      exact exp_le (by omega)
    apply mem_union_right
    rw [show S = Icc i (i+300*k) from ite_eq_left hv]
    exact mem_Icc.mpr ⟨hl,hu⟩
  refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  unfold S
  split
  · rw [Nat.card_Icc]
    have := H.large
    omega
  simp

inductive Route (v : ℕ → ℕ) (k : ℕ) : ℕ → ℕ → List ℕ → Prop
  | stop {C : ℕ} (hl : C < v (reach k)) : Route v k C C []
  | step {C X Y j M : ℕ} {ms : List ℕ}
      (hl : v (reach k) ≤ C) (hj : j ≤ width k)
      (move : Move C (v j) (limit k) M X)
      (tail : Route v k X Y ms) : Route v k C Y (M::ms)

lemma Route.shrinks (H : Route v k C Y ms) : 2^ms.length * Y ≤ C := by
  induction H with
  | stop => simp
  | step _ _ h _ ih =>
    rw [List.length_cons,pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans h.drops.le

lemma Route.pos (H : Route v k C Y ms) (h : 0 < ms.count M) : 0 < M := by
  induction H with
  | stop => simp at h
  | step _ _ h₁ _ ih =>
    simp only [List.count_cons,beq_iff_eq] at h
    split at h
    next he => subst M; exact h₁.pos
    next => exact ih h

namespace Slice

local notation "V" => front e h

variable (s : Slice e N k h)
include s

theorem route (hu : C ≤ V 2) :
    ∃ Y ms, Route V k C Y ms ∧ #(safeBelow V k C) ≤ 301*k * cheap k ms := by
  induction C using Nat.strong_induction_on with
  | h C ih =>
    by_cases hl : C < V (reach k)
    · refine ⟨C,[],.stop hl,?_⟩
      have he : safeBelow V k C = ∅ := by
        apply eq_empty_of_forall_notMem
        intro t ht
        obtain ⟨ha,hb⟩ := mem_filter.mp ht
        have hj := mem_range.mp (mem_filter.mp ha).1
        exact hl.not_ge ((s.front_segment.mono hj.le
          (by have := reach_room s.large; omega)).trans hb)
      simp [he]
    obtain ⟨i,g,D,H⟩ := s.location (le_of_not_gt hl) hu
    obtain ⟨j,M,X,_,hj,hm⟩ := H.move
    have hd := hm.drops
    obtain ⟨Y,ms,hp,hc⟩ := ih X (by omega) (by omega)
    refine ⟨Y,M::ms,.step (le_of_not_gt hl) (by have := H.index; omega : j ≤ width k)
      (hm.mono (exp_le H.bound)) hp,?_⟩
    rw [cheap_cons,mul_add]
    exact (step_count H hm).trans (Nat.add_le_add_right hc _)

end Slice

end ShortGCD.Deterministic.Initialization
