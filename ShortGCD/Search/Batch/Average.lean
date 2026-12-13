module

public import ShortGCD.Search.Batch.Draw
public import ShortGCD.Search.Batch.Partition
public import ShortGCD.Search.Batch.Objectives

@[expose] public section

/-! # From a fair bit to any success probability
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Batch

open Query Function

open MeasureTheory Tape

variable {w h k m b : ℕ} {p : ℝ}

def chances (p : ℝ) : Fin 3 → ℝ := ![p/2,p/2,1-p]

lemma chances_nn (hp : 0 ≤ p) (hp' : p ≤ 1) (i : Fin 3) (_ : i ∈ univ) :
    0 ≤ chances p i := by
  fin_cases i <;> simp [chances] <;> linarith

lemma chances_total (p : ℝ) : ∑ i : Fin 3, chances p i = 1 := by
  rw [Fin.sum_univ_three]
  simp only [chances]
  norm_num

def giveUp (w : ℕ) : Tree w 2 := .ret 0

theorem average_upper (hw : w ≤ 1) (hk : (terms h).card ≤ 2^k) (hb : 0 < b)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Average w (h+2) p ((p/2)*pairCost w h k b) := by
  obtain ⟨q,r,he⟩ := one_bit hw hk hb
  let A : Fin 3 → Policy w := ![q.policy,r.policy,(giveUp w).policy]
  have hf := chances_nn hp hp'
  refine ⟨by positivity,Fin 3,inferInstance,draw univ (chances p),A,
    draw_prob hf (chances_total _),measured _,?_,?_⟩
  · intro a y _ _ _
    obtain ⟨x,z,hq,hr,_⟩ := he a y (init a y) rfl rfl
    refine ⟨(Set.to_countable _).measurableSet,?_⟩
    rw [draw_event hf]
    have hs : ({0,1} : Finset (Fin 3)) ⊆ univ.filter (fun i => i ∈ succeeds A a y) := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact ⟨x,hq.policy⟩
      exact ⟨z,hr.policy⟩
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hf i (mem_univ _)))
    simp [chances]
  intro a y _ _ hg T
  obtain ⟨x,z,hq,hr,hc⟩ := he a y (init a y) rfl rfl
  have hu : Exec (giveUp w) (init a y) 0 a := .ret 0 _
  rw [draw_sum hf,Fin.sum_univ_three]
  change p/2*((trial q.policy T a y).1:ℝ) + p/2*((trial r.policy T a y).1:ℝ) +
    (1-p)*((trial (giveUp w).policy T a y).1:ℝ) ≤ _
  simp only [hq.trial,hr.trial,hu.trial,Nat.zero_min,Nat.cast_zero,mul_zero,add_zero]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (Nat.add_le_add (min_le_left x T) (min_le_left z T)).trans (hc hg)

end Batch

end ShortGCD.Search
