module

public import ShortGCD.Search.Batch.Average
public import ShortGCD.Search.Batch.Lottery

@[expose] public section

/-! # A hard cap at an arbitrary prescribed probability
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Batch

open Query Function

open MeasureTheory Tape

variable {w h k m b : ℕ} {p : ℝ}

theorem strict_upper (hw : w ≤ 1) (hk : (terms h).card ≤ 2^k)
    (hm : m ≤ (level (h+2)).card) (hp : p*(level (h+2)).card ≤ (m:ℝ)) :
    Strict w (h+2) p (capCost w h k m) := by
  obtain ⟨U,q,hu,hb,hs⟩ := sample hw hk hm
  let A (S) := if S ∈ U then (q S).policy else (giveUp w).policy
  let f (_ : Finset ℕ) : ℝ := (U.card:ℝ)⁻¹
  have hpos : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr hu
  have hf : ∀ i ∈ U, 0 ≤ f i := fun _ _ => inv_nonneg.mpr hpos.le
  have he : ∑ i ∈ U, f i = 1 := by
    unfold f
    rw [sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  refine ⟨Finset ℕ,inferInstance,draw U f,A,draw_prob hf he,measured A,?_,?_⟩
  · intro a y hy _ hg
    refine ⟨(Set.to_countable _).measurableSet,?_⟩
    rw [draw_event hf]
    have hsub : U.filter (fun S => wins (q S) a y) ⊆ U.filter (fun S => S ∈ succeeds A a y) := by
      intro S hS
      obtain ⟨hS,c,hc⟩ := mem_filter.mp hS
      refine mem_filter.mpr ⟨hS,c,?_⟩
      simp only [A,ite_eq_left hS]
      exact hc.policy
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hf i (mem_filter.mp hi).1))
    unfold f
    rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,le_div_iff₀ hpos]
    have hv : 0 < ((level (h+2)).card:ℝ) := by exact_mod_cast Tape.positive _
    have ha : (U.card:ℝ)*m ≤ ((level (h+2)).card:ℝ)*(U.filter fun S => wins (q S) a y).card :=
      by exact_mod_cast hs a y hy hg
    apply le_of_mul_le_mul_left _ hv
    exact (le_of_eq (by ring : _ = (U.card:ℝ)*(p*(level (h+2)).card))).trans
      ((mul_le_mul_of_nonneg_left hp hpos.le).trans ha)
  intro a y _ _ _ S
  by_cases hS : S ∈ U
  · obtain ⟨c,z,hc,hz⟩ := hb S hS a y
    refine ⟨c,z,?_,hz⟩
    simp only [A,ite_eq_left hS]
    exact hc.policy
  refine ⟨0,a,?_,Nat.zero_le _⟩
  simp only [A,ite_eq_right hS]
  exact (show Exec (giveUp w) (init a y) 0 a from .ret 0 _).policy

end Batch

end ShortGCD.Search
