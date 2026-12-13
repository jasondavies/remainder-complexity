module

public import ShortGCD.Pivot.Priming
public import ShortGCD.Pivot.Endgame

@[expose] public section

/-! # Two multipliers suffice for a decrease at the packed rate
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

open Packed

variable {s U V : Finset ℕ} {T k n A x y d P H : ℕ} {p : State}

/-- The tail uses multiplier one. -/
lemma endgame (h : Solves ∅ 0 k p) (hu : 1 ∈ s) : Possible s k p := by
  induction h with
  | done hx => exact .stop hx
  | step he _ ih =>
    cases he with
    | @euclid x y hx hy hz =>
      have hm : 1 < y := by
        by_contra! ha
        have h₁ : y = 1 := by omega
        rw [h₁,Nat.mod_one] at hz
        omega
      apply Possible.step hu hx hm Nat.one_pos
      · simpa only [ordinary] using hz
      · simpa only [ordinary] using ih
    | packed _ _ hj hj' => omega

/-- A complete two-move stage, with a Euclidean tail if either
denominator is already small enough. -/
theorem stages (ht' : T ≤ 2^n) (hn : 0 < n)
    (hl : lower n T ≤ 2^H) (hs : s = insert 1 (U ∪ V))
    (hU : Prepares U n T) (hV : Offers V n T d) (hp : ∀ A ∈ U, 0 < A)
    (hc : x.Coprime y) (hx : y < x) (hy : 0 < y) (hb : y ≤ 2^n) (hk : y ≤ 2^(k*d)) :
    Possible s (2*H+2*k) (x,y) := by
  subst s
  have hn' : 2^n < top n :=
    Nat.pow_lt_pow_right (by decide) (by omega : n < 2*n)
  induction k generalizing x y with
  | zero =>
    rw [zero_mul,pow_zero] at hk
    have he : y = 1 := by omega
    subst y
    exact .stop hx
  | succ k ih =>
    have h₀ : 1 ∈ insert 1 (U ∪ V) := mem_insert_self ..
    rcases le_or_gt y (2^H) with hh|hh
    · exact (endgame (finish hc hx hy hh) h₀).weaken (Nat.le_add_right ..)
    have hh' : 1 < y := lt_of_le_of_lt (one_le_pow₀ (by decide)) hh
    have hT : y*T ≤ top n := by
      rw [top,two_mul,pow_add]
      exact Nat.mul_le_mul hb ht'
    obtain ⟨_,hr,hg⟩ := division hc hh'
    obtain ⟨A,hA,ha,ha',hc',hg'⟩ := hU (x%y) y hh' hr hg.symm (hl.trans hh.le)
      hT (hb.trans_lt hn')
    rw [mul_add,mul_one,← add_assoc]
    apply Possible.step (mem_insert_of_mem (mem_union_left V hA)) hx hh' (hp A hA) ha
    let w := update A x y
    change Possible _ _ (y,w)
    rcases le_or_gt w (2^H) with hw|hw
    · exact (endgame (finish hc' ha' ha hw) h₀).weaken (by omega)
    have hw' : 1 < w := lt_of_le_of_lt (one_le_pow₀ (by decide)) hw
    have h₁ : w ≤ 2^n := ha'.le.trans hb
    obtain ⟨_,h₂,h₃⟩ := division hc' hw'
    obtain ⟨B,hB,hb',hz,hc'',hh''⟩ :=
      hV (y%w) w hw' h₂ h₃.symm hg' (hl.trans hw.le) (h₁.trans_lt hn')
    apply Possible.step (mem_insert_of_mem (mem_union_right U hB)) ha' hw' hb' hz
    let z := update B y w
    have h₄ : z < w := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^d)).trans_lt hh''
    refine ih hc'' h₄ hz (h₄.le.trans h₁) ?_
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^d)
    rw [Nat.succ_mul,add_comm,pow_add] at hk
    exact (hh''.trans ha').le.trans hk

end ShortGCD.Pivot
