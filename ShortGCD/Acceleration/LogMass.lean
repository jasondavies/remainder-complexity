module

public import ShortGCD.Acceleration.Sampling

@[expose] public section

/-! # Real logarithmic lengths from integer differences

The error in the total telescopes to a single bit. Only edges longer
than the threshold need to absorb individual rounding errors.
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

open Real

variable {e : ℕ → ℕ} {i j N n k l x : ℕ}

def width (e : ℕ → ℕ) (i j : ℕ) := Real.logb 2 ((e i:ℝ) / e j)

def shortMass (e : ℕ → ℕ) (N k : ℕ) : ℝ :=
  ∑ i ∈ range N, if width e i (i+1) ≤ k then width e i (i+1) else 0

def longMass (e : ℕ → ℕ) (N k : ℕ) : ℝ :=
  ∑ i ∈ range N, if (k:ℝ) < width e i (i+1) then width e i (i+1) else 0

theorem width_eq (s : Segment e N) (hi : i ≤ N) (hj : j ≤ N) :
    width e i j = Real.logb 2 (e i) - Real.logb 2 (e j) := by
  have hp : (0:ℝ) < e i := by exact_mod_cast s.pos i hi
  have hq : (0:ℝ) < e j := by exact_mod_cast s.pos j hj
  exact Real.logb_div hp.ne' hq.ne'

theorem lg_bounds (hx : 0 < x) :
    (lg x:ℝ) ≤ Real.logb 2 x ∧ Real.logb 2 x < (lg x:ℝ)+1 := by
  have hp : (0:ℝ) < x := by exact_mod_cast hx
  constructor
  · rw [le_logb_iff_rpow_le (by norm_num) hp, rpow_natCast]
    exact_mod_cast pow_lg hx
  · rw [← Nat.cast_succ,logb_lt_iff_lt_rpow (by norm_num) hp,rpow_natCast]
    exact_mod_cast pow_lg_succ x

theorem width_round (s : Segment e N) (hi : i ≤ j) (hj : j ≤ N) :
    width e i j < ↑(lg (e i) - lg (e j):ℕ) + (1:ℝ) ∧
    (↑(lg (e i) - lg (e j):ℕ):ℝ) < width e i j + 1 := by
  rw [width_eq s (hi.trans hj) hj,Nat.cast_sub (shrink_lg s hi hj)]
  obtain ⟨ha,hb⟩ := lg_bounds (s.pos _ (hi.trans hj))
  obtain ⟨hc,hd⟩ := lg_bounds (s.pos _ hj)
  constructor <;> linarith

theorem width_total (s : Segment e N) (hn : n ≤ N) (k : ℕ) :
    shortMass e n k + longMass e n k = width e 0 n := by
  unfold shortMass longMass
  rw [← sum_add_distrib, width_eq s (by omega) hn]
  refine Eq.trans (b:=(∑ i ∈ range n, (Real.logb 2 (e i) - Real.logb 2 (e (i+1))))) ?_ ?_
  · apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [width_eq s (by omega) (by omega)]
    split_ifs <;> linarith
  · exact sum_range_sub' (fun i => Real.logb 2 (e i)) n

theorem round_total (s : Segment e N) (k : ℕ) :
    shortMass e N k + longMass e N k ≤ (low k e N:ℝ) + high k e N + 1 := by
  rw [width_total s le_rfl,← Nat.cast_add,total_edge]
  have hm := edge_total s le_rfl
  have he : lg (e 0) - lg (e N) = mass (edge e) N := by omega
  exact (he ▸ (width_round s (Nat.zero_le N) le_rfl).1).le

theorem round_high (s : Segment e N) (hl : 4*l+3 ≤ 3*k) :
    (4*(l:ℝ)+3)*high k e N ≤ (4*(l:ℝ)+6)*longMass e N k := by
  unfold high mass longMass
  rw [Nat.cast_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  have hr : (edge e i:ℝ) < width e i (i+1) + 1 :=
    (width_round s (Nat.le_succ i) (mem_range.mp hi)).2
  unfold above
  by_cases he : k < edge e i
  · have hd : (k:ℝ)+1 ≤ ↑(edge e i) := by exact_mod_cast he
    have hw : (k:ℝ) < width e i (i+1) := by linarith
    have hk : 4*(l:ℝ)+3 ≤ 3*k := by exact_mod_cast hl
    rw [ite_eq_left he,ite_eq_left hw]
    nlinarith [mul_le_mul_of_nonneg_left hr.le (show (0:ℝ) ≤ 4*l+3 by positivity)]
  · rw [ite_eq_right he,Nat.cast_zero,mul_zero]
    split
    · have : (0:ℝ) ≤ width e i (i+1) := by linarith
      positivity
    · simp

theorem transport (s : Segment e N) (hl : 4*l+3 ≤ 3*k) (hp : 0 < l) {T : ℕ}
    (hb : (2*l)*low k e N ≤ (2*l+3)*high k e N + (2*l)*T) :
    shortMass e N k ≤ (1+3/(l:ℝ))*longMass e N k + T + 1 := by
  have h₁ := round_total s k
  have h₂ := round_high s hl
  have h₃ : (2*(l:ℝ))*low k e N ≤ (2*(l:ℝ)+3)*high k e N + (2*(l:ℝ))*T :=
    by exact_mod_cast hb
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 2*l by positivity)
  have hl' : (0:ℝ) < l := by exact_mod_cast hp
  field_simp
  linarith

end ShortGCD.Acceleration.Formal
