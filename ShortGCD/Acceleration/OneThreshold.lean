module

public import ShortGCD.Acceleration.LogMass
public import ShortGCD.Acceleration.Operands

@[expose] public section

/-! # One threshold for the full range of logarithmic lengths

Using twice the integer parameter absorbs both the rounding cost and
the polynomial factor in the cap. No restriction on the upper endpoint
of the range of thresholds is lost.
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

open Filter Real
open scoped Topology

variable {S : ℕ → Prop} {e : ℕ → ℕ} {H l k N w g d : ℕ}

/-- Eventually any fixed power of twice the parameter fits in one exponential. -/
theorem room_eventually (d : ℕ) : ∀ᶠ l : ℕ in atTop, (2*l)^d ≤ 2^l := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (show (1:ℝ) < 2 by norm_num)
  have h' := (h.const_mul ((2:ℝ)^d)).eventually (gt_mem_nhds
    (show (2:ℝ)^d * 0 < 1 by simp))
  filter_upwards [h'] with l hl
  change (2:ℝ)^d * ((l:ℝ)^d / 2^l) < 1 at hl
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,← mul_pow] at hl
  exact_mod_cast hl.le

structure Wide (H l : ℕ) : Prop where
  large : 1024 ≤ l
  opening : H+2 ≤ l
  size : sparseSize H ≤ l
  endpt : 2^degree H + 1 ≤ l
  room : (2*l)^(strength H+2+strength H) ≤ 2^l

theorem wide_eventually (H : ℕ) : ∀ᶠ l : ℕ in atTop, Wide H l := by
  filter_upwards [eventually_ge_atTop 1024,eventually_ge_atTop (H+2),
    eventually_ge_atTop (sparseSize H),eventually_ge_atTop (2^degree H+1),
    room_eventually (strength H+2+strength H)] with l h₀ h₁ h₂ h₃ h₄
  exact ⟨h₀,h₁,h₂,h₃,h₄⟩

theorem twice_le (hl : 0 < l) : 2*l ≤ 2^l := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self

theorem Wide.cap (q : Wide H l) (hu : k ≤ 2^(2*l)) :
    k*(2*l)^strength H*(2*l)^2*(2*l)^strength H ≤ 2^(2*(2*l)) := by
  rw [mul_assoc k,← pow_add,mul_assoc,← pow_add]
  apply (Nat.mul_le_mul hu q.room).trans
  rw [← pow_add]
  exact exp_le (by omega)

theorem Wide.end_slack (q : Wide H l) (hk : 0 < k) :
    slack H k (2*l)+1 ≤ k^2*l^(degree H+1) := by
  have hl : 0 < l := by have := q.large; omega
  have hm : 0 < k^2*l^degree H := by positivity
  have he := Nat.mul_le_mul_left (k^2*l^degree H) q.endpt
  rw [mul_add,mul_one] at he
  rw [slack,mul_pow,pow_succ l,mul_comm (2^degree H),← mul_assoc,← mul_assoc]
  omega


theorem real_band (s : Sample S e N w g) (q : Wide H l)
    (ht : 2^l ≤ k) (hu : k ≤ 2^(2*l)) (hno : ¬ Success S H w g) :
    shortMass e N k ≤ (1+3/(l:ℝ))*longMass e N k + (k:ℝ)^2*l^(degree H+1) := by
  have hl := q.large
  have hk := (twice_le (l:=l) (by omega)).trans ht
  have hb := s.threshold (l:=2*l) (by omega) (by have := q.opening; omega)
    (by have := q.size; omega) hk (q.cap hu) hno
  refine (transport s.seg (by omega) (by omega) hb).trans ?_
  rw [add_assoc]
  exact add_le_add_right (by exact_mod_cast q.end_slack (k:=k) (by omega)) _

/-- The same alternatives hold throughout a segment with a reserve.
If the opening exists, its operands are drawn from the initial n edges,
and all divisors are at least the final entry of the longer segment. -/
theorem one_threshold (hH : 0 < H) :
    ∃ F L : ℕ, ∀ l k : ℕ, L ≤ l → 2^l ≤ k → k ≤ 2^(2*l) →
    ∀ (e : ℕ → ℕ) (n N : ℕ) (p : ℝ), Segment e N → 2 ≤ n → 1 ≤ p →
    (∀ j ≤ N, Real.logb 2 ((e 0:ℝ)/e j) ≤ p*j) →
    (n:ℝ)*(100*p)^(depth H+3) ≤ N →
    OpeningAt e n (e N) H (budget H) ∨
      ∀ i m : ℕ, i+m ≤ n →
        shortMass (Window.shift e i) m k ≤
          (1+3/(l:ℝ))*longMass (Window.shift e i) m k + (k:ℝ)^2*l^F := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 (wide_eventually H)
  refine ⟨degree H+1,L,?_⟩
  intro l k hl ht hu e n N p s hn hp hw hr
  have hc : 0 < ⌈p⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have h₁ := log_bound s hw
  have h₂ := reserve_scale hp hn hr
  by_cases h : Success (Entries e n) H (⌈p⌉₊*n) (Nat.gcd (e 0) (e 1))
  · exact .inl (from_success hc hH h₁ h₂ h)
  · exact .inr (fun i m hi =>
      real_band ((sample_of_room hc h₁ h₂).take i m hi) (hL l hl) ht hu h)

end ShortGCD.Acceleration.Formal
