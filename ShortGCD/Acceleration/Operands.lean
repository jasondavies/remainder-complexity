module

public import ShortGCD.Acceleration.Recipe

@[expose] public section

/-! # A bounded number of operands with independent rows
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {H p r i n N : ℕ}

/-- A recipe whose listed values and all their subexpressions stay above
a specified floor. Each occurrence of a leaf is charged separately. -/
def OpeningAt (e : ℕ → ℕ) (n z H E : ℕ) : Prop :=
  ∃ x y P M, 0 < y ∧ y < x ∧ Recipe e n (depth H) H x y P M ∧
    (∀ k ∈ Icc 1 H, (P k).above e z) ∧
    (∀ k ∈ Icc 0 H, (M k).above e z) ∧
    total Formula.leaves H P M ≤ E ∧ total Formula.gates H P M ≤ E

def BoundedList (e : ℕ → ℕ) (n H E : ℕ) : Prop := OpeningAt e n (e n) H E

theorem from_success {C : ℕ} (hc : 0 < C) (hH : 0 < H) (s : Window.Bounded C e N)
    (hr : EnoughRoom C n (depth H) N)
    (h : Success (Entries e n) H (C*n) (Nat.gcd (e 0) (e 1))) :
    OpeningAt e n (e N) H (budget H) := by
  obtain ⟨x,y,P,M,hz,hy,hxy,ht⟩ :=
    recipe_of_opening hc hH s hr (opening_of_success hc hH s hr h)
  exact ⟨x,y,P,M,hy,hxy,ht,(ht.floor hz hxy).1,(ht.floor hz hxy).2,ht.sizes⟩

theorem window_list (s : Segment e (span r))
    (hs : e 0 ≤ 4*factor p r*e (span r)) (hH : 0 < H) (hp : 0 < p)
    (hr : level H*p ≤ r) : BoundedList e (span r) H (budget H) := by
  have h₁ := Nat.le_mul_of_pos_right (level H) hp
  have h₂ := level_large H
  obtain ⟨j,hj,hb⟩ := Window.offset (p:=p) s (by omega) hs
  let C := 10*(p+1)
  let n := length H C
  have hc : 0 < C := by unfold C; omega
  have hR : EnoughRoom C n (depth H) (span r-j) := room_at hp hr hj
  obtain ⟨x,y,P,M,hz,hy,hxy,hw⟩ := recipe_of_room hc hH hb (n:=n) le_rfl hR
  have he := height_lower hc n (depth H)
  unfold EnoughRoom at hR
  have ht := hw.shift (N:=span r) (by omega)
  unfold Window.shift at hz
  rw [Nat.add_sub_of_le (show j ≤ span r by omega)] at hz
  exact ⟨x,y,_,_,hy,hxy,ht,(ht.floor hz hxy).1,(ht.floor hz hxy).2,ht.sizes⟩

theorem window_size (s : Segment e N) (hi : i+span r ≤ N)
    (h : Real.logb 2 ((e i:ℝ) / e (i+span r)) ≤ (p:ℝ)*2^r+2) :
    e i ≤ 4*factor p r*e (i+span r) := by
  have ha : (0:ℝ) < e i := by exact_mod_cast s.pos i (by omega)
  have hb : (0:ℝ) < e (i+span r) := by exact_mod_cast s.pos _ hi
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
    show (p:ℝ)*2^r+2 = ↑(2+p*2^r:ℕ) by push_cast; ring,
    Real.rpow_natCast,div_le_iff₀ hb,pow_add] at h
  unfold factor
  rw [show 4 = (2:ℕ)^2 by decide]
  exact_mod_cast h

/-- The bounded-operand proposition only needs positivity through the
last entry of the window. The extra positive entry used by the outer
selection procedure is immaterial here. -/
theorem bounded_operands (hH : 0 < H) :
    ∃ C E : ℕ, 1 ≤ C ∧ 1 ≤ E ∧
      ∀ p r : ℕ, 1 ≤ p → C*p ≤ r →
      ∀ (e : ℕ → ℕ) (N i : ℕ), Segment e N → i+span r ≤ N →
      Real.logb 2 ((e i:ℝ) / e (i+span r)) ≤ (p:ℝ)*2^r+2 →
      BoundedList (Window.shift e i) (span r) H E := by
  refine ⟨level H,budget H,by have := level_large H; omega,?_,?_⟩
  · unfold budget
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  intro p r hp hr e N i s hi h
  apply window_list (Window.shift_segment s hi) _ hH hp hr
  simpa only [Window.shift,Nat.add_zero] using window_size s hi h

end ShortGCD.Acceleration.Formal
