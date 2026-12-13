module

public import ShortGCD.Pivot.Rules
public import ShortGCD.Pivot.Mass

@[expose] public section

/-! # One step of the count in reverse
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

/-- Larger values of b allow more multipliers, smaller values
give a larger saving in the exponent of the grid size. -/
structure Range (γ b : ℝ) : Prop where
  pos : 0 < γ
  nn : 0 ≤ b
  room : γ+b ≤ 1

variable {γ b : ℝ} {R : Rules} {p q : State} {e : Entry} {J f : ℕ}

lemma Range.small (h : Range γ b) : γ ≤ 1 := by linarith [h.nn,h.room]

def mass (γ b : ℝ) (p : State) := down (1+γ) p.1 * down b p.2

lemma mass_nn (γ b : ℝ) (p : State) : 0 ≤ mass γ b p :=
  mul_nonneg (down_nn ..) (down_nn ..)

def ratio (p : State) := p.1 / p.2

lemma ratio_pos (h : Valid p) : 0 < ratio p := Nat.div_pos h.2.le h.1

lemma Range.scaling (H : Range γ b) (hj : 0 < J)
    (h₁ : 0 < q.1) (h₂ : 0 < q.2) (hx : q.1 ≤ J * p.1) (hy : q.2 ≤ J * p.2) :
    mass γ b p ≤ (J:ℝ)^2 * mass γ b q := by
  have hj₁ : (1:ℝ) ≤ J := by exact_mod_cast hj
  have hp := H.pos
  calc
    _ = (J:ℝ)^(1+γ+b) * (down (1+γ) (J*p.1) * down b (J*p.2)) := by
      rw [down_mul,down_mul]
      unfold mass
      have he := down_cancel (1+γ+b) J hj
      rw [down_add hj] at he
      conv_lhs => rw [← one_mul (down _ _ * _)]; lhs; rw [← he]
      ring
    _ ≤ _ := by
      refine mul_le_mul ?_ ?_ (mul_nonneg (down_nn ..) (down_nn ..)) (by positivity)
      · rw [← rpow_two]
        exact rpow_le_rpow_of_exponent_le hj₁ (by linarith [H.room])
      · exact mul_le_mul (down_anti (by positivity) h₁ hx) (down_anti H.nn h₂ hy)
          (down_nn ..) (down_nn ..)

lemma Range.pull (H : Range γ b) (hj : 0 < J) (hu : R.stretch ≤ J) (s : R.Step p q) (c : R.Code p q e f) :
    mass γ b p ≤ down (1+γ) (ratio p) * (down b f * ((J:ℝ)^2 * mass γ b q)) := by
  have hp := s.after.1
  have hw := hp.trans s.after.2
  have hf := Nat.pos_of_mem_divisors c.factor
  have hr := ratio_pos s.before
  have hs := s.size.trans (Nat.mul_le_mul_right p.2 hu)
  have hx : ratio p*q.1 ≤ J*p.1 := calc
    _ ≤ ratio p*(J*p.2) := Nat.mul_le_mul_left _ hs
    _ = J*(p.2*(p.1/p.2)) := by unfold ratio; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  have hl : f*q.2 ≤ J*p.2 := c.small.le.trans hs
  refine (H.scaling (q:=(ratio p*q.1,f*q.2)) hj (by exact Nat.mul_pos hr hw)
    (by exact Nat.mul_pos hf hp) hx hl).trans_eq ?_
  simp only [mass,down_mul]
  ring

def divisorSum (b : ℝ) (A : ℕ) := ∑ f ∈ A.divisors, down b f

/-- A single pair can have many admissible predecessors. Their total
mass is controlled by a sum over entries at the destination only. -/
theorem Range.fiber (H : Range γ b) (hj : 0 < J) (hu : R.stretch ≤ J) (hc : q.1.Coprime q.2)
    (V : Finset State) (h : ∀ p ∈ V, R.Step p q) :
    ∑ p ∈ V, mass γ b p ≤
      (∑ e ∈ R.menu q, divisorSum b e.1) * ((4/γ) * ((J:ℝ)^2 * mass γ b q)) := by
  have hp := H.pos
  rw [sum_mul]
  apply cover_sum (fun p e => ∃ f, R.Code p q e f) (fun _ _ => mass_nn ..)
  · intro p hp
    obtain ⟨e,f,c⟩ := (h p hp).code
    exact ⟨e,c.avail,f,c⟩
  intro e _ U hu' h₁
  unfold divisorSum
  rw [sum_mul]
  apply cover_sum (fun p f => R.Code p q e f) (fun _ _ => mass_nn ..)
  · intro p hp
    obtain ⟨f,c⟩ := h₁ p hp
    exact ⟨f,c.factor,c⟩
  intro f _ W hw h₂
  rw [mul_left_comm]
  have hs (p) (hp : p ∈ W) := h p (hu' (hw hp))
  refine weight_inj H.pos H.small (mul_nonneg (down_nn ..)
    (mul_nonneg (by positivity) (mass_nn ..))) ratio (fun p hp => ratio_pos (hs p hp).before)
    ?_ (fun p hp => H.pull hj hu (hs p hp) (h₂ p hp))
  exact fun _ hx _ hy hr => (h₂ _ hx).unique (h₂ _ hy) hc hr

def toll (R : Rules) (γ b : ℝ) (J : ℕ) (q : State) :=
  1 + (8/γ) * (J:ℝ)^2 * ∑ e ∈ R.menu q, divisorSum b e.1

lemma Range.toll_ge (H : Range γ b) (R : Rules) (J : ℕ) (q : State) :
    1 ≤ toll R γ b J q := by
  have := H.pos
  apply le_add_of_nonneg_right
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => down_nn ..)

theorem Range.reverse_step (H : Range γ b) (hj : 0 < J) (hu : R.stretch ≤ J) (hc : q.1.Coprime q.2)
    (V : Finset State) (h : ∀ p ∈ V, R.Step p q) :
    ∑ p ∈ V, mass γ b p ≤ (toll R γ b J q / 2) * mass γ b q := by
  apply (H.fiber hj hu hc V h).trans
  unfold toll
  rw [add_div,add_mul]
  exact (le_of_eq (by ring : _ = 8 / γ * (J:ℝ)^2 *
    (∑ e ∈ R.menu q, divisorSum b e.1) / 2 * mass γ b q)).trans
    (le_add_of_nonneg_left (mul_nonneg (by norm_num) (mass_nn ..)))

lemma Range.terminal (H : Range γ b) {V : Finset State}
    (h : ∀ p ∈ V, Valid p ∧ p.2 = 1) : ∑ p ∈ V, mass γ b p ≤ 4 / γ := by
  rw [← mul_one (4/γ)]
  apply weight_inj H.pos H.small zero_le_one Prod.fst
  · exact fun p hp => (h p hp).1.1.trans (h p hp).1.2
  · exact fun x hx y hy he => Prod.ext he ((h x hx).2.trans (h y hy).2.symm)
  · intro p hp
    rw [mass,(h p hp).2]
    simp [down]

end ShortGCD.Pivot
