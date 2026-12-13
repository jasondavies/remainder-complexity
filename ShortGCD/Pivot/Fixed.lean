module

public import ShortGCD.Pivot.Tuning
public import ShortGCD.Pivot.Path
public import ShortGCD.Pivot.Bound

@[expose] public section

/-! # Counting the hits of a fixed sequence of multipliers
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

variable {L H n J A : ℕ} {c : List ℕ} {S : Finset State} {p : State}

def produce (A : ℕ) (p : State) : State := (p.2,update A p.1 p.2)

lemma Path.tail (h : Path (A::c) p) :
    (simple {A}).Step p (produce A p) ∧ Path c (produce A p) ∧ 0 < A := by
  cases h with
  | step hx hy hp hz h =>
    exact ⟨simple_step (mem_singleton_self A) hx hy hp hz,h,hp⟩

/-- Each instruction can have a different multiplier. There is no
charge here for a choice from the entire alphabet at each step. -/
theorem Precision.fixed (h : Precision L H) (hj : J ≤ 2^L)
    (hl : ∀ A ∈ c, A ≤ 2^J) (hs : ∀ p ∈ S, Path c p) :
    ∑ p ∈ S, mass (tilt L) (index L) p ≤
      exp (216 * (c.length+1) * L / H) := by
  have hr := fits_range h.large
  have hu : 4 / tilt L ≤ exp (16*L/H) :=
    (div_le_div_of_nonneg_right (by norm_num) hr.pos.le).trans h.price
  induction c generalizing S with
  | nil =>
    have ht (p) (hp : p ∈ S) : Valid p ∧ p.2 = 1 := by
      cases hs p hp with
      | stop hx => exact ⟨⟨Nat.one_pos,hx⟩,rfl⟩
    refine ((hr.terminal ht).trans hu).trans ?_
    simp only [List.length_nil,Nat.cast_zero,zero_add,mul_one]
    gcongr
    norm_num
  | cons A c ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · rw [sum_empty]; exact (exp_pos _).le
    let V := S.image (produce A)
    have ht (q) (hq : q ∈ V) : Path c q := by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact (hs p hp).tail.2.1
    obtain ⟨a,ha⟩ := hn
    have hp := (hs a ha).tail.2.2
    have hh := h.divisor hj hp (hl A (by simp))
    have hi := ih (fun B hB => hl B (List.mem_cons_of_mem A hB)) ht
    rw [← sum_fiberwise_of_maps_to (t:=V) (g:=produce A) (fun _ hp => mem_image_of_mem _ hp)]
    calc
      _ ≤ ∑ q ∈ V, divisorSum (index L) A * ((4 / tilt L) * mass (tilt L) (index L) q) := by
        apply sum_le_sum
        intro q hq
        have he (p) (hp : p ∈ S.filter fun p => produce A p = q) : (simple {A}).Step p q := by
          obtain ⟨hx,rfl⟩ := mem_filter.mp hp
          exact (hs _ hx).tail.1
        simpa [simple] using hr.fiber (J:=1) (by decide) le_rfl (ht _ hq).valid.2 _ he
      _ ≤ exp (200*L/H) * (exp (16*L/H) * exp (216 * (c.length+1) * L / H)) := by
        rw [← mul_sum,← mul_sum]
        have hn := hr.pos
        exact mul_le_mul hh (mul_le_mul hu hi (sum_nonneg (fun _ _ => mass_nn ..))
          (exp_pos _).le) (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => mass_nn ..)))
            (exp_pos _).le
      _ = _ := by
        rw [← exp_add,← exp_add,List.length_cons,Nat.cast_add,Nat.cast_one]
        ring_nf

theorem Precision.fixed_count (h : Precision L H) (hj : J ≤ 2^L)
    (hl : ∀ A ∈ c, A ≤ 2^J) (hs : ∀ p ∈ S, p.1 ≤ 2^n ∧ Path c p) :
    (#S:ℝ) ≤ exp ((2-tilt L)*n*log 2 + 216*(c.length+1)*L/H) := by
  rw [exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.fixed hj hl
    (fun p hp => (hs p hp).2)) (exp_pos _).le)
  rw [mul_sum]
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    sum_le_sum (s:=S) (fun p hp => full_mass h.large (hs p hp).2.valid.1 (hs p hp).1)

open Deterministic

lemma Precision.fixed_rate {k r : ℕ} (h : Precision L H)
    (hk : 8192 * (k+1) * L^2 ≤ H * n * bitLength L)
    (hr : 16 * r * L ≤ n * bitLength L) :
    (r:ℝ)*log 2 + ((2-tilt L)*n*log 2 + 216*(k+1)*L/H) ≤ 2*n*log 2 := by
  have h₀ : (0:ℝ) < L := by exact_mod_cast h.large
  have hH : (0:ℝ) < H := by exact_mod_cast h.pos
  have h₁ : 8192 * ((k:ℝ)+1) * L^2 ≤ H * n * (bitLength L:ℝ) := by exact_mod_cast hk
  have h₂ : 16 * (r:ℝ) * L ≤ n * (bitLength L:ℝ) := by exact_mod_cast hr
  have h₃ : 0 ≤ (8192:ℝ)*((k:ℝ)+1)*L^2 := by positivity
  have h₄ : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have h₅ := mul_le_mul_of_nonneg_right h₄ h₃
  have h₆ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ log 2 by linarith)
  have h₇ := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ H*log 2 from mul_nonneg hH.le (by linarith))
  unfold tilt
  field_simp
  linarith only [h₃,h₅,h₆,h₇]

theorem Precision.fixed_saving {r : ℕ} (h : Precision L H) (hj : J ≤ 2^L)
    (hl : ∀ A ∈ c, A ≤ 2^J) (hs : ∀ p ∈ S, p.1 ≤ 2^n ∧ Path c p)
    (hk : 8192 * (c.length+1) * L^2 ≤ H * n * bitLength L)
    (hr : 16 * r * L ≤ n * bitLength L) :
    2^r * #S ≤ 2^(2*n) := by
  have he (i : ℕ) : exp (i * log 2) = (2:ℝ)^i := by
    rw [exp_nat_mul,exp_log (by norm_num)]
  have hu := exp_le_exp.mpr (h.fixed_rate hk hr)
  rw [exp_add,he,show (2:ℝ)*n = ((2*n:ℕ):ℝ) by push_cast; rfl,he] at hu
  have hc := (mul_le_mul_of_nonneg_left (h.fixed_count hj hl hs)
    (by positivity : 0 ≤ (2:ℝ)^r)).trans hu
  exact_mod_cast hc

end ShortGCD.Pivot
