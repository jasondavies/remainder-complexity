module

public import ShortGCD.Counting.BitBound

@[expose] public section

/-! # Rankin bounds with a free exponent on the joint price
-/

noncomputable section

namespace ShortGCD.Counting

open Finset Real
open scoped Classical


variable {k n Y : ℕ} {θ : ℝ}

def slope (θ : ℝ) := (12+3*θ)*log 2 + 4*(θ-log θ)

lemma charge_ge (h : 0 < θ) : 1 ≤ θ-log θ := by linarith [log_le_sub_one_of_pos h]

lemma slope_pos (h : 0 < θ) : 0 < slope θ := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  unfold slope
  linarith [charge_ge h,mul_pos (by positivity : 0 < 12+3*θ) hp]

theorem log_tail (h : 0 < θ) {L m : ℝ} (hl : 0 ≤ L) (hm : 0 < m) :
    m*log (exp 1*(1+L/m)) ≤ θ*L + m*(θ-log θ) := by
  have hp : 0 < 1+L/m := by positivity
  have hh := log_le_sub_one_of_pos (mul_pos h hp)
  rw [log_mul h.ne' hp.ne'] at hh
  rw [log_mul (exp_pos _).ne' hp.ne',log_exp]
  have he := mul_le_mul_of_nonneg_left hh hm.le
  have hi : m*(θ*(1+L/m)-1) = m*θ + θ*L - m := by field_simp
  rw [hi] at he
  linarith

lemma tilt_arith (h : 0 < θ) (k : ℕ) (L : ℝ) :
    (9*((k:ℝ)+1))*log 2 + (1+θ)*((1+3*k)*log 2+L) +
      (4*k+2)*(θ-log θ) ≤ (1+θ)*L + slope θ*(k+1) := by
  unfold slope
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  linarith [charge_ge h,mul_pos h hl]

lemma flag_log (k : ℕ) : log (flags k) ≤ 9*((k:ℝ)+1)*log 2 := by
  have hp : 0 < (flags k:ℝ) := by unfold flags; positivity
  have hh := log_le_log hp (Nat.cast_le.mpr (flags_bound k))
  rw [Nat.cast_pow,log_pow] at hh
  push_cast at hh
  exact hh

theorem tilted_count (k : ℕ) (hY : 0 < Y) (h : 0 < θ) :
    (count k Y:ℝ) ≤ exp ((1+θ)*log Y + slope θ*(k+1)) := by
  have hp : 0 < (flags k:ℝ) := by unfold flags; positivity
  have hy : 0 < (Y:ℝ) := by positivity
  have hx : 1 ≤ (limit k Y:ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (by unfold limit; positivity : 0 < limit k Y))
  have hl := log_nonneg hx
  have ho := zero_lt_one.trans_le hx
  have hm : 0 < (slots k:ℝ) := by rw [slots_eq]; positivity
  have ht : 0 < exp 1 * (1 + log (limit k Y) / slots k) := by positivity
  apply (rankin k hY).trans
  rw [←log_le_iff_le_exp (by positivity),log_mul hp.ne' (by positivity),
    log_mul ho.ne' (by positivity),log_pow]
  apply le_trans (add_le_add (flag_log k) (add_le_add_right (log_tail h hl hm) _))
  rw [limit_eq, Nat.cast_mul, log_mul (by positivity) hy.ne', Nat.cast_pow, log_pow,
    slots_eq]
  push_cast
  linarith [tilt_arith h k (log Y)]


lemma square_root_bound {z : ℕ} {A : ℝ} (ha : 1 ≤ A) (hz : (z:ℝ) ≤ A) :
    ((z.sqrt:ℝ)+1)^2 ≤ 4*A := by
  have he : (z.sqrt:ℝ)*z.sqrt ≤ z := by exact_mod_cast Nat.sqrt_le z
  nlinarith [sq_nonneg ((z.sqrt:ℝ)-1)]

lemma bits_exp (n : ℕ) : (2:ℝ)^n = exp (n*log 2) := by
  rw [exp_nat_mul, exp_log (by norm_num)]

theorem joint_tilted {α : Type} {G : Finset Point} (I : Finset α) (g : α → Graph k)
    (hG : ∀ x ∈ G, Box (2^n) x) (hY : 0 < Y) (h : 0 < θ)
    {A : ℝ} (ha : 0 ≤ A) (hi : (#I:ℝ) ≤ exp A) :
    (#(I.biUnion fun i => (g i).cheap G Y):ℝ)^2 ≤
      exp (log 900 + (2*n)*log 2 + A + (1+θ)*log Y + slope θ*(k+1)) := by
  let L := (1+θ)*log Y + slope θ*(k+1)
  have hl : 0 ≤ L := by
    have := log_nonneg (show 1 ≤ (Y:ℝ) by exact_mod_cast hY)
    have := slope_pos h
    unfold L
    positivity
  have hu : ((#I * count k Y:ℕ):ℝ) ≤ exp (A + L) := by
    rw [Nat.cast_mul,exp_add]
    exact mul_le_mul hi (tilted_count k hY h) (by positivity) (exp_pos A).le
  have hs := square_root_bound (one_le_exp (add_nonneg ha hl)) hu
  have hb := (Nat.cast_le (α:=ℝ)).mpr (Graph.joint_family I g hG Y)
  push_cast at hb
  apply le_trans (pow_le_pow_left₀ (by positivity) hb 2)
  rw [mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  rw [show log 900 + 2*n*log 2 + A + (1+θ)*log Y + slope θ*(k+1) =
    log 900 + (n*log 2+n*log 2) + (A+L) by unfold L; ring]
  conv_rhs => rw [exp_add,exp_add,exp_log (by norm_num),exp_add,←bits_exp]
  apply le_of_eq
  ring

end ShortGCD.Counting
