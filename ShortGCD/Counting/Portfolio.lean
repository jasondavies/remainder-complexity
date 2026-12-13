module

public import ShortGCD.Counting.Selection
public import ShortGCD.Counting.Tilt

@[expose] public section

/-! # Counting arbitrary families and all expression supports
-/

noncomputable section

namespace ShortGCD.Counting

open Finset Real
open scoped Classical

variable {width : ℕ → ℕ} {G : Finset Point} {n Y K k : ℕ} {θ A D : ℝ}

def overhead (θ : ℝ) := log 900 + 2 + 4*slope θ

lemma overhead_pos (h : 0 < θ) : 0 < overhead θ := by
  have := log_pos (by norm_num : (1:ℝ) < 900)
  have := slope_pos h
  unfold overhead
  positivity

lemma max_level (F : ∀ i, Finset (Graph (width i))) (G : Finset Point) (K Y : ℕ) :
    ∃ i ≤ K, #(upto G K Y F) ≤ (K+1)* #(batch G Y (F i)) := by
  obtain ⟨i,hi,hm⟩ := exists_max_image (range (K+1)) (fun i => #(batch G Y (F i)))
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),card_biUnion_le.trans ?_⟩
  simpa using sum_le_sum (s:=range (K+1)) hm

theorem upto_tilted (F : ∀ i, Finset (Graph (width i))) (hw : ∀ i, width i ≤ 4*i)
    (hG : ∀ x ∈ G, Box (2^n) x) (hY : 0 < Y) (h : 0 < θ)
    (ha : 0 ≤ A) (hi : ∀ i ≤ K, (#(F i):ℝ) ≤ exp A) :
    (#(upto G K Y F):ℝ)^2 ≤ exp (2*n*log 2 + (1+θ)*log Y + A + overhead θ*(K+1)) := by
  obtain ⟨i,hk,he⟩ := max_level F G K Y
  have ht := joint_tilted (F i) id hG hY h ha (hi i hk)
  change (#(batch G Y (F i)):ℝ)^2 ≤ _ at ht
  have hl : ((K:ℝ)+1)^2 ≤ exp (2*((K:ℝ)+1)) := by
    rw [←log_le_iff_le_exp (by positivity),log_pow]
    norm_num
    linarith [log_le_self (by positivity : 0 ≤ (K:ℝ)+1)]
  have hh : (#(upto G K Y F):ℝ) ≤ (K+1:ℝ)* #(batch G Y (F i)) := by exact_mod_cast he
  apply le_trans (pow_le_pow_left₀ (by positivity) hh 2)
  rw [mul_pow]
  apply le_trans (mul_le_mul hl ht (sq_nonneg _) (exp_pos _).le)
  rw [←exp_add,exp_le_exp,overhead]
  have hu : (width i:ℝ) + 1 ≤ 4*((K:ℝ)+1) := by
    have : width i ≤ 4*K := (hw i).trans (Nat.mul_le_mul_left _ hk)
    exact_mod_cast (by omega : width i+1 ≤ 4*(K+1))
  linarith [mul_le_mul_of_nonneg_left hu (slope_pos h).le,
    mul_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 900)) (Nat.cast_nonneg (α:=ℝ) K)]

def shapeRate (θ : ℝ) := overhead θ + 2*log 18

lemma shapeRate_pos (h : 0 < θ) : 0 < shapeRate θ := by
  have := log_pos (by norm_num : (1:ℝ) < 18)
  have := overhead_pos h
  unfold shapeRate
  positivity

lemma table_exp (hi : k ≤ K) :
    (#(tables k):ℝ) ≤ exp (log ((K+2).factorial:ℝ) + 2*log 18*(K+1)) := by
  have hh : #(tables k) ≤ 18^(K+2) * (K+2).factorial := by
    apply (tables_count k).trans
    gcongr
  have h₁ := (Nat.cast_le (α:=ℝ)).mpr hh
  push_cast at h₁
  apply h₁.trans
  rw [exp_add,exp_log (by positivity),mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←log_le_iff_le_exp (by positivity),log_pow,Nat.cast_add]
  push_cast
  linarith [mul_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 18)) (Nat.cast_nonneg (α:=ℝ) K)]

theorem compact_tilted (hG : ∀ x ∈ G, Box (2^n) x) (K : ℕ)
    (hY : 0 < Y) (h : 0 < θ) :
    (#(compact G K Y):ℝ)^2 ≤ exp (2*n*log 2 + (1+θ)*log Y +
      log ((K+2).factorial:ℝ) + shapeRate θ*(K+1)) := by
  apply (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr
    (card_le_card (compact_subset hG K Y))) 2).trans
  have ha : 0 ≤ log ((K+2).factorial:ℝ) + 2*log 18*((K:ℝ)+1) :=
    add_nonneg (log_nonneg (by exact_mod_cast Nat.factorial_pos _))
      (mul_nonneg (mul_nonneg (by norm_num) (log_nonneg (by norm_num))) (by positivity))
  apply (upto_tilted (width:=fun i => 4*i) tables (fun _ => le_rfl)
    hG hY h ha (fun _ hi => table_exp hi)).trans_eq
  congr 1
  unfold shapeRate
  ring

theorem exponential_tilted (F : ∀ i, Finset (Graph i)) (hD : 1 ≤ D)
    (hF : ∀ i ≤ K, (#(F i):ℝ) ≤ D^(i+1))
    (hG : ∀ x ∈ G, Box (2^n) x) (hY : 0 < Y) (h : 0 < θ) :
    (#(upto (width:=id) G K Y F):ℝ)^2 ≤
      exp (2*n*log 2 + (1+θ)*log Y + (overhead θ + log D)*(K+1)) := by
  have ha := mul_nonneg (log_nonneg hD) (by positivity : 0 ≤ (K:ℝ)+1)
  have hi (i : ℕ) (h' : i ≤ K) : (#(F i):ℝ) ≤ exp (log D*((K:ℝ)+1)) := by
    rw [mul_comm,←Nat.cast_succ,exp_nat_mul,exp_log (zero_lt_one.trans_le hD)]
    exact (hF i h').trans (pow_le_pow_right₀ hD (Nat.succ_le_succ h'))
  apply (upto_tilted (width:=id) F (fun i => by simp only [id]; omega) hG hY h ha hi).trans_eq
  congr 1
  ring

end ShortGCD.Counting
