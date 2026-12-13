module

public import ShortGCD.Counting.Portfolio

@[expose] public section

/-! # Exponential savings under a joint-price threshold
-/

noncomputable section

namespace ShortGCD.Counting

open Finset Real
open scoped Classical


open Filter

variable {θ c δ ε A D : ℝ} {n K Y : ℕ}

lemma two_log : 0 < log 2 := log_pos (by norm_num)

lemma factorial_log (h : K+2 ≤ n) :
    log ((K+2).factorial:ℝ) ≤ K*log n + 4*(K+1) := by
  have he := (Nat.cast_le (α:=ℝ)).mpr (Nat.factorial_le_pow (K+2))
  have hl := log_le_log (by positivity) he
  rw [Nat.cast_pow,log_pow] at hl
  have hh := log_le_log (by positivity) ((Nat.cast_le (α:=ℝ)).mpr h)
  have hk := log_le_self (Nat.cast_nonneg (α:=ℝ) (K+2))
  push_cast at hl hh hk
  linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) K),
    Nat.cast_nonneg (α:=ℝ) K]

lemma reduce_square {S : ℝ} (hs : 0 ≤ S) (h : 0 < θ) (hp : 0 ≤ ε)
    (he : c+2*δ+4*θ ≤ ε) (hY : 0 < Y) (hy : (Y:ℝ) ≤ (2:ℝ)^((2-ε)*n))
    (ha : A ≤ (c+2*θ)*n*log 2)
    (hb : S^2 ≤ exp (2*n*log 2 + (1+θ)*log Y + A)) :
    S ≤ (2:ℝ)^((2-δ)*n) := by
  have hu := log_le_log (by positivity) hy
  rw [rpow_def_of_pos (by norm_num),log_exp] at hu
  apply (sq_le_sq₀ hs (by positivity)).mp
  conv_rhs => rw [rpow_def_of_pos (by norm_num),sq,←exp_add]
  apply hb.trans
  rw [exp_le_exp]
  have h₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) two_log.le
  linarith [mul_le_mul_of_nonneg_right he h₀, mul_le_mul_of_nonneg_left hu h.le,
    mul_nonneg (mul_nonneg h.le hp) h₀]

lemma level_threshold (A : ℝ) (h : 0 < θ) (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℕ, K * logb 2 n ≤ c*n →
      log ((K+2).factorial:ℝ) + A*(K+1) ≤ (c+2*θ)*n*log 2 := by
  have hl : Tendsto (fun a : ℕ => log a) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun a : ℕ => (a:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop (2*c*log 2 + 1)),
    hl.eventually (eventually_ge_atTop ((A+4)*c/θ)),
    hh.eventually (eventually_ge_atTop ((A+4)/(θ*log 2))),eventually_ge_atTop 4]
    with n hn hg he hn'
  intro K hK
  rw [logb,←mul_div_assoc,div_le_iff₀ two_log] at hK
  have hi : K+2 ≤ n := by
    have hu : 2*(K:ℝ) ≤ n := by
      apply le_of_mul_le_mul_right _ (show 0 < log n by
        linarith [mul_nonneg hc two_log.le])
      linarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) n),
        Nat.cast_nonneg (α:=ℝ) n]
    have : 2*K ≤ n := by exact_mod_cast hu
    omega
  have hu : (A+4)*K ≤ θ*n*log 2 := by
    have hx := (div_le_iff₀ h).mp hg
    by_cases hh' : c = 0
    · have : K = 0 := by
        have hp : 0 < log n := by linarith [mul_nonneg hc two_log.le]
        rw [hh',zero_mul,zero_mul] at hK
        exact Nat.cast_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left hK hp)
          (Nat.cast_nonneg _))
      rw [this,Nat.cast_zero,mul_zero]
      exact mul_nonneg (by positivity) two_log.le
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hc (Ne.symm hh'))
    linarith [mul_le_mul_of_nonneg_left hK h.le,
      mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) K)]
  have ht := (div_le_iff₀ (mul_pos h two_log)).mp he
  linarith [factorial_log hi]

/-- The program and all choices of cuts and advice may depend on
the input. Only distinct compound expressions count toward K. -/
theorem compact_saving (hc : 0 ≤ c) (hd : 0 < δ) (he : c+2*δ < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ K Y : ℕ, K*logb 2 n ≤ c*n →
      0 < Y → (Y:ℝ) ≤ (2:ℝ)^((2-ε)*n) →
      ∀ G : Finset Point, (∀ x ∈ G, Box (2^n) x) →
        (#(compact G K Y):ℝ) ≤ (2:ℝ)^((2-δ)*n) := by
  let θ := (ε-c-2*δ)/4
  have h : 0 < θ := by unfold θ; linarith
  filter_upwards [level_threshold (shapeRate θ) h hc] with n hn
  intro K Y hK hY hy G hG
  apply reduce_square (by positivity) h (by linarith)
    (by unfold θ; linarith : c+2*δ+4*θ ≤ ε) hY hy (hn K hK)
  rw [←add_assoc]
  exact compact_tilted hG K hY h

theorem covered_saving (hc : 0 ≤ c) (hd : 0 < δ) (he : c+2*δ < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ K Y : ℕ, K*logb 2 n ≤ c*n →
      0 < Y → (Y:ℝ) ≤ (2:ℝ)^((2-ε)*n) →
      ∀ G : Finset Point, (∀ x ∈ G, Box (2^n) x) →
        (#(covered G K Y):ℝ) ≤ (2:ℝ)^((2-δ)*n) := by
  filter_upwards [compact_saving hc hd he] with n hn
  intro K Y hK hY hy G hG
  exact (Nat.cast_le.mpr (card_le_card (covered_subset G K Y))).trans (hn K Y hK hY hy G hG)

theorem exponential_saving (hD : 1 ≤ D) (hd : 0 < δ) (he : 2*δ < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ K Y : ℕ, (K:ℝ) ≤ c*n →
      0 < Y → (Y:ℝ) ≤ (2:ℝ)^((2-ε)*n) →
      ∀ G : Finset Point, (∀ x ∈ G, Box (2^n) x) →
        ∀ F : ∀ i, Finset (Graph i), (∀ i ≤ K, (#(F i):ℝ) ≤ D^(i+1)) →
          (#(upto (width:=id) G K Y F):ℝ) ≤ (2:ℝ)^((2-δ)*n) := by
  let θ := (ε-2*δ)/4
  let A := overhead θ + log D
  have h : 0 < θ := by unfold θ; linarith
  have ha : 0 < A := add_pos_of_pos_of_nonneg (overhead_pos h) (log_nonneg hD)
  have hc := mul_pos h two_log
  refine ⟨θ*log 2 / A,div_pos hc ha,?_⟩
  have hh : Tendsto (fun a : ℕ => (a:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (eventually_ge_atTop (A/(θ*log 2)))] with n hn
  intro K Y hK hY hy G hG F hF
  have hu : A*(K+1) ≤ (0+2*θ)*n*log 2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha] at hK
    linarith [(div_le_iff₀ hc).mp hn]
  exact reduce_square (by positivity) h (by linarith)
    (by unfold θ; linarith : 0+2*δ+4*θ ≤ ε) hY hy hu (exponential_tilted F hD hF hG hY h)

end ShortGCD.Counting
