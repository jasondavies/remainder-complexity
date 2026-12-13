module

public import ShortGCD.Deterministic.Growth

@[expose] public section

/-! # Iterated logarithms and explicit rates

The base-two iterated logarithm counts the number of logarithms
required to bring a positive argument down to at most one.
Its integer characterization avoids rounding at tower thresholds.
-/

noncomputable section

namespace ShortGCD.Deterministic

lemma tower_reaches (n : ℕ) : ∃ k, n ≤ tower k :=
  ⟨n,(tower.large n).le⟩

def logStar (n : ℕ) := Nat.find (tower_reaches n)

variable {k n m j t d u L : ℕ}

lemma logStar_le : logStar n ≤ k ↔ n ≤ tower k := by
  exact ⟨fun h => (Nat.find_spec (tower_reaches n)).trans (tower.mono h),
    fun h => Nat.find_min' (tower_reaches n) h⟩

lemma logStar_mono : Monotone logStar :=
  fun _ _ h => logStar_le.mpr (h.trans (logStar_le.mp le_rfl))

lemma logStar_tower (k : ℕ) : logStar (tower k) = k := by
  apply Nat.le_antisymm (logStar_le.mpr le_rfl)
  exact tower.strict.le_iff_le.mp (logStar_le.mp le_rfl)

lemma logStar_exp (hn : 0 < n) : logStar (2^n) = logStar n + 1 := by
  have hl : 1 ≤ logStar (2^n) := by
    by_contra! hf
    have h₁ := logStar_le.mp (show logStar (2^n) ≤ 0 by omega)
    have h₂ : 1 < 2^n := one_lt_pow₀ (by decide) hn.ne'
    exact h₂.not_ge h₁
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
  have hu (k : ℕ) : j ≤ k ↔ logStar n ≤ k := by
    rw [← Nat.succ_le_succ_iff,← hj,logStar_le,logStar_le,tower]
    exact pow_le_pow_iff_right₀ (by decide)
  rw [hj,Nat.le_antisymm ((hu _).mpr le_rfl) ((hu _).mp le_rfl)]

def bitLength (n : ℕ) := Nat.log 2 n + 1

lemma bitLength_pos (n : ℕ) : 0 < bitLength n := Nat.succ_pos _

lemma bitLength_bound (h : 2^t ≤ d) (hd : d ≤ u) : t ≤ bitLength u :=
  (Nat.le_log_of_pow_le (by decide) (h.trans hd)).trans (Nat.le_succ _)

private lemma overhead (hk : 0 < k) (hj : 0 < j)
    (h : (2*k+4)*j ≤ logStar L) : 2^j * tower (k*(j+1)) < L := by
  have h₀ : 2^j ≤ tower (j+1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (tower.large j).le
  have h₁ := h₀.trans (tower.mono (Nat.le_mul_of_pos_left (j+1) hk))
  have h₂ : k*(j+1) + 3 < logStar L := by
    rw [add_mul,mul_assoc] at h
    rw [Nat.mul_succ]
    have := Nat.le_mul_of_pos_right k hj
    omega
  exact (tower.mul h₁ le_rfl).trans_lt (lt_of_not_ge fun hl => h₂.not_ge (logStar_le.mpr hl))

/-- The shifted time bounds at all speeds imply an unshifted, uniform
estimate in the bit length of any majorant of the reduced input. -/
theorem iterated_rate (hk : 0 < k)
    (h : ∀ j : ℕ, 2^(2^j * (t - tower (k*(j+1)))) ≤ d) (hd : d ≤ u) :
    2^(logStar (bitLength u) / (2*k+4)) * t ≤ (tower k + 1) * bitLength u := by
  let L := bitLength u
  let j := logStar L / (2*k+4)
  have h₁ : 2^j * (t - tower (k*(j+1))) ≤ L := bitLength_bound (h j) hd
  rw [Nat.mul_sub] at h₁
  have h₂ : 2^j * tower (k*(j+1)) ≤ tower k * L := by
    by_cases hj : j = 0
    · rw [hj,pow_zero,Nat.zero_add,Nat.mul_one,one_mul]
      exact Nat.le_mul_of_pos_right _ (bitLength_pos _)
    · exact (overhead hk (Nat.pos_of_ne_zero hj) (Nat.mul_div_le _ _)).le.trans
        (Nat.le_mul_of_pos_left _ (tower.pos _))
  change 2^j*t ≤ (tower k+1)*L
  rw [add_mul,one_mul]
  omega

end ShortGCD.Deterministic
