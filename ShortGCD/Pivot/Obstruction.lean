module

public import ShortGCD.Pivot.Bound
public import ShortGCD.Packed.Pairs

@[expose] public section

/-! # Polynomial budgets and a worst-case lower bound
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

open Deterministic Packed.Graph

variable {n k J C r : ℕ} {R : Rules} {V : Finset State}

def solved (R : Rules) (n k : ℕ) :=
  (pairs n).filter fun p => R.Hits k p

theorem polynomial (hC : 0 < C) (B : R.Fits (n^C))
    (hk : 4096 * (k+1) * (C*bitLength n)^2 ≤ n * bitLength (bitLength n))
    (hr : 16 * r * (C*bitLength n) ≤ n * bitLength (bitLength n)) :
    2^r * #(solved R n k) ≤ 2^(2*n) := by
  have hn := bitLength_pos n
  have hl : n^C ≤ 2^(C*bitLength n) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _
  have hb : bitLength (bitLength n) ≤ bitLength (C*bitLength n) :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.le_mul_of_pos_left _ hC))
  have ha := Nat.mul_le_mul_left n hb
  apply saving (by positivity) hl B _ (hk.trans ha) (hr.trans ha)
  intro p hp
  obtain ⟨hh,h₁⟩ := mem_filter.mp hp
  exact ⟨(mem_pairs.mp hh).2.2.1.le,h₁⟩

/-- Upper bounds on the stretch, the label count at each endpoint and
the bit length of every multiplier are the only size restrictions. -/
theorem some_hard (hC : 0 < C) (hn : 4 ≤ n) (B : R.Fits (n^C))
    (hk : 4096 * (k+1) * (C*bitLength n)^2 ≤ n * bitLength (bitLength n)) :
    ∃ p ∈ pairs n, ¬ R.Hits k p := by
  have hl := bitLength_pos n
  have hp : 1 ≤ C*bitLength n := Nat.mul_pos hC hl
  have he : 16 * 11 * (C*bitLength n) ≤ n * bitLength (bitLength n) := by
    apply le_trans _ hk
    calc
      _ ≤ 4096*(k+1)*(C*bitLength n) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 2 by decide))
  have hh := polynomial hC B hk he
  by_contra! ha
  have hx : solved R n k = pairs n := filter_true_of_mem ha
  rw [hx] at hh
  have := pairs_many hn
  have := (show 0 < 2^(2*n) by positivity)
  norm_num at hh
  omega

theorem necessary (hC : 0 < C) (hn : 4 ≤ n) (B : R.Fits (n^C))
    (h : ∀ p ∈ pairs n, R.Hits k p) :
    n * bitLength (bitLength n) < 4096 * (k+1) * (C*bitLength n)^2 := by
  by_contra! he
  obtain ⟨p,hp,hm⟩ := some_hard hC hn B he
  exact hm (h p hp)

end ShortGCD.Pivot
