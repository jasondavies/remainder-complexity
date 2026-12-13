module

public import ShortGCD.Pivot.Shears

@[expose] public section

/-! # Finishing with ordinary divisions
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

variable {S : Finset ℕ} {J x y h n d k : ℕ}

lemma division (hc : x.Coprime y) (hy : 1 < y) :
    0 < x % y ∧ x % y < y ∧ y.Coprime (x%y) := by
  have he : y.Coprime (x%y) := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec]
    exact hc.symm
  exact ⟨Nat.pos_of_ne_zero (by intro h; simp [h] at he; omega),
    Nat.mod_lt _ (by omega),he⟩

lemma finish (hc : x.Coprime y) (hx : y < x) (hy : 0 < y) (hs : y ≤ 2^h) :
    Solves S J (2*h) (x,y) := by
  induction h generalizing x y with
  | zero =>
    rw [pow_zero] at hs
    obtain rfl : y = 1 := by omega
    exact .done hx
  | succ h ih =>
    rcases (show 1 ≤ y from hy).eq_or_lt with he|hu
    · subst y
      exact .done hx
    obtain ⟨hr,hr',hg⟩ := division hc hu
    rw [mul_add,mul_one]
    apply Solves.step (Move.euclid hx hy hr)
    rcases (show 1 ≤ x%y from hr).eq_or_lt with he|hu'
    · rw [← he]
      exact .done hu
    obtain ⟨hs₁,hs₂,hb⟩ := division hg hu'
    refine Solves.step (Move.euclid hr' hr hs₁) (ih hb hs₂ hs₁ ?_)
    have ht := Nat.div_add_mod y (x%y)
    have hd := Nat.le_mul_of_pos_right (x%y) (Nat.div_pos hr'.le hr)
    rw [pow_succ] at hs
    omega

/-- The first coordinate is unrestricted even when the second is
the only coordinate with a length limit. -/
def Contracts (S : Finset ℕ) (J n h d : ℕ) := ∀ x y : ℕ, x.Coprime y → y < x →
  2^h < y → y ≤ 2^n → ∃ w z : ℕ, Move S J (x,y) (w,z) ∧
    w.Coprime z ∧ z < w ∧ 0 < z ∧ 2^d*z ≤ y

theorem Contracts.solve (H : Contracts S J n h d)
    (hc : x.Coprime y) (hx : y < x) (hy : 0 < y) (hs : y ≤ 2^n) (hk : y ≤ 2^(k*d)) :
    Solves S J (2*h+k) (x,y) := by
  induction k generalizing x y with
  | zero =>
    rw [zero_mul,pow_zero] at hk
    have he : y = 1 := by omega
    subst y
    exact .done hx
  | succ k ih =>
    rcases le_or_gt y (2^h) with hy'|hy'
    · exact (finish hc hx hy hy').weaken (Nat.le_add_right ..)
    obtain ⟨w,z,Hw,hg,hl,hp,hm⟩ := H x y hc hx hy' hs
    have hv : z ≤ y := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^d)).trans hm
    refine .step Hw (ih hg hl hp (hv.trans hs) ?_)
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^d)
    rw [Nat.succ_mul,add_comm,pow_add] at hk
    exact hm.trans hk

end ShortGCD.Pivot
