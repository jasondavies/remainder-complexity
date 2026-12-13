module

public import Mathlib

@[expose] public section

/-! # A rational approximation with bounded denominator -/

noncomputable section

namespace ShortGCD.Packed

open Finset

variable {v w L p q : ℕ}

structure Close (L v w p q : ℕ) : Prop where
  pos : 0 < q
  top : p ≤ q
  bound : q ≤ L
  above : L*(q*v) ≤ L*(p*w) + w
  below : L*(p*w) ≤ L*(q*v) + w

lemma Close.primitive (h : Close L v w p q) :
    ∃ a b, a.Coprime b ∧ Close L v w a b := by
  let g := p.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right p h.pos
  have gp : g*(p/g) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have gq : g*(q/g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine ⟨p/g,q/g,Nat.coprime_div_gcd_div_gcd hg,
    Nat.div_pos (Nat.le_of_dvd h.pos (Nat.gcd_dvd_right ..)) hg,
    Nat.div_le_div_right h.top, (Nat.div_le_self ..).trans h.bound,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hg
    simp only [mul_add,mul_left_comm g L,← mul_assoc,gp,gq]
    nlinarith [h.above, Nat.mul_le_mul_left (L*v) gq.le, Nat.mul_le_mul_left (L*w) gp.ge]
  · apply Nat.le_of_mul_le_mul_left _ hg
    simp only [mul_add,mul_left_comm g L,← mul_assoc,gp,gq]
    nlinarith [h.below, Nat.mul_le_mul_left (L*w) gp.le, Nat.mul_le_mul_left (L*v) gq.ge]

theorem dirichlet (hv : v < w) (hl : 0 < L) :
    ∃ p q, p.Coprime q ∧ Close L v w p q := by
  have hw := Nat.zero_lt_of_lt hv
  obtain ⟨a,b,hb,hb',he⟩ := Real.exists_int_int_abs_mul_sub_le ((v:ℝ)/w) hl
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hr := abs_lt.mp (he.trans_lt ((div_lt_one (by positivity)).mpr (by linarith)))
  have hq : (0:ℝ) < b := by exact_mod_cast hb
  have hlo : (0:ℤ) ≤ a := by
    by_contra! h
    have ha : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    linarith [mul_nonneg hq.le (by positivity : 0 ≤ (v:ℝ)/w)]
  have hhi : a ≤ b := by
    by_contra! h
    have ha : (b:ℝ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
    linarith [mul_le_of_le_one_right hq.le (show (v:ℝ)/w ≤ 1 from (div_le_one hw').mpr (by exact_mod_cast hv.le))]
  have hle := (le_div_iff₀ (by positivity)).mp he
  have hmul := mul_le_mul_of_nonneg_right hle hw'.le
  rw [mul_right_comm, ← abs_of_pos hw', ← abs_mul, sub_mul, mul_assoc,abs_of_pos hw',
    div_mul_cancel₀ _ hw'.ne',one_mul] at hmul
  have hu := (mul_le_mul_of_nonneg_left (show (L:ℝ) ≤ L+1 by linarith)
    (abs_nonneg _)).trans hmul
  have hd : |(L:ℝ)*(b*v-a*w)| ≤ w := by
    rwa [abs_mul, abs_of_pos hl',mul_comm]
  rw [mul_sub] at hd
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  apply Close.primitive (p:=a.toNat) (q:=b.toNat)
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · have ho : (L:ℝ)*(b.toNat*(v:ℝ)) ≤ L*(a.toNat*(w:ℝ)) + w := by
      rw [← Int.cast_natCast b.toNat,Int.toNat_of_nonneg hb.le,← Int.cast_natCast a.toNat,Int.toNat_of_nonneg hlo]
      linarith
    exact_mod_cast ho
  · have ho : (L:ℝ)*(a.toNat*(w:ℝ)) ≤ L*(b.toNat*(v:ℝ)) + w := by
      rw [← Int.cast_natCast a.toNat,Int.toNat_of_nonneg hlo,← Int.cast_natCast b.toNat,Int.toNat_of_nonneg hb.le]
      linarith
    exact_mod_cast ho

end ShortGCD.Packed
