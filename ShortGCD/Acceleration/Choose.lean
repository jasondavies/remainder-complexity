module

public import ShortGCD.Acceleration.Candidate
public import ShortGCD.Acceleration.Pivot

@[expose] public section

/-! # Finding three test operands and using one of them

The growth bound at a cut controls the loss of precision at both
scales of the approximation argument.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {k l i j n h N a b C K R M X : ℕ}


def mag (a l i : ℕ) := 2^(a*l^i)

theorem mag_base (a l : ℕ) : mag a l 0 = 2^a := by simp [mag]

theorem mag_pos (a l i : ℕ) : 0 < mag a l i := by unfold mag; positivity

theorem mag_mono (a : ℕ) (hl : 0 < l) (h : i ≤ j) : mag a l i ≤ mag a l j :=
  exp_le (budget_mono hl h)

theorem mag_big (ha : 0 < a) (hl : 0 < l) (i : ℕ) : 2 ≤ mag a l i :=
  exp_le (a:=1) (Nat.mul_pos ha (by positivity))

theorem mag_power (a : ℕ) (hl : 1024 ≤ l) (h : i < j) (hn : n ≤ 1024) :
    mag a l i ^ n ≤ mag a l j := by
  unfold mag
  rw [← pow_mul,mul_comm _ n]
  exact exp_le ((Nat.mul_le_mul_right _ hn).trans (increase hl h))

namespace Pivot

variable (p : Pivot e N h k l)
include p

theorem reliable (ha : k ≤ a) (hR : a*l^6 ≤ right e h N)
    (hK : K*K ≤ 2^a) (hc : C ≤ e h) (hi : i < j) (hj : j ≤ h) (hu : j ≤ i+2) :
    ReliableAt C K (2^(a*l^6)) (e i) (e j) := by
  obtain ⟨s,hs,hs',hh,hz⟩ := p.ahead ha hR
  have aux : ∀ n < h, ReliableAt C K (2^(a*l^6)) (e n) (e (n+1)) := by
    intro n hn x y hx _ hy
    have ht := (Nat.mul_le_mul_right (e s) (hy.trans hK)).trans_lt
      (hh.trans_le (p.seg.mono hn.le p.loc))
    exact (separate p.seg (i:=n) (j:=s) (by omega) hs' (a:=x) (by omega) ht).scale
      (hc.trans hz)
  by_cases hn : j = i+1
  · rw [hn]; exact aux i (by omega)
  have hi' : i+2 ≤ N := by have := p.loc; omega
  rw [show j = i+2 by omega]
  intro x y hx hy hb
  let q := digit e i
  have hp : 0 < q := digit_pos p.seg (by omega)
  have he : x*e i = x*q*e (i+1)+x*e (i+2) := by
    rw [equation p.seg hi']
    dsimp [q]
    ring
  rw [he,mul_add]
  by_cases hxy : y ≤ x
  · have hh' : C ≤ 2^(a*l^6) * (x*q*e (i+1)) := hc.trans
      ((p.seg.mono (by omega) p.loc).trans
        ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hx hp)).trans
        (Nat.le_mul_of_pos_left _ (by positivity))))
    have := Nat.mul_le_mul_left (2^(a*l^6)) (Nat.mul_le_mul_right (e (i+2)) hxy)
    right
    omega
  · have ht := aux (i+1) (by omega) (x*q) (y-x) (by positivity) (by omega) (by omega)
    rw [show i+1+1 = i+2 by omega] at ht
    have hv : y*e (i+2) = (y-x)*e (i+2) + x*e (i+2) := by
      rw [← add_mul,Nat.sub_add_cancel (by omega)]
    rw [hv,mul_add]
    unfold Apart at *
    omega

theorem checks (ha : k ≤ a) (hc : C ≤ e h) (hR : a*l^26 ≤ right e h N)
    (hi : i < j) (hj : j ≤ h) (hu : j ≤ i+2) :
    Checks C (mag a l 8) (mag a l 15) (mag a l 16) (mag a l 23) (e i) (e j) := by
  constructor
  · have h₁ : mag a l 8*mag a l 8 ≤ 2^(a*l^9) := by
      rw [← sq]
      exact mag_power _ p.large (by decide) (by decide)
    have h₂ : a*l^9*l^6 ≤ right e h N := by
      rw [mul_assoc,← pow_add]
      exact (budget_mono p.lpos (by decide : 9+6 ≤ 26)).trans hR
    have ht := p.reliable (ha.trans (budget_le p.lpos _ _)) h₂ h₁ hc hi hj hu
    rw [mul_assoc,← pow_add] at ht
    exact ht
  · have h₁ : (mag a l 16)^4 * (mag a l 16)^4 ≤ 2^(a*l^17) := by
      rw [← pow_add]
      exact mag_power _ p.large (by decide) (by decide)
    have h₂ : a*l^17*l^6 ≤ right e h N := by
      rw [mul_assoc,← pow_add]
      exact (budget_mono p.lpos (by decide : 17+6 ≤ 26)).trans hR
    have ht := p.reliable (ha.trans (budget_le p.lpos _ _)) h₂ h₁ hc hi hj hu
    rw [mul_assoc,← pow_add] at ht
    exact ht


theorem choose (ha : k ≤ a) (hc : C ≤ e h) (hc' : e h ≤ 2^a*C)
    (hL : a*l^26 ≤ left e h 0) (hR : a*l^26 ≤ right e h N) :
    ∃ j M X, j < h ∧ mag a l 1 ≤ M ∧ Move C (e j) (mag a l 24) M X ∧
      e j ≤ mag a l 8 * e h := by
  have hp : 0 < C := Nat.pos_of_mul_pos_left ((p.seg.pos _ p.loc).trans_le hc')
  have h₁ := p.apos ha
  have h₂ := p.lpos
  have h₃ := p.large
  have hb : a*l^1*l^8 ≤ left e h 0 := by
    rw [mul_assoc,← pow_add]
    exact (budget_mono h₂ (by decide : 1+8 ≤ 26)).trans hL
  obtain ⟨i,hi,hl,hu⟩ := p.behind (ha.trans (budget_le h₂ _ _)) hb
  have hv : mag a l 1*e h < e (i+2) :=
    lg_lower (p.seg.pos _ p.loc) (by unfold left at hl; omega)
  have hg : e i ≤ mag a l 8*C := by
    have he := lg_mono hc'
    rw [lg_shift _ hp] at he
    have := budget_le h₂ a 7
    have := increase (a:=a) h₃ (show 7 < 8 by decide)
    rw [mul_assoc,← pow_add,show 1+6 = 7 by decide] at hu
    unfold left at hu
    exact (lg_upper hp (t:=a*l^8) (by omega)).le
  have ht : 2*mag a l 8*mag a l 15 ≤ mag a l 16 := by
    refine le_trans ?_ (mag_power a h₃ (show 15 < 16 by decide) (show 3 ≤ 1024 by decide))
    rw [pow_succ,sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (mag_big h₁ h₂ _) (mag_mono a h₂ (by decide)))
  have ht' : 2*mag a l 16^4*mag a l 23 ≤ mag a l 24 := by
    refine le_trans ?_ (mag_power a h₃ (show 23 < 24 by decide) (show 6 ≤ 1024 by decide))
    rw [pow_succ _ 5,pow_succ' _ 4]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (mag_big h₁ h₂ _)
      (Nat.pow_le_pow_left (mag_mono a h₂ (by decide)) _))
  have hs := suitable_one (mag_pos ..) (mag_pos ..) ht ht'
    (p.checks ha hc hR (i:=i) (j:=i+1) (by omega) (by omega) (by omega))
    (p.checks ha hc hR (j:=i+2) (by omega) (by omega) (by omega))
    (p.checks ha hc hR (by omega) (by omega) (by omega))
  obtain ⟨j,hj,hj',hh⟩ :
      ∃ j, i ≤ j ∧ j ≤ i+2 ∧ Suitable C (mag a l 8) (mag a l 16) (mag a l 24) (e j) := by
    rcases hs with hx|hx|hx
    · exact ⟨_,le_rfl,by omega,hx⟩
    · exact ⟨i+1,by omega,by omega,hx⟩
    · exact ⟨_,by omega,le_rfl,hx⟩
  have hm : mag a l 1*C ≤ e j := (Nat.mul_le_mul_left _ hc).trans
    (hv.le.trans (p.seg.mono hj' (hi.le.trans p.loc)))
  have hm' : e j ≤ mag a l 8*C :=
    (p.seg.mono hj (hj'.trans (hi.le.trans p.loc))).trans hg
  obtain ⟨M,X,hm'',hX⟩ := hh.move (mag_big h₁ h₂ _)
    (mag_mono a h₂ (by decide)) (mag_mono a h₂ (by decide)) hp (mag_pos ..) hm hm'
  exact ⟨j,M,X,by omega,hm'',hX,hm'.trans (Nat.mul_le_mul_left _ hc)⟩

end Pivot

end ShortGCD.Acceleration
