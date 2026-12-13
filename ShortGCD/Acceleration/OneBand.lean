module

public import ShortGCD.Acceleration.Charge

@[expose] public section

/-! # Mass below one threshold

When no opening exists, the mass below k is bounded by that above
k times 1+3/l and a single endpoint allowance. The bound applies
to every contiguous subsegment.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic.Initialization
open scoped Classical

variable {S : ℕ → Prop} {e : ℕ → ℕ} {H a l k w g N : ℕ}


def degree (H : ℕ) := 3*strength H+7

def slack (H k l : ℕ) := k^2*l^degree H

structure Scale (H k l : ℕ) : Prop where
  large : 1024 ≤ l
  opening : H+2 ≤ l
  size : sparseSize H ≤ l
  lower : 2^l ≤ k
  upper : k*(2*l)^(degree H+2) ≤ 2^(2*l)

theorem allowance_bound (hl : 1024 ≤ l) (hk : l ≤ k) (hs : sparseSize H ≤ l)
    (he : a = k*l^strength H*l^2) :
    fee H a l (2*l) + 2*(a*l^strength H) + 2*k ≤ slack H k l := by
  have hp : 0 < l := by omega
  have h₀ : k ≤ a := ((budget_le hp k (strength H)).trans (budget_le hp _ 2)).trans he.ge
  have h₁ := budget_le hp a (strength H)
  have h₂ : 4*(a*l^strength H+4) ≤ 8*(a*l^strength H) := by omega
  let C := a*l^2*(a*l^strength H)
  have h₃ : fee H a l (2*l) ≤ 48*C := by
    have ht := Nat.mul_le_mul (Nat.mul_le_mul (show a+1 ≤ 2*a by omega)
      (Nat.mul_le_mul hs (show 2*l+1 ≤ 3*l by omega))) h₂
    refine ht.trans ?_
    unfold C
    exact le_of_eq (by ring)
  have h₄ : a*l^strength H ≤ C :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by positivity))
  have hx : slack H k l = C*l := by
    unfold C slack degree
    rw [he, pow_add l, pow_mul l]
    ring
  have := Nat.mul_le_mul_left C hl
  rw [hx]
  omega

namespace Scale

variable (q : Scale H k l)
include q

theorem lpos : 0 < l := by have := q.large; omega
theorem index : l ≤ k := (Nat.lt_two_pow_self).le.trans q.lower

theorem cap : k*l^strength H*l^2*l^strength H ≤ 2^(2*l) := by
  rw [mul_assoc k,← pow_add,mul_assoc,← pow_add]
  refine le_trans ?_ q.upper
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left (show l ≤ 2*l by omega) _).trans
    (Nat.pow_le_pow_right (by have := q.lpos; omega) (by unfold degree; omega))

theorem slack_pos : 0 < slack H k l := by
  have := q.lpos
  have : 0 < k := q.lpos.trans_le q.index
  unfold slack
  positivity

end Scale


/-- A single step only needs the cap on the sample width. This permits a
change of scale when transferring to real logarithms. -/
theorem Sample.threshold (s : Sample S e N w g)
    (hd : 1024 ≤ l) (h₀ : H+2 ≤ l) (hs : sparseSize H ≤ l) (hi : l ≤ k)
    (hcap : k*l^strength H*l^2*l^strength H ≤ 2^(2*l))
    (hno : ¬Success S H w g) :
    l*low k e N ≤ (l+3)*high k e N + l*slack H k l := by
  let b := k*l^strength H
  let a := b*l^2
  let L := a*l^strength H
  let P := l*fee H a l (2*l) + (l+1)*high k e N + l*k
  have hl : 0 < l := by omega
  have hH := h₀.trans hi
  have hb : k ≤ b := budget_le hl k _
  have ha : k ≤ a := hb.trans (budget_le hl b 2)
  have hL : b ≤ L := Nat.mul_le_mul_right _ ha
  have hp : ∀ h, Pivot e N h k l → L ≤ left e h 0 → L ≤ right e h N →
      l*low k e h ≤ P := by
    intro h f hl hr
    have hh : 0 < h := by
      by_contra! he
      rw [show h = 0 by omega,left,Nat.sub_self] at hl
      omega
    have hn : h < N := by
      by_contra! he
      rw [le_antisymm f.loc he,right,Nat.sub_self] at hr
      omega
    obtain ⟨F,hF⟩ := s.cover f ha hH hl hr hno hcap
    have hm : ∀ j < h, e h ≤ 2^b*(e h-remAt e h (j+1)) := by
      intro j hj
      by_cases ht : j+1 < h
      · exact s.margin f hH (hL.trans hl) (hL.trans hr) hno ht
      rw [remAt,show j+1=h by omega,Nat.mod_self,Nat.sub_zero]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    exact covered f hh hn hb hm hF
  have h₁ := from_pivots s.seg hd hi hp
  have h₂ : fee H a l (2*l)+2*L+2*k ≤ slack H k l :=
    allowance_bound hd hi hs rfl
  have h₃ := Nat.mul_le_mul_left l h₂
  unfold P at h₁
  rw [Nat.mul_add l (2*L),Nat.add_mul l 1,one_mul] at h₁
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm l 2 k] at h₃
  rw [Nat.add_mul]
  omega

theorem Sample.one_band (s : Sample S e N w g) (q : Scale H k l)
    (hno : ¬Success S H w g) :
    l*low k e N ≤ (l+3)*high k e N + l*slack H k l :=
  s.threshold q.large q.opening q.size q.index q.cap hno

end ShortGCD.Acceleration
