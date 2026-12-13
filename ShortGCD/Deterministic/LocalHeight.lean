module

public import ShortGCD.Deterministic.Vicinity

@[expose] public section

/-! # Separation for three consecutive candidates

The center is compared with the first Euclidean value below a
specified scale. Only the last two digits before the separation
estimate need upper bounds.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open scoped Classical

variable {v : ℕ → ℕ} {k C i j g D u a b r x y t : ℕ}

def Reliable (C T A B : ℕ) : Prop :=
  ∀ u ≤ 24, ∀ a b, 0 < a → 0 < b → b ≤ T^u →
    Apart C (T^(u+2)*(a*A)) (T^(u+2)*(b*B))

lemma Apart.scale (h : Apart r x y) (hc : C ≤ t*r) :
    Apart C (t*x) (t*y) := by
  rcases h with h|h
  · left
    have := Nat.mul_le_mul_left t h
    rw [mul_add] at this
    omega
  · right
    have := Nat.mul_le_mul_left t h
    rw [mul_add] at this
    omega

namespace Vicinity

variable (H : Vicinity v k C i g D)
include H

local notation "T" => (2^D : ℕ)

lemma first_below (hu : u ≤ 24) : ∃ l, i+2 < l ∧ l < width k ∧
    T^u * v l < C ∧ C ≤ T^(u+2) * v (l+1) := by
  let j := i+3+2*(D*u)
  have hj : j < width k := by
    have h₁ := budget_width H.large
    have h₂ := budget_reach H.large
    have h₃ := Nat.mul_le_mul H.bound hu
    have h₄ := H.loc
    have h₅ := reach_pos k
    unfold j
    omega
  have ht : T^u * v j < C := by
    rw [← pow_mul]
    exact (decay H.seg (i:=i+3) (by dsimp [j]; omega) (by omega)).trans_lt H.low
  have he : ∃ l, T^u*v l < C := ⟨j,ht⟩
  let l := Nat.find he
  have hl : T^u*v l < C := Nat.find_spec he
  have hl' : l < width k := (Nat.find_min' he ht).trans_lt hj
  have hi : i+2 < l := by
    by_contra! hf
    have hv := H.seg.mono hf (by have := H.index; omega : i+2 ≤ width k+1)
    exact hl.not_ge (H.high.trans (hv.trans (Nat.le_mul_of_pos_left _ (by positivity))))
  have h₀ : C ≤ T^u * v (l-1) := le_of_not_gt (Nat.find_min he (show l-1 < l by omega))
  have h₁ : v i ≤ T^(3+u) * v (l-1) := by
    rw [pow_add,mul_assoc]
    exact H.comparable.le.trans (Nat.mul_le_mul_left _ h₀)
  have h₂ := H.near_ratio (show i ≤ l-1 by omega) (by omega)
    (h₁.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (by omega))))
  rw [Nat.sub_add_cancel (by omega)] at h₂
  have h₃ : v i ≤ T^(3+u+1) * v l := by
    rw [pow_succ,mul_assoc]
    exact h₁.trans (Nat.mul_le_mul_left _ h₂.le)
  have h₄ := H.near_ratio (show i ≤ l by omega) hl'
    (h₃.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (by omega))))
  refine ⟨l,hi,hl',hl,h₀.trans ?_⟩
  rw [pow_add,sq,mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (h₂.le.trans (Nat.mul_le_mul_left _ h₄.le))

lemma consecutive (hi : i ≤ j) (hj : j ≤ i+1) : Reliable C T (v j) (v (j+1)) := by
  intro u hu a b ha _ hb
  obtain ⟨l,hl,hl',ht,hc⟩ := H.first_below hu
  have h₁ := H.seg.mono (show j ≤ i+2 by omega) (by have := H.index; omega)
  have h₂ := (Nat.mul_le_mul_right _ hb).trans_lt
    (ht.trans_le (H.high.trans h₁))
  exact (separate H.seg (j:=l) (i:=j) (by omega) (by omega) (a:=a) (by omega) h₂).scale hc

lemma endpoints : Reliable C T (v i) (v (i+2)) := by
  intro u hu a b ha hb hu'
  have hi := H.index
  let q := digit v i
  have hp : 0 < q := digit_pos H.seg (by omega)
  have he : a*v i = a*q*v (i+1)+a*v (i+2) := by
    rw [equation H.seg (i:=i) (by omega)]
    dsimp [q]
    ring
  rw [he,mul_add]
  by_cases h : b ≤ a
  · have hs : C ≤ T^(u+2) * (a*q*v (i+1)) :=
      H.high.trans ((H.seg.desc (i+1) (by omega)).le.trans
        ((Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hp)).trans
        (Nat.le_mul_of_pos_left _ (by positivity))))
    have := Nat.mul_le_mul_left (T^(u+2)) (Nat.mul_le_mul_right (v (i+2)) h)
    right
    omega
  · have ht := H.consecutive (j:=i+1) (by omega) le_rfl u hu (a*q) (b-a)
      (Nat.mul_pos ha hp) (by omega) (by omega)
    rw [show i+1+1 = i+2 by omega] at ht
    have hv : b*v (i+2) = (b-a)*v (i+2) + a*v (i+2) := by
      rw [← add_mul,Nat.sub_add_cancel (by omega)]
    rw [hv,mul_add]
    unfold Apart at *
    omega

end Vicinity

end ShortGCD.Deterministic.Initialization
