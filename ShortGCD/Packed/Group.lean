module

public import ShortGCD.Packed.Peaks

@[expose] public section

/-! # A group without short vanishing relations -/

noncomputable section

namespace ShortGCD.Packed

open Finset

namespace Prefix

variable {u v p : Point} {a b H L M m r s : ℕ} {i : Bool}

def Large (p : Point) (i : Bool) (u : Point) :=
  weight u (!i)*weight p i < weight u i*weight p (!i)

def Clear (a b H m : ℕ) (p : Point) (i : Bool) :=
  ∀ u, Row a b H u → Large p i u → ¬ (m:ℤ) ∣ u false

theorem clear_side (ha : 0 < a) (hc : a.Coprime b) (hm : 2*H^2 < m) (p : Point) :
    Clear a b H m p false ∨ Clear a b H m p true := by
  by_contra! he
  unfold Clear at he
  push Not at he
  obtain ⟨⟨u,hu,h₁,hd⟩,⟨v,hv,h₂,he⟩⟩ := he
  have hp := hu.parallel hv ha hc hm hd he
  simp only [Large,Bool.not_false,Bool.not_true] at h₁ h₂
  have h₃ := Nat.mul_lt_mul_of_lt_of_lt h₁ h₂
  have h₄ := congrArg (fun x => x * weight p false * weight p true) hp
  linarith only [h₃,h₄]

theorem large_of_bounds {c : ℕ} (h₁ : 2*c*weight p i ≤ weight u i)
    (h₂ : weight u (!i) ≤ c*weight p (!i))
    (h₃ : 0 < c) (h₄ : ∀ i, 0 < weight p i) : Large p i u := by
  have hp := h₄ i
  have hq := h₄ (!i)
  calc
    _ ≤ c*weight p (!i)*weight p i := Nat.mul_le_mul_right _ h₂
    _ = c*weight p i*weight p (!i) := by ring
    _ < 2*(c*weight p i*weight p (!i)) := by
      exact lt_mul_of_one_lt_left (by positivity) (by decide)
    _ = 2*c*weight p i*weight p (!i) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h₁

structure Group (a b H M : ℕ) (p : Point) (i : Bool) (T : Finset Point) : Prop where
  pos : ∀ j, 0 < weight p j
  scale : 0 < M
  rows : ∀ u ∈ T, Row a b H u
  large : ∀ u ∈ T, 32*M*weight p i ≤ weight u i
  small : ∀ u ∈ T, weight u (!i) ≤ weight p (!i)
  far : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Far M (weight u i) (weight v i)

variable {T : Finset Point} {x y : Point}

namespace Group
variable (G : Group a b H M p i T)
include G

theorem single (hu : u ∈ T) : Large p i u := by
  apply large_of_bounds (c:=1) _ _ (by decide) G.pos
  · exact (Nat.mul_le_mul_right _ (by have := G.scale; omega : 2*1 ≤ 32*M)).trans
      (G.large _ hu)
  · simpa using G.small _ hu

theorem two (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) : Large p i (difference u v) := by
  apply large_of_bounds (c:=2) _ _ (by decide) G.pos
  · exact (Nat.mul_le_mul_right _ (by decide : 2*2 ≤ 16)).trans
      (diff_large (G.far _ hu _ hv hne) G.scale (G.large _ hu))
  · rw [two_mul]
    exact weight_diff.trans (Nat.add_le_add (G.small _ hu) (G.small _ hv))

theorem four (hu : u ∈ T) (hv : v ∈ T) (hx : x ∈ T) (hy : y ∈ T)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y)
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
    (hp : 0 < r) (hr : r ≤ M*s) (hs : s ≤ M*r) :
    Large p i (combine r s (difference u v) (difference x y)) := by
  apply large_of_bounds (c:=2*(r+s)) _ _ (by positivity) G.pos
  · rw [←mul_assoc]
    exact mix_large G.scale hr hs (G.large _ hu) (G.large _ hx)
      (G.far _ hu _ hv huv) (G.far _ hx _ hy hxy)
      ((G.far _ hu _ hx hux).max (G.far _ hu _ hy huy)
        (G.far _ hv _ hx hvx) (G.far _ hv _ hy hvy))
  · apply weight_comb.trans
    have h₁ := weight_diff.trans (Nat.add_le_add (G.small _ hu) (G.small _ hv))
    have h₂ := weight_diff.trans (Nat.add_le_add (G.small _ hx) (G.small _ hy))
    exact (Nat.add_le_add (Nat.mul_le_mul_left r h₁)
      (Nat.mul_le_mul_left s h₂)).trans_eq (by ring)

end Group

end Prefix

end ShortGCD.Packed
