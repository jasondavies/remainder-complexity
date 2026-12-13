module

public import ShortGCD.Acceleration.Rows
public import ShortGCD.Acceleration.Sparse

@[expose] public section

/-! # Distinct rows for disjoint pairs

A large ratio of the original coefficients, together with a lower
bound for the numerical gaps, prevents two differences from being
proportional.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset Deterministic.Initialization
open scoped Classical

variable {S : ℕ → Prop} {T : Finset ℕ} {U V M W x y z d a b c : ℕ} {p q : ℤ}


def Ratio (M a b : ℕ) := 4*M*a ≤ b ∨ 4*M*b ≤ a

namespace Ratio

theorem symm (h : Ratio M a b) : Ratio M b a := Or.symm h

theorem large (h : Ratio M a b) (hm : 0 < M) : 2*a ≤ b ∨ 2*b ≤ a := by
  have := Nat.mul_le_mul_right a (show 2 ≤ 4*M by omega)
  have := Nat.mul_le_mul_right b (show 2 ≤ 4*M by omega)
  unfold Ratio at h
  omega

theorem max_right (h : Ratio M a b) (h' : Ratio M a c) : Ratio M a (max b c) := by
  rcases le_total b c with hl|hl
  · rwa [max_eq_right hl]
  · rwa [max_eq_left hl]

theorem max_left (h : Ratio M a c) (h' : Ratio M b c) : Ratio M (max a b) c :=
  (h.symm.max_right h'.symm).symm

end Ratio

theorem Row.gap (hx : Row U V x a) (hy : Row U V y b)
    (hm : 0 < M) (ha : 0 < a) (hb : 0 < b) (h : Ratio M a b) :
    ∃ q, Row U V (Nat.dist x y) q ∧ 0 < q.natAbs ∧
      q.natAbs ≤ max a b ∧ max a b ≤ 2*q.natAbs := by
  have := h.large hm
  rcases le_total x y with hl|hl
  · rw [Nat.dist_eq_sub_of_le hl]
    exact ⟨_,hy.sub hx hl,by omega,by omega,by omega⟩
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hl]
    exact ⟨_,hx.sub hy hl,by omega,by omega,by omega⟩

theorem dominated (hm : 0 < M) (hx : U ≤ M*x) (hy : y ≤ U) (hu : 0 < U)
    (ha : 0 < a) (hh : 4*M*a ≤ b) (hp : p.natAbs ≤ a) (hq : b ≤ 2*q.natAbs) :
    p.natAbs*y < q.natAbs*x := by
  have he : M*a < q.natAbs := by
    rw [mul_assoc] at hh
    have := Nat.mul_pos hm ha
    omega
  have hv : 0 < x := Nat.pos_of_mul_pos_left (hu.trans_le hx)
  refine (Nat.mul_le_mul hp (hy.trans hx)).trans_lt ?_
  rw [← mul_assoc,mul_comm a M]
  exact Nat.mul_lt_mul_of_pos_right he hv

structure Marked (S : ℕ → Prop) (U V M W : ℕ) (T : Finset ℕ) (f : ℕ → ℕ) : Prop where
  pos : 0 < M
  base : 0 < U
  get : ∀ x ∈ T, Get S 1 x
  upper : ∀ x ∈ T, x ≤ U
  comparable : ∀ x ∈ T, ∀ y ∈ T, x < 2*y
  gap : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → U ≤ M*Nat.dist x y
  height : ∀ x ∈ T, 0 < f x ∧ f x ≤ W
  row : ∀ x ∈ T, Row U V x (f x)
  spacing : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Ratio M (f x) (f y)


theorem Marked.points {f : ℕ → ℕ} (m : Marked S U V M W T f) :
    Points S 1 M ((W+W)*Nat.gcd V U) T := by
  refine ⟨m.get,m.comparable,?_,?_⟩
  · intro x hx a ha b hb hab
    have h := m.gap _ ha _ hb hab.ne
    rw [Nat.dist_eq_sub_of_le hab.le] at h
    exact (m.upper _ hx).trans h
  intro a ha b hb h y hy h₁ h₂ z hz h₃ h₄ h₅
  obtain ⟨ha',ha''⟩ := m.height a ha
  obtain ⟨hb',hb''⟩ := m.height b hb
  obtain ⟨hy',hy''⟩ := m.height y hy
  obtain ⟨hz',hz''⟩ := m.height z hz
  have hr := ((m.spacing a ha y hy h₁.symm).max_right (m.spacing a ha z hz h₃.symm)).max_left
    ((m.spacing b hb y hy h₂.symm).max_right (m.spacing b hb z hz h₄.symm))
  obtain ⟨s,hs,hs₁,hs₂,hs₃⟩ := (m.row _ ha).gap (m.row _ hb) m.pos ha' hb'
    (m.spacing _ ha _ hb h.ne)
  obtain ⟨t,ht,ht₁,ht₂,ht₃⟩ := (m.row _ hy).gap (m.row _ hz) m.pos hy' hz'
    (m.spacing _ hy _ hz h₅)
  have hu : Nat.dist a b ≤ U := by have := m.upper _ hb; unfold Nat.dist; omega
  have hv : Nat.dist y z ≤ U := by
    have := m.upper _ hy
    have := m.upper _ hz
    unfold Nat.dist
    omega
  rw [← Nat.dist_eq_sub_of_le h.le]
  apply hs.small ht m.base hu hv (hs₂.trans (max_le ha'' hb'')) (ht₂.trans (max_le hy'' hz''))
  rcases hr with hr | hr
  · exact (dominated m.pos (m.gap a ha b hb h.ne) hv m.base
      (hs₁.trans_le hs₂) hr hs₂ ht₃).ne'
  · exact (dominated m.pos (m.gap y hy z hz h₅) hu m.base
      (ht₁.trans_le ht₂) hr ht₂ hs₃).ne

end ShortGCD.Acceleration
