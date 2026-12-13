module

public import Mathlib

@[expose] public section

/-! # Short integer relations in a Euclidean prefix

Rows record a value and the signed coefficient of the second input.
Two short rows whose values vanish modulo m must be proportional.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset

namespace Prefix

abbrev Point := Bool → ℤ

def weight (v : Point) (i : Bool) := (v i).natAbs

def difference (u v : Point) : Point := fun i => u i-v i

def combine (r s : ℕ) (u v : Point) : Point := fun i => r*u i-s*v i

structure Row (a b H : ℕ) (v : Point) : Prop where
  value : weight v false ≤ H*a
  coeff : weight v true ≤ H
  eq : ∃ z : ℤ, v false = v true*b+z*a

variable {u v w : Point} {a b H K r s m : ℕ} {i : Bool}

lemma weight_diff : weight (difference u v) i ≤ weight u i+weight v i :=
  Int.natAbs_sub_le ..

lemma weight_comb : weight (combine r s u v) i ≤ r*weight u i+s*weight v i := by
  unfold weight combine
  exact (Int.natAbs_sub_le ..).trans (by simp only [Int.natAbs_mul,Int.natAbs_natCast,le_refl])

namespace Row

theorem enlarge (h : Row a b H u) (hl : H ≤ K) : Row a b K u :=
  ⟨h.value.trans (Nat.mul_le_mul_right _ hl),h.coeff.trans hl,h.eq⟩

theorem sub (h : Row a b H u) (g : Row a b H v) : Row a b (2*H) (difference u v) := by
  obtain ⟨x,hx⟩ := h.eq
  obtain ⟨y,hy⟩ := g.eq
  refine ⟨weight_diff.trans ?_,weight_diff.trans ?_,x-y,?_⟩
  · rw [mul_assoc,two_mul]
    exact Nat.add_le_add h.value g.value
  · rw [two_mul]
    exact Nat.add_le_add h.coeff g.coeff
  · unfold difference
    rw [hx,hy]
    ring

theorem mix (h : Row a b H u) (g : Row a b H v) (hr : r ≤ K) (hs : s ≤ K) :
    Row a b (2*K*H) (combine r s u v) := by
  obtain ⟨x,hx⟩ := h.eq
  obtain ⟨y,hy⟩ := g.eq
  refine ⟨weight_comb.trans ?_,weight_comb.trans ?_,r*x-s*y,?_⟩
  · rw [mul_assoc (2*K),mul_assoc 2,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hr h.value) (Nat.mul_le_mul hs g.value)
  · rw [mul_assoc,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hr h.coeff) (Nat.mul_le_mul hs g.coeff)
  · unfold combine
    rw [hx,hy]
    ring

private lemma abs_dvd {x : ℤ} (h : (m:ℤ) ∣ x*a) : m ∣ x.natAbs*a := by
  obtain ⟨t,ht⟩ := h
  have he := congrArg Int.natAbs ht
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
  exact ⟨_,he⟩

theorem parallel (h : Row a b H u) (g : Row a b H v)
    (ha : 0 < a) (hc : a.Coprime b) (hm : 2*H^2 < m)
    (hu : (m:ℤ) ∣ u false) (hv : (m:ℤ) ∣ v false) :
    weight u false*weight v true = weight v false*weight u true := by
  obtain ⟨x,hx⟩ := h.eq
  obtain ⟨y,hy⟩ := g.eq
  let D := x*v true-y*u true
  have h₁ : D*a = u false*v true-v false*u true := by rw [hx,hy]; unfold D; ring
  have h₂ : D*b = x*v false-y*u false := by rw [hx,hy]; unfold D; ring
  have h₃ : m ∣ D.natAbs*a := abs_dvd
    (h₁.symm ▸ dvd_sub (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hv _))
  have h₄ : m ∣ D.natAbs*b := abs_dvd
    (h₂.symm ▸ dvd_sub (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hu _))
  have hd := Nat.dvd_gcd h₃ h₄
  rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one] at hd
  have hl : D.natAbs ≤ 2*H^2 := by
    apply Nat.le_of_mul_le_mul_right _ ha
    rw [←Int.natAbs_natCast a,←Int.natAbs_mul,h₁]
    refine (Int.natAbs_sub_le ..).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.add_le_add (Nat.mul_le_mul h.value g.coeff)
      (Nat.mul_le_mul g.value h.coeff)).trans_eq (by ring)
  have he : D = 0 := by
    by_contra hn
    exact hm.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd).trans hl)
  rw [he,zero_mul,eq_comm,sub_eq_zero] at h₁
  simpa only [weight,Int.natAbs_mul] using congrArg Int.natAbs h₁

end Row

end Prefix

end ShortGCD.Packed
