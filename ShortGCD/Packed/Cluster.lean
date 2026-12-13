module

public import ShortGCD.Packed.Gaps
public import ShortGCD.Acceleration.Sparse

@[expose] public section

/-! # A small value or an opening list for a smaller gcd -/

noncomputable section

namespace ShortGCD.Packed

open Finset

namespace Prefix
open Acceleration

variable {a b H L M m d n t : ℕ} {p : Point} {i : Bool}
    {T : Finset Point} {U : Finset ℕ}

theorem dyadic
    (h : ∀ x ∈ U, x < m ∧ m ≤ 2^d*x) (hs : (d+1)*n ≤ #U) :
    ∃ V ⊆ U, n ≤ #V ∧ ∀ x ∈ V, ∀ y ∈ V, x < 2*y := by
  classical
  let f (x : ℕ) := if h : ∃ j : ℕ, m ≤ 2^j*x then Nat.find h else 0
  have hf (x : ℕ) (hx : x ∈ U) :
      f x < d+1 ∧ 2^(f x-1)*x < m ∧ m ≤ 2^(f x)*x ∧ 1 ≤ f x := by
    have he : ∃ j : ℕ, m ≤ 2^j*x := ⟨d,(h _ hx).2⟩
    have hp : 0 < Nat.find he := by
      by_contra! ht
      have hh := Nat.find_spec he
      rw [show Nat.find he = 0 by omega,pow_zero,one_mul] at hh
      exact (h _ hx).1.not_ge hh
    unfold f
    rw [dite_eq_left he]
    exact ⟨Nat.lt_succ_of_le (Nat.find_min' he (h _ hx).2),
      lt_of_not_ge (Nat.find_min he (by omega)),Nat.find_spec he,hp⟩
  obtain ⟨V,hv,hn,ht⟩ := bins f (d+1) (by omega) (fun x hx => (hf _ hx).1) hs
  refine ⟨V,hv,hn,fun x hx y hy => ?_⟩
  have h₁ := (hf _ (hv hx)).2.1
  have h₂ := (hf _ (hv hy)).2.2.1
  rw [←ht _ hx _ hy] at h₂
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2:ℕ)^(f x-1))
  rw [←mul_assoc,←pow_succ,Nat.sub_add_cancel (hf _ (hv hx)).2.2.2]
  exact h₁.trans_le h₂

def sampleCount (n d : ℕ) := (d+1)*(sparseSize n*(d+1))

def Quick (U : Finset ℕ) (m d : ℕ) :=
  ∃ z, 0 < z ∧ 2^d*z ≤ m ∧ Get (· ∈ U) 1 z

theorem quick_gap (ha : a ∈ U) (hb : b ∈ U) (hp : 0 < a) (hab : a < b)
    (hg : 2^d*(b-a) < m) : Quick U m d := by
  rcases le_or_gt a (b-a) with h|h
  · exact ⟨a,hp,(Nat.mul_le_mul_left _ h).trans hg.le,.leaf ha⟩
  exact ⟨b-a,by omega,hg.le,Get.difference (.leaf hb) (.leaf ha) (by omega) h⟩

theorem Group.cluster (G : Group a b H (2^d) p i T)
    (C : Clear a b (cutoff H L) m p i)
    (hm : 0 < m) (hl : 0 < L) (ht : sampleCount n d ≤ #T) :
    Quick (T.image (val m)) m d ∨
      Ready (· ∈ T.image (val m)) (n+5) n (2^d*(m/L)) := by
  let U := T.image (val m)
  have hp (x : ℕ) (hx : x ∈ U) : 0 < x ∧ x < m := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact ⟨G.nonzero C hm hl hu,val_lt hm _⟩
  by_cases hq : Quick U m d
  · exact .inl hq
  have hlarge (x : ℕ) (hx : x ∈ U) : x < m ∧ m ≤ 2^d*x :=
    ⟨(hp _ hx).2,le_of_not_gt fun h => hq ⟨x,(hp _ hx).1,h.le,.leaf hx⟩⟩
  have hg : GapControl U m (2^d) := by
    intro x hx y hy he
    exact le_of_not_gt fun h => hq (quick_gap hx hy (hp _ hx).1 he h)
  have hcard : sampleCount n d ≤ #U := ht.trans_eq
    (card_image_of_injOn (G.injective C hm hl)).symm
  obtain ⟨V,hv,hn,hc⟩ := dyadic (n:=sparseSize n*(d+1)) hlarge hcard
  have hh : Points (· ∈ U) 0 (2^d) (m/L) V := by
    refine ⟨fun _ hx => .leaf (hv hx),hc,?_,?_⟩
    · intro x hx y hy z hz he
      exact (hp _ (hv hx)).2.le.trans (hg _ (hv hy) _ (hv hz) he)
    intro x hx y hy he z hz hzx hzy w hw hwx hwy hzw
    rcases lt_or_gt_of_ne hzw with h|h
    · rw [Nat.dist_eq_sub_of_le h.le]
      exact G.disjoint C hm hl hg (hv hx) (hv hy) he (hv hz) (hv hw) h hzx hzy hwx hwy
    · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h.le]
      exact G.disjoint C hm hl hg (hv hx) (hv hy) he (hv hw) (hv hz) h hwx hwy hzx hzy
  right
  have := hh.ready hn (Nat.pow_le_pow_right (by decide) Nat.lt_two_pow_self.le)
  rwa [show 0+1+1+n+3 = n+5 by omega] at this

end Prefix

end ShortGCD.Packed
