module

public import ShortGCD.Acceleration.Reflection

@[expose] public section

/-! # The case without a very small gap

Use a closest pair to supply the step. The centers will be distances
of points on one side of this pair from its farther endpoint.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset Deterministic.Initialization
open scoped Classical

variable {S : ℕ → Prop} {T A : Finset ℕ} {H G M d n x y z t a b c : ℕ}


theorem closest (ht : 1 < #T) :
    ∃ a ∈ T, ∃ b ∈ T, a < b ∧ ∀ y ∈ T, ∀ z ∈ T, y ≠ z → b-a ≤ Nat.dist y z := by
  let P := {p ∈ T ×ˢ T | p.1 < p.2}
  have he : P.Nonempty := by
    obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp ht
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,h⟩⟩
    · exact ⟨(v,u),mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,h⟩⟩
  obtain ⟨⟨a,b⟩,hp,hs⟩ := exists_min_image P (fun p => p.2-p.1) he
  obtain ⟨hh,h⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hh
  refine ⟨a,ha,b,hb,h,?_⟩
  intro y hy z hz hne
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · rw [Nat.dist_eq_sub_of_le hlt.le]
    exact hs (y,z) (mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,hlt⟩)
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hlt.le]
    exact hs (z,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hz,hy⟩,hlt⟩)

theorem outside (hc : 2*n+2 ≤ #T) (ha : a ∈ T) (hb : b ∈ T) (h : a < b)
    (hs : ∀ y ∈ T, ∀ z ∈ T, y ≠ z → b-a ≤ Nat.dist y z) :
    ∃ A ⊆ T, n ≤ #A ∧ ∃ c ∈ T, ∃ e ∈ T, ∀ z ∈ A,
      z ≠ a ∧ z ≠ b ∧ Nat.dist z e + (b-a) = Nat.dist z c ∧
      (∀ y ∈ A, Nat.dist (Nat.dist y c) (Nat.dist z c) = Nat.dist y z) := by
  let R := (T.erase a).erase b
  have hr : R ⊆ T := (erase_subset ..).trans (erase_subset ..)
  have hh : 2*n ≤ #R := by
    unfold R
    rw [card_erase_of_mem (mem_erase.mpr ⟨h.ne',hb⟩),card_erase_of_mem ha]
    omega
  rcases dichotomy (fun z => z < a) hh with hv | hv
  · refine ⟨_,(filter_subset ..).trans hr,hv,b,hb,a,ha,?_⟩
    intro z hz
    have hz' : z < a := (mem_filter.mp hz).2
    refine ⟨by omega,by omega,by unfold Nat.dist; omega,?_⟩
    intro y hy
    have : y < a := (mem_filter.mp hy).2
    unfold Nat.dist
    omega
  · have hl : ∀ z ∈ R.filter (fun z => ¬z < a), b < z := by
      intro z hz
      obtain ⟨hz',hz''⟩ := mem_filter.mp hz
      obtain ⟨h₁,h₂⟩ := mem_erase.mp hz'
      have := hs _ (hr hz') _ ha (mem_erase.mp h₂).1
      unfold Nat.dist at this
      omega
    refine ⟨_,(filter_subset ..).trans hr,hv,a,ha,b,hb,?_⟩
    intro z hz
    have := hl _ hz
    refine ⟨by omega,by omega,by unfold Nat.dist; omega,?_⟩
    intro y hy
    have := hl _ hy
    unfold Nat.dist
    omega


def sparseSize (H : ℕ) := 2*(2048*(H+1)*(Distances.enough H 0+1))+2

theorem sparseSize_pos (H : ℕ) : 0 < sparseSize H := by unfold sparseSize; omega

theorem sparseSize_le (H t : ℕ) :
    2*(2048*(H+1)*(Distances.enough H t+1))+2 ≤ sparseSize H*(t+1) := by
  unfold sparseSize Distances.enough
  ring_nf
  omega

/-- Arithmetic hypotheses needed from a single interval of residues. -/
structure Points (S : ℕ → Prop) (d M G : ℕ) (T : Finset ℕ) : Prop where
  get : ∀ x ∈ T, Get S d x
  comparable : ∀ x ∈ T, ∀ y ∈ T, x < 2*y
  size : ∀ x ∈ T, ∀ a ∈ T, ∀ b ∈ T, a < b → x ≤ M*(b-a)
  coprime : ∀ a ∈ T, ∀ b ∈ T, a < b → ∀ y ∈ T, y ≠ a → y ≠ b →
    ∀ z ∈ T, z ≠ a → z ≠ b → y ≠ z → Nat.gcd (b-a) (Nat.dist y z) ≤ G

theorem Points.diff (p : Points S d M G T) (hx : x ∈ T) (hy : y ∈ T) :
    Get S (d+1) (Nat.dist x y) := by
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    have := p.comparable _ hy _ hx
    exact (p.get _ hy).difference (p.get _ hx) (by omega) (by omega)
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h]
    have := p.comparable _ hx _ hy
    exact (p.get _ hx).difference (p.get _ hy) (by omega) (by omega)


theorem Points.ready (p : Points S d M G T) (ht : sparseSize H*(t+1) ≤ #T)
    (hm : M ≤ 2^(2^t)) : Ready S (d+1+1+H+3) H (M*G) := by
  have hh := (sparseSize_le H t).trans ht
  obtain ⟨a,ha,b,hb,hab,hg⟩ := closest (T := T) (by omega)
  obtain ⟨A,hA,hn,c,hc,e,he,hout⟩ := outside hh ha hb hab hg
  let f := fun z => Nat.dist z c
  have hf : ∀ y ∈ A, ∀ z ∈ A, Nat.dist (f y) (f z) = Nat.dist y z :=
    fun y hy z hz => (hout z hz).2.2.2 y hy
  have hi : Spaced A (b-a) 0 G := by
    intro y hy z hz hne
    obtain ⟨h₁,h₂,-⟩ := hout y hy
    obtain ⟨h₃,h₄,-⟩ := hout z hz
    exact ⟨Nat.zero_le _,p.coprime _ ha _ hb hab _ (hA hy) h₁ h₂ _ (hA hz) h₃ h₄ hne⟩
  obtain ⟨hcard,hg'⟩ := hi.transport f hf
  have hsep : ∀ y ∈ A.image f, ∀ z ∈ A.image f, y < z → y+(b-a) ≤ z := by
    intro y hy z hz h
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have hgap := hg _ (hA hi') _ (hA hj) (ne_of_apply_ne f h.ne)
    rw [← hf _ hi' _ hj,Nat.dist_eq_sub_of_le h.le] at hgap
    omega
  obtain ⟨B,hB,hc',hmin,hd⟩ := thin (x := b-a) (by omega) (by positivity) hsep
    (hn.trans hcard.ge)
  suffices h : Distances S (d+1) H (b-a) M G B from h.ready hc' hm
  refine ⟨by omega,?_,?_,?_,?_,?_⟩
  · intro y hy
    rw [← mul_assoc]
    exact hmin y hy
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hB hy)
    have := p.size _ (hA hz) _ ha _ hb hab
    have := p.size _ hc _ ha _ hb hab
    unfold f Nat.dist
    omega
  · intro y hy z hz hne
    refine ⟨?_,(hg' y (hB hy) z (hB hz) hne).2⟩
    rw [← mul_assoc,← mul_assoc]
    norm_num
    rcases lt_or_gt_of_ne hne with h|h
    · have := hd y hy z hz h
      rw [Nat.dist_eq_sub_of_le h.le]
      omega
    · have := hd z hz y hy h
      rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h.le]
      omega
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hB hy)
    refine ⟨p.diff (hA hz) hc,?_⟩
    have hr : Nat.dist z e+(b-a) = f z := (hout z hz).2.2.1
    rw [← hr, Nat.add_sub_cancel]
    exact p.diff (hA hz) he
  · intro y hy z hz h
    obtain ⟨i,hi',rfl⟩ := mem_image.mp (hB hy)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hB hz)
    rw [← Nat.dist_eq_sub_of_le h.le,hf _ hj _ hi']
    exact p.diff (hA hj) (hA hi')

end ShortGCD.Acceleration
