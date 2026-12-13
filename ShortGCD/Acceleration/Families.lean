module

public import ShortGCD.Acceleration.Progression

@[expose] public section

/-! # Doubling short arithmetic progressions

Once separated pairs with a common step have been placed in one short
interval, each round of differences doubles the range of shifts.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset Deterministic.Initialization
open scoped Classical

variable {S : ℕ → Prop} {d b H G L X x y z j i B t : ℕ} {T : Finset ℕ}


theorem bins {α : Type} {T : Finset α} (f : α → ℕ) (b : ℕ)
    (hb : 0 < b) (hf : ∀ x ∈ T, f x < b) (hn : b*t ≤ #T) :
    ∃ A ⊆ T, t ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, f x = f y := by
  obtain ⟨i,-,hi⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := T) (t := range b) (f := f) (n := t) (fun x hx => mem_range.mpr (hf x hx))
    (nonempty_range_iff.mpr hb.ne') (by simpa using hn)
  exact ⟨_,filter_subset ..,hi,fun x hx y hy =>
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm⟩

def Spaced (T : Finset ℕ) (X B G : ℕ) :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2*B ≤ Nat.dist x y ∧ Nat.gcd X (Nat.dist x y) ≤ G

theorem Spaced.transport (h : Spaced T X B G) (f : ℕ → ℕ)
    (hf : ∀ x ∈ T, ∀ y ∈ T, Nat.dist (f x) (f y) = Nat.dist x y) :
    #(T.image f) = #T ∧ Spaced (T.image f) X B G := by
  constructor
  · apply card_image_of_injOn
    intro x hx y hy he
    have := hf x hx y hy
    unfold Nat.dist at this
    omega
  · intro a ha b hb he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    rw [hf _ hx _ hy]
    exact h _ hx _ hy (ne_of_apply_ne _ he)

theorem Spaced.subset {A : Finset ℕ} (h : Spaced T X B G) (ha : A ⊆ T) :
    Spaced A X B G := fun _ hx _ hy => h _ (ha hx) _ (ha hy)

structure Family (S : ℕ → Prop) (d H X G b : ℕ) (T : Finset ℕ) : Prop where
  comparable : ∀ x ∈ T, ∀ y ∈ T, 2*x ≤ 3*y
  large : ∀ x ∈ T, 100*((H+1)*X) ≤ x
  gap : Spaced T X (100*((H+1)*X)) G
  available : ∀ x ∈ T, ∀ j ≤ b, Get S d (x+j*X)

theorem crop (ht : 0 < t) (hc : 16*t ≤ #T) :
    ∃ a ∈ T, ∃ A ⊆ T, t ≤ #A ∧
      (∀ x ∈ A, x ≠ a) ∧ ((∀ x ∈ A, a ≤ x) ∨ ∀ x ∈ A, x ≤ a) ∧
      ∀ x ∈ A, ∀ y ∈ A, 3*Nat.dist x a ≤ 4*Nat.dist y a := by
  have hn : T.Nonempty := card_pos.mp (by omega)
  let l := T.min' hn
  let u := T.max' hn
  have hl : ∀ x ∈ T, l ≤ x := fun x hx => min'_le _ x hx
  have hu : ∀ x ∈ T, x ≤ u := fun x hx => le_max' _ x hx
  let D := u-l+1
  have hD : 0 < D := Nat.succ_pos _
  let f := fun x => 16*(x-l)/D
  obtain ⟨A,ha,hca,hf⟩ := bins f 16 (by decide) (T:=T) (by
    intro x hx
    apply (Nat.div_lt_iff_lt_mul hD).mpr
    have := hu x hx
    unfold D
    omega) hc
  have hs : ∀ x ∈ A, ∀ y ∈ A, 16*x ≤ 16*y + (u-l) := by
    intro x hx y hy
    have hp : 16*(x-l) < D*(f x+1) := Nat.lt_mul_div_succ _ hD
    rw [hf x hx y hy,Nat.mul_succ] at hp
    have hq : D*f y ≤ 16*(y-l) := Nat.mul_div_le _ _
    have := hl x (ha hx)
    have := hl y (ha hy)
    unfold D at hp hq
    omega
  obtain ⟨c,hc'⟩ := card_pos.mp (ht.trans_le hca)
  have hc₁ := hl c (ha hc')
  have hc₂ := hu c (ha hc')
  have hlu : l < u := by
    by_contra! hu'
    have : #T ≤ 1 := card_le_one.mpr fun x hx y hy => by
      have := hl x hx
      have := hu x hx
      have := hl y hy
      have := hu y hy
      omega
    omega
  by_cases h : l+u ≤ 2*c
  · have hh : ∀ x ∈ A, l < x := fun x hx => by have := hs _ hc' _ hx; omega
    refine ⟨l,min'_mem ..,A,ha,hca,fun x hx => (hh x hx).ne',
      .inl fun x hx => (hh x hx).le,?_⟩
    intro x hx y hy
    have := hs _ hx _ hy
    have := hs _ hc' _ hy
    have := hh x hx
    unfold Nat.dist
    omega
  · have hh : ∀ x ∈ A, x < u := fun x hx => by have := hs _ hx _ hc'; omega
    refine ⟨u,max'_mem ..,A,ha,hca,fun x hx => (hh x hx).ne,
      .inr fun x hx => (hh x hx).le,?_⟩
    intro x hx y hy
    have := hs _ hy _ hx
    have := hs _ hy _ hc'
    have := hh x hx
    unfold Nat.dist
    omega


namespace Family

variable (f : Family S d H X G b T) (hx : 0 < X)
include f hx

theorem across (ha : x ∈ T) (hb : y ∈ T)
    (hi : i ≤ b) (hj : j ≤ b) (hj' : j ≤ H+1)
    (he : x + i*X + z = y + j*X) : Get S (d+1) z := by
  apply (f.available _ hb _ hj).difference (f.available _ ha _ hi) he.symm
  have := f.comparable _ hb _ ha
  have := f.large _ ha
  have := Nat.mul_le_mul_right X hj'
  have : 0 < (H+1)*X := by positivity
  omega

theorem move (ha : x ∈ T) (hb : y ∈ T) (hxy : x ≠ y) (h : b ≤ H+1)
    (hj : j ≤ b+b) :
    Get S (d+1) (Nat.dist x y - b*X + j*X) := by
  have hh : ∀ x ∈ T, ∀ y ∈ T, x < y → Get S (d+1) (y-x-b*X+j*X) := by
    intro m hm n hn hmn
    have hgap := (f.gap _ hm _ hn hmn.ne).1
    rw [Nat.dist_eq_sub_of_le hmn.le] at hgap
    have := Nat.mul_le_mul_right X h
    by_cases hl : j ≤ b
    · apply f.across hx hm hn (show b-j ≤ b by omega) (Nat.zero_le _) (by omega)
      rw [Nat.sub_mul,Nat.zero_mul]
      have := Nat.mul_le_mul_right X hl
      omega
    · apply f.across hx hm hn (Nat.zero_le _) (show j-b ≤ b by omega) (by omega)
      rw [Nat.sub_mul,Nat.zero_mul]
      have := Nat.mul_le_mul_right X (show b ≤ j by omega)
      omega
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · rw [Nat.dist_eq_sub_of_le hlt.le]
    exact hh _ ha _ hb hlt
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hlt.le]
    exact hh _ hb _ ha hlt

/-- The new centers are isometric to a subset of the old ones. -/
theorem double_dist (h : b ≤ H+1) (ht : 0 < t) (hc : 16*t ≤ #T) :
    ∃ A, t ≤ #A ∧ Family S (d+1) H X G (b+b) A ∧
      ∀ x ∈ A, ∀ y ∈ A, ∃ u ∈ T, ∃ v ∈ T, Nat.dist x y = Nat.dist u v := by
  obtain ⟨a,ha,A,hs,hn,hne,hside,hc'⟩ := crop ht hc
  let g := fun x => Nat.dist x a - b*X
  have ht' := Nat.mul_le_mul_right X h
  have hg : ∀ x ∈ A, 2*(100*((H+1)*X)) ≤ Nat.dist x a :=
    fun x he => (f.gap x (hs he) a ha (hne x he)).1
  have hd : ∀ x ∈ A, ∀ y ∈ A, Nat.dist (g x) (g y) = Nat.dist x y := by
    intro x hx' y hy'
    have h₁ := hg x hx'
    have h₂ := hg y hy'
    unfold g
    rcases hside with he|he <;> have := he x hx' <;> have := he y hy' <;>
      unfold Nat.dist at * <;> omega
  obtain ⟨hc₁,hc₂⟩ := (f.gap.subset hs).transport g hd
  refine ⟨A.image g,by omega,⟨?_,?_,hc₂,?_⟩,?_⟩
  · intro x he y he'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he'
    have := hc' _ hu _ hv
    have := hg v hv
    unfold g
    omega
  · intro x he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    have := hg u hu
    unfold g
    omega
  · intro x he j hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    exact f.move hx (hs hu) ha (hne _ hu) h hj
  · intro x h₁ y h₂
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h₁
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h₂
    exact ⟨u,hs hu,v,hs hv,hd u hu v hv⟩

theorem double (h : b ≤ H+1) (ht : 0 < t) (hc : 16*t ≤ #T) :
    ∃ A, t ≤ #A ∧ Family S (d+1) H X G (b+b) A := by
  obtain ⟨A,hn,hd,_⟩ := f.double_dist hx h ht hc
  exact ⟨A,hn,hd⟩

theorem finish (h : H+1 ≤ b) (ht : 1 < #T) : Ready S (d+3) H G := by
  obtain ⟨u,hu,v,hv,he⟩ := one_lt_card.mp ht
  obtain ⟨x,h1,y,h2,h3⟩ : ∃ x ∈ T, ∃ y ∈ T, x < y := by
    rcases lt_or_gt_of_ne he with hx' | hx'
    · exact ⟨u,hu,v,hv,hx'⟩
    · exact ⟨v,hv,u,hu,hx'⟩
  obtain ⟨hs,hg⟩ := f.gap x h1 y h2 h3.ne
  rw [Nat.dist_eq_sub_of_le h3.le] at hg hs
  have : 0 < (H+1)*X := by positivity
  apply ready_progression hx hg (by omega)
  intro j hj
  apply f.across hx h1 h2 (Nat.zero_le _) (hj.trans h) hj
  rw [Nat.zero_mul]
  omega

theorem ready (h : H+1 ≤ b+t) (hb : 0 < b) (ht : 2*16^t ≤ #T) :
    Ready S (d+t+3) H G := by
  induction t generalizing d b T with
  | zero => exact f.finish hx h ht
  | succ t ih =>
    by_cases hh : H+1 ≤ b
    · have := Nat.one_le_pow (t+1) 16 (by decide)
      exact (f.finish hx hh (by omega)).mono (by omega) le_rfl
    obtain ⟨A,hc,hA⟩ := f.double hx (by omega) (t:=2*16^t) (by positivity)
      (by rw [pow_succ'] at ht; convert ht using 1; ring)
    rw [show d+(t+1) = d+1+t by omega]
    exact ih hA (by omega) (by omega) hc

end Family

def familySize (H : ℕ) := 2*16^H

theorem familySize_pos (H : ℕ) : 0 < familySize H := by unfold familySize; positivity

theorem Family.opening (f : Family S d H X G 1 T) (hx : 0 < X)
    (ht : familySize H ≤ #T) : Ready S (d+H+3) H G :=
  f.ready hx (by omega) (by decide) ht

end ShortGCD.Acceleration
