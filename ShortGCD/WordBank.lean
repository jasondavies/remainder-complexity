module

public import ShortGCD.WordClock

@[expose] public section

/-! # A bounded set of clean registers for the whole computation

All clean numbers except the mixed track are integer labels times
the grid spacing divided by a common denominator. The finite sets
below are deliberately generous.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item Clock

theorem bi_card {α β : Type} [DecidableEq β] {S : Finset α} {f : α → Finset β}
    {m n : ℕ} (hs : #S ≤ m) (hf : ∀ a ∈ S, #(f a) ≤ n) :
    #(S.biUnion f) ≤ m*n := by
  apply le_trans card_biUnion_le
  exact (sum_le_sum hf).trans (by simpa using Nat.mul_le_mul_right n hs)

theorem cons_card {α : Type} [DecidableEq α] {a : α} {S : Finset α} {m : ℕ}
    (hs : #S ≤ m) : #(insert a S) ≤ m+1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right hs _)

/-- Delay reduction of the explicit list of Fibonacci coefficients. -/
def held (s : Finset ℕ) : Finset ℕ :=
  (show ∃ t, t = s from ⟨s,rfl⟩).choose

theorem held_eq (s : Finset ℕ) : held s = s :=
  (show ∃ t, t = s from ⟨s,rfl⟩).choose_spec

def factors (A : Archive) (B : ℕ) := held (insert A.r (insert (A.r+1) (regular B)))

/-- Abstract the ranges so that checking an inclusion never enumerates
the (large) fixed sets. -/
theorem selectors_exist (n : ℕ) :
    ∃ S : Finset ℕ, #S = n ∧ ∀ j, j ∈ S ↔ j < n :=
  ⟨range n,card_range n,fun _ => mem_range⟩

def selectors (n : ℕ) : Finset ℕ := (selectors_exist n).choose

@[simp] private theorem card_selectors (n : ℕ) :
    #(selectors n) = n := (selectors_exist n).choose_spec.1

@[simp] private theorem mem_selectors {j n : ℕ} :
    j ∈ selectors n ↔ j < n := (selectors_exist n).choose_spec.2 _

def masks (A : Archive) (B : ℕ) :=
  (factors A B).biUnion fun m =>
    (selectors 67108865).biUnion fun a =>
      (selectors 67108864).image fun b => (m*a+(b+1))*A.den

def labels (A : Archive) (B : ℕ) :=
  insert (A.T*65536) (insert (A.seed B*65536) (masks A B))

def bank (M : Device) (A : Archive) (i : ℕ) : Finset ℝ :=
  pair (blend M.Z) i ∪ (labels A M.B).biUnion fun a => pair (line M.Z A.den a) i

variable {M : Device} {A : Archive} {B i j n : ℕ} {S : Finset ℝ} {x : ℝ}

theorem factors_card : #(factors A B) ≤ 12 := by
  rw [factors,held_eq]
  unfold regular
  repeat apply cons_card
  simp

theorem labels_card : #(labels A B) ≤ 2^56 := by
  have hh : #(masks A B) ≤ 12*(67108865*67108864) := by
    refine bi_card factors_card ?_
    intro m _
    refine bi_card (by simp) ?_
    intro a _
    exact card_image_le.trans (by simp)
  have ht := cons_card (a:=A.T*65536) (cons_card (a:=A.seed B*65536) hh)
  exact ht.trans (by decide)

theorem pair_card (t : ℕ → ℝ) (i : ℕ) : #(pair t i) ≤ 2 := cons_card (by simp)

theorem bank_card : #(bank M A i) ≤ 2^58 := by
  unfold bank
  exact (card_union_le ..).trans ((Nat.add_le_add (pair_card ..)
    (bi_card labels_card (fun _ _ => pair_card ..))).trans (by decide))

theorem mask_mem {a b m : ℕ} (hm : m ∈ factors A B) (ha : a ≤ 67108864)
    (hb : 0 < b) (hb' : b ≤ 67108864) : (m*a+b)*A.den ∈ labels A B := by
  simp only [labels,masks,mem_insert,mem_biUnion,mem_image,mem_selectors]
  exact .inr (.inr ⟨m,hm,a,by omega,b-1,by omega,by rw [Nat.sub_add_cancel hb]⟩)

structure Config (M : Device) (A : Archive) : Prop where
  stores : A.Stores M.cap M.table
  sized : A.Sized M.B
  large : 2^128 ≤ M.B
  pos : 0 < M.Z
  consts : ∀ n ∈ M.consts, M.Fits (word n)
  one : 1 ∈ M.consts

namespace Config

variable (H : Config M A)
include H

theorem one_le : 1 ≤ M.B := H.sized.pos

theorem power (hn : n ≤ 16) : M.B^n ≤ M.B^16 := Nat.pow_le_pow_right H.sized.pos hn

theorem base_le : M.B ≤ M.B^16 := by simpa using H.power (n:=1) (by decide)


theorem factor_size (hn : n ∈ factors A M.B) : n ≤ M.B^17 := by
  have h₁ := H.power (n:=8) (by decide)
  have h₂ := H.power (n:=15) (by decide)
  have h₃ := H.base_le
  have h₄ := H.sized.den_le
  unfold Archive.den at h₄
  have h₅ := H.large
  have h₆ : M.B^16*2 ≤ M.B^17 := by
    rw [show M.B^17 = M.B^16*M.B by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  simp only [factors,held_eq,regular,mem_insert,mem_singleton] at hn
  norm_num at hn
  omega

theorem label_size (hn : n ∈ labels A M.B) : 0 < n ∧ n ≤ M.B^27 := by
  have hd := H.stores.den_pos
  have hl := H.large
  have hs : 65536 ≤ M.B := by omega
  have hb := H.sized.pos
  simp only [labels,mem_insert] at hn
  rcases hn with rfl|rfl|hn
  · have ht := H.stores.dividend
    exact ⟨by positivity,(Nat.mul_le_mul H.sized.value hs).trans (by
      rw [← sq]; exact Nat.pow_le_pow_right hb (by decide))⟩
  · have ht : 0 < A.seed M.B := by unfold Archive.seed; positivity
    exact ⟨by positivity,(Nat.mul_le_mul (H.stores.seed_bound H.sized (by omega)) hs).trans
      (by rw [← pow_succ])⟩
  · simp only [masks,mem_biUnion,mem_image] at hn
    obtain ⟨m,hm,a,ha,b,hb',rfl⟩ := hn
    refine ⟨by positivity,?_⟩
    simp only [mem_selectors] at ha hb'
    have h₁ := H.factor_size hm
    have h₂ : M.B ≤ M.B^18 := by
      simpa using Nat.pow_le_pow_right hb (show 1 ≤ 18 by decide)
    calc
      _ ≤ (M.B^17*M.B+M.B)*M.B := by
        have ha' : a ≤ M.B := by omega
        have hb'' : b+1 ≤ M.B := by omega
        have := H.sized.den_le
        gcongr
      _ ≤ (M.B^18*M.B)*M.B := by
        rw [← pow_succ]
        exact Nat.mul_le_mul_right _ (le_trans (Nat.add_le_add_left h₂ _)
          (by rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega)))
      _ = M.B^20 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hb (by decide)

theorem advance {v : ℝ} (hi : 0 < i) (hv : v ∈ bank M A i) :
    Path 3 (bank M A (i+64)) 64 {v} := by
  rcases mem_union.mp hv with hv|hv
  · exact (((blend_track H.pos).run hi 64).start subset_union_left).finish
      (singleton_subset_iff.mpr hv)
  · obtain ⟨n,hn,hv⟩ := mem_biUnion.mp hv
    have ht := line_track H.pos H.stores.den_pos (H.label_size hn).1
    refine ((ht.run hi 64).start ?_).finish (singleton_subset_iff.mpr hv)
    exact fun _ hu => mem_union_right _ (mem_biUnion.mpr ⟨n,hn,hu⟩)


theorem clean (hb : bank M A i ⊆ S) :
    Clean S (level M.Z (i+1)) (factors A M.B) := by
  refine ⟨level_pos H.pos _,by simp [factors,held_eq,regular],?_⟩
  intro m hm a b ha hb₁ hb₂
  have hd := H.stores.den_pos
  have he : mark (level M.Z (i+1)) (m*a+b) =
      line M.Z A.den ((m*a+b)*A.den) (i+1) := by
    unfold line mark
    rw [Nat.cast_mul]
    field_simp
  rw [he]
  exact hb (mem_union_right _ (mem_biUnion.mpr
    ⟨_,mask_mem hm ha hb₁ hb₂,mem_insert_self ..⟩))

omit H in
theorem special (hb : bank M A i ⊆ S) (hn : n*65536 ∈ labels A M.B) :
    (n:ℝ)*A.spacing (level M.Z (i+1)) ∈ S := by
  have he : (n:ℝ)*A.spacing (level M.Z (i+1)) =
      line M.Z A.den (n*65536) (i+1) := by
    unfold line Archive.spacing mark
    rw [Nat.cast_mul]
    ring
  rw [he]
  exact hb (mem_union_right _ (mem_biUnion.mpr ⟨_,hn,mem_insert_self ..⟩))

theorem deck (hb : bank M A i ⊆ S)
    (ho : code M.B (level M.Z (i+1)) (level M.Z i) (word 1) ⊆ S) :
    Deck M A S (level M.Z (i+1)) (level M.Z i) (factors A M.B) where
  clean := H.clean hb
  reg := by
    rw [factors,held_eq]
    exact (subset_insert ..).trans (subset_insert ..)
  large := by exact_mod_cast H.large
  posZ := H.pos
  room := room H.pos _
  posJ := level_pos H.pos _
  step := next_le H.pos _
  one := ho
  stores := H.stores
  sized := H.sized
  low := by simp [factors,held_eq]
  high := by simp [factors,held_eq]
  address := special hb (by simp [labels])
  table := special hb (by simp [labels])

end Config

end ShortGCD.FixedRegister.Pulses
