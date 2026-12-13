module

public import ShortGCD.Packed.Schedule
public import ShortGCD.WordRate

@[expose] public section

/-! # Fixed alphabet, empty lookup archive and variable menu -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

def blank : Archive := ⟨1,0,0,1⟩

theorem blank_stores : blank.Stores 0 (fun _ => 0) :=
  ⟨by decide,⟨4,rfl⟩,by decide,by decide,by decide,by simp,by simp,by simp,by simp⟩

def basic (B U n : ℕ) : Finset ℕ :=
  {0,1,B,B/2,U,U^4,frequency n,previous n}

def extra (B k i j δ : ℕ) : Finset ℕ :=
  insert (δ*k) (insert (unitCoeff B k) (library blank B k i j))

def letters (B U n k i j δ : ℕ) :=
  basic B U n ∪ (extra B k i j δ).biUnion (digits B 160)

variable {M : Device} {B U k i j n δ a : ℕ}

theorem letters_card : #(letters B U n k i j δ) ≤ 2^80 := by
  have hb : #(basic B U n) ≤ 8 := by
    unfold basic
    repeat apply cons_card
    simp
  have hi : #(extra B k i j δ) ≤ 2^64+1+1 :=
    cons_card (cons_card library_card)
  exact (card_union_le ..).trans
    ((Nat.add_le_add hb (bi_card hi (fun _ _ => digits_card))).trans (by decide))

private theorem digits_bound {d : ℕ} {s : Finset ℕ} (hp : 0 < B)
    (ha : a ∈ s.biUnion (digits B d)) : a ≤ B := by
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp ha
  exact (digits_lt (a:=v) (d:=d) hp hv).le

private theorem digits_sub {d : ℕ} {s : Finset ℕ} (ha : a ∈ s) :
    digits B d a ⊆ s.biUnion (digits B d) :=
  fun _ ht => mem_biUnion.mpr ⟨_,ha,ht⟩

theorem letters_bound (hu : 0 < U) (hb : B = U^16)
    (hf : frequency n ≤ B) (ha : a ∈ letters B U n k i j δ) : a ≤ B := by
  have hp := (pow_pos hu 16).trans_eq hb.symm
  rcases mem_union.mp ha with ha|ha
  · have h₁ : U ≤ B := by rw [hb]; simpa using Nat.pow_le_pow_right hu (by decide : 1 ≤ 16)
    have h₂ : U^4 ≤ B := hb ▸ Nat.pow_le_pow_right hu (by decide)
    have h₃ : previous n ≤ frequency n := Nat.fib_mono (by omega)
    simp only [basic,mem_insert,mem_singleton] at ha
    omega
  exact digits_bound (s:=extra B k i j δ) (d:=160) hp ha

theorem letters_load (hb : 2 ≤ M.B)
    (hc : M.consts = letters M.B U n k i j δ)
    (ha : a ∈ extra M.B k i j δ) (hs : a ≤ M.B^156) : Loaded M 160 a := by
  refine ⟨lt_of_le_of_lt hs (Nat.pow_lt_pow_right hb (by decide)),?_⟩
  rw [hc]
  exact (digits_sub (B:=M.B) (d:=160) ha).trans subset_union_right

theorem choose_device {L : Menu} (hu : 0 < U) (hb : B = U^16)
    (hb' : 2^128 ≤ B) (he : 2^128 ∣ B) (hf : frequency n ≤ B)
    (hw : ∀ b ∈ L.items, b ≤ B^2)
    (hδ : L.phase ≤ 2*B) (halign : ∀ m ≤ n, Aligned L.phase m)
    (hv : Seed.Well blank B k (index n)) (hv' : Seed.Well blank B k j)
    (hr : Seed.Well blank B (B^128) (index n)) :
    ∃ M : Device, M.B = B ∧ basic B U n ⊆ M.consts ∧
      Kit M blank k (index n) j ∧ Equipped M blank L n ∧
      Reading.Ready M ∧ Timed M n ∧ Refill M L k := by
  let M : Device := ⟨B,1,letters B U n k (index n) j L.phase,0,fun _ => 0⟩
  have hp : 2 ≤ B := le_trans (by decide) hb'
  have hb₀ : 0 < B := by omega
  have hc : basic B U n ⊆ M.consts := subset_union_left
  have hs : blank.Sized B := ⟨hb₀,dvd_trans (by decide : blank.den ∣ 2^128) he,hb₀⟩
  have G : Config M blank := by
    refine ⟨blank_stores,hs,hb',zero_lt_one,?_,hc (by simp [basic])⟩
    intro a ha
    have hl : a ≤ B := letters_bound hu hb hf (k:=k) (i:=index n) (j:=j) (δ:=L.phase) ha
    exact fitting (hl.trans (by simpa using Nat.pow_le_pow_right hb₀ (show 1 ≤ 2 by decide)))
  have hd : #M.consts ≤ 2^80 := letters_card
  have hl (a : ℕ) (ha : a ∈ extra B k (index n) j L.phase) (ha' : a ≤ B^156) :
      Loaded M 160 a :=
    letters_load (U:=U) (n:=n) (k:=k) (i:=index n) (j:=j) (δ:=L.phase) hp rfl ha ha'
  refine ⟨M,rfl,hc,⟨G,hd,hv,hv',hr,fun a ha => hl _ (mem_insert_of_mem (mem_insert_of_mem ha))⟩,
    ⟨G,hd,hf,hw,fun m hm _ _ => halign m hm⟩,
    ⟨hb',dvd_trans (by decide : 2 ∣ 2^128) he,hc (by change B/2 ∈ _; simp [basic]),G.one⟩,
    ⟨hc (by simp [basic]),hc (by simp [basic])⟩,
    hδ,hl _ (mem_insert_self ..) ?_,hl _ (mem_insert_of_mem (mem_insert_self ..)) ?_⟩
  · have h : L.phase ≤ B^2 := hδ.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hp)
    exact (Nat.mul_le_mul h hv.head).trans
      (by rw [←pow_add]; exact Nat.pow_le_pow_right hb₀ (by decide))
  · exact ((Nat.div_le_self ..).trans hv.head).trans (Nat.pow_le_pow_right hb₀ (by decide))

end ShortGCD.Packed
