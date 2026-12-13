module

public import ShortGCD.Packed.Gates

@[expose] public section

/-! # Power-of-two normalization with two indexed selections -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {L : Menu} {S : Finset Item} {B U s R i n d : ℕ} {x y : ℝ}

def powers (s : ℕ) : Finset ℕ :=
  ((range s).image (fun a => 2^a)) ∪ ((range (s+1)).image (fun b => 2^(s*b)))

theorem powers_card (s : ℕ) : #(powers s) ≤ s+(s+1) :=
  (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (card_range _).le)
    (card_image_le.trans (card_range _).le))

theorem powers_bound (hs : 0 < s) (hb : B = 2^(s^2)) (hn : n ∈ powers s) : n ≤ B := by
  rcases mem_union.mp hn with hn|hn
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    rw [hb,sq]
    exact Nat.pow_le_pow_right (by decide) ((mem_range.mp ha).le.trans
      (Nat.le_mul_of_pos_left _ hs))
  · obtain ⟨b,hb',rfl⟩ := mem_image.mp hn
    rw [hb,sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left s
      (Nat.le_of_lt_succ (mem_range.mp hb')))

lemma Circuit.power (h1 : 1 ∈ M.consts) (hs : 0 < s) (hb : M.B = 2^(s^2))
    (hp : powers s ⊆ L.items) (hi : i ≤ s^2) :
    Circuit M L S 2 (word ↑(2^i:ℕ)) := by
  have hB : 0 < M.B := by rw [hb]; positivity
  have hB' : M.B ≤ M.B^2 := by simpa using Nat.pow_le_pow_right hB (by decide : 1 ≤ 2)
  have get (a : ℕ) (ha : a ∈ powers s) : Circuit M L S 1 (word a) :=
    Circuit.select h1 (hp ha) ((powers_bound hs hb ha).trans hB')
  have h₁ := get (2^(i%s)) (mem_union_left _ (mem_image_of_mem _ (mem_range.mpr (Nat.mod_lt i hs))))
  have hq : i/s ≤ s := by rw [sq] at hi; exact (Nat.div_le_div_right hi).trans_eq (Nat.mul_div_cancel _ hs)
  have h₂ := get (2^(s*(i/s))) (mem_union_right _ (mem_image_of_mem
    (fun b => 2^(s*b)) (mem_range.mpr (Nat.lt_succ_of_le hq))))
  have he : 2^(i%s) * 2^(s*(i/s)) = 2^i := by rw [← pow_add, Nat.mod_add_div]
  rw [← he]
  exact h₁.mul h₂ (by rw [he]; exact (Nat.pow_le_pow_right (by decide) hi).trans (hb ▸ hB'))

theorem normalize_power (hy : 1 ≤ y) (ht : y ≤ (U:ℝ)^3) (hu : U = 2^R) :
    ∃ i ≤ R*12, (U:ℝ)^12 ≤ (2:ℝ)^i*y ∧ (2:ℝ)^i*y ≤ 2*(U:ℝ)^12 := by
  have hu' : (1:ℝ) ≤ U := by rw [hu]; exact_mod_cast Nat.one_le_two_pow
  have hh : (U:ℝ)^12 ≤ (2:ℝ)^(R*12)*y := by
    rw [pow_mul]
    have he : (2:ℝ)^R = U := by rw [hu]; push_cast; rfl
    rw [he]
    exact le_mul_of_one_le_right (by positivity) hy
  have h : ∃ i : ℕ, (U:ℝ)^12 ≤ (2:ℝ)^i*y := ⟨R*12,hh⟩
  refine ⟨Nat.find h,Nat.find_min' h hh,Nat.find_spec h,?_⟩
  cases he : Nat.find h with
  | zero =>
    rw [pow_zero, one_mul]
    linarith [pow_le_pow_right₀ hu' (by decide : 3 ≤ 12)]
  | succ i =>
    have h₁ := lt_of_not_ge (Nat.find_min h (by omega : i < Nat.find h))
    rw [pow_succ]
    linarith

structure Arithmetic (M : Device) (L : Menu) (U : ℕ) : Prop where
  base : M.B = U^16
  large : 256 ≤ U
  one : 1 ∈ M.consts
  digit : U ∈ M.consts
  shift : U^4 ∈ M.consts
  powers : ∃ s R : ℕ, 0 < s ∧ U = 2^R ∧ M.B = 2^(s^2) ∧ R*12 ≤ s^2 ∧
    Packed.powers s ⊆ L.items

namespace Arithmetic

variable (H : Arithmetic M L U)
include H

theorem pos : 0 < U := lt_of_lt_of_le (by decide) H.large
theorem base_pos : 0 < M.B := (pow_pos H.pos 16).trans_eq H.base.symm
theorem real : (M.B:ℝ) = U^16 := by rw [H.base,Nat.cast_pow]
theorem two : (2:ℝ) ≤ U := by exact_mod_cast (le_trans (by decide : 2 ≤ 256) H.large)
theorem le : (1:ℝ) ≤ U := le_trans (by norm_num) H.two
theorem power_le {n : ℕ} (hn : n ≤ 16) : U^n ≤ M.B := by
  rw [H.base]
  exact Nat.pow_le_pow_right H.pos hn
theorem squared : M.B ≤ M.B^2 := by simpa using Nat.pow_le_pow_right H.base_pos (by decide : 1 ≤ 2)

theorem normalize (hy : 1 ≤ y) (ht : y ≤ (U:ℝ)^3) (S : Finset Item) :
    ∃ a : ℕ, 0 < a ∧ a ≤ U^12 ∧ (M.B:ℝ) ≤ (U:ℝ)^4*(a*y) ∧
      (U:ℝ)^4*(a*y) ≤ 5*M.B ∧ Circuit M L S 2 (word a) := by
  obtain ⟨s,R,hs,hu,hb,hr,hp⟩ := H.powers
  obtain ⟨i,hi,hl,ht⟩ := normalize_power hy ht hu
  refine ⟨2^i,by positivity,?_,?_,?_,Circuit.power H.one hs hb hp (hi.trans hr)⟩
  · rw [hu,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) hi
  · rw [H.real,show (U:ℝ)^16 = (U:ℝ)^4*U^12 by ring]
    push_cast
    gcongr
  · rw [H.real]
    push_cast
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (U:ℝ)^4),
      show 0 ≤ (U:ℝ)^16 by positivity]

end Arithmetic

end ShortGCD.Packed
