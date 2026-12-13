module

public import ShortGCD.Counting.Spacing

@[expose] public section

/-! # Counting records with a small affine target

For Z records the fixed-denominator bound is Z and the full-grid
bound is at most 15 X times any positive integer at least √Z.
There is no exceptional set to choose beforehand.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

variable {α : Type} {S : Finset Point} {D : Finset α} {X T : ℕ}

/-- A hit is assigned a record in a finite set. The record determines
one affine constraint with value one or two, possibly different for
each record. -/
structure Recording (S : Finset Point) (D : Finset α) where
  code : Point → α
  form : Point → Constraint
  mem : ∀ x ∈ S, code x ∈ D
  holds : ∀ x ∈ S, (form x).holds x
  agree : ∀ x ∈ S, ∀ y ∈ S, code x = code y → form x = form y

namespace Recording

theorem fixed (R : Recording S D) (hs : ∀ x ∈ S, Box X x) (a : ℕ) :
    (S.filter fun x => x.1 = a).card ≤ D.card := by
  refine card_le_card_of_injOn R.code (fun x hx => R.mem _ (mem_filter.1 hx).1) ?_
  intro x hx y hy he
  obtain ⟨hx, ha⟩ := mem_filter.1 hx
  obtain ⟨hy, hb⟩ := mem_filter.1 hy
  have h := R.holds y hy
  rw [← R.agree x hx y hy he] at h
  exact Constraint.fixed (hs x hx) (R.holds x hx) h (ha.trans hb.symm)

lemma short (R : Recording S D) (hs : ∀ x ∈ S, Box X x) (ht : 0 < T) :
    (S.filter fun x => (R.form x).row.2.natAbs < T).card ≤ 12 * X * T := by
  let B := Icc (1 : ℕ) X ×ˢ Icc (-(T : ℤ)) T ×ˢ Icc (1 : ℕ) 2 ×ˢ range 2
  have hB : B.card ≤ 12 * X * T := by
    simp only [B, card_product, Nat.card_Icc, Int.card_Icc, card_range, Nat.add_sub_cancel]
    rw [show ((T : ℤ) + 1 - -T).toNat = 2 * T + 1 by omega]
    norm_num
    nlinarith [Nat.mul_le_mul_left X ht]
  refine le_trans ?_ hB
  refine card_le_card_of_injOn (fun x : Point =>
    (x.1, (R.form x).row.2, (R.form x).target, (R.form x).target * x.2 / x.1)) ?_ ?_
  · intro x hx
    obtain ⟨hx, hv⟩ := mem_filter.1 hx
    obtain ⟨ha, hX, _, hba⟩ := hs x hx
    obtain ⟨hw1, hw2, _⟩ := R.holds x hx
    have h1 : 1 ≤ x.1 := by omega
    have h2 : (R.form x).row.2 ∈ Icc (-(T : ℤ)) T := mem_Icc.2 ⟨by omega, by omega⟩
    refine mem_product.2 ⟨mem_Icc.2 ⟨h1, hX⟩, mem_product.2 ⟨h2,
      mem_product.2 ⟨mem_Icc.2 ⟨hw1, hw2⟩, mem_range.2 ?_⟩⟩⟩
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    exact (Nat.mul_le_mul_right _ hw2).trans_lt (by omega)
  · intro x hx y hy he
    simp only [Prod.mk.injEq] at he
    exact Constraint.short (R.holds _ (mem_filter.1 hx).1) (R.holds _ (mem_filter.1 hy).1)
      he.1 he.2.1 he.2.2.1 he.2.2.2

lemma multiplicity (R : Recording S D) (hs : ∀ x ∈ S, Box X x) (ht : 0 < T) :
    (S.filter fun x => ¬ (R.form x).row.2.natAbs < T).card ≤ D.card * (2 * X / T + 1) := by
  rw [← card_range (2 * X / T + 1), ← card_product]
  refine card_le_card_of_injOn (fun x : Point => (R.code x, 2 * x.1 / T)) ?_ ?_
  · intro x hx
    have hx := (mem_filter.1 hx).1
    exact mem_product.2 ⟨R.mem _ hx, mem_range.2 (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.mul_le_mul_left 2 (hs x hx).2.1)))⟩
  · intro x hx y hy he
    obtain ⟨hx, hv⟩ := mem_filter.1 hx
    have hy := (mem_filter.1 hy).1
    have hh := R.holds y hy
    rw [← R.agree x hx y hy (congrArg Prod.fst he)] at hh
    exact Constraint.long (hs x hx) (R.holds x hx) hh ht (le_of_not_gt hv) (congrArg Prod.snd he)

lemma long (R : Recording S D) (hs : ∀ x ∈ S, Box X x) (ht : 0 < T)
    (htx : T ≤ X) (hD : D.card ≤ T * T) :
    (S.filter fun x => ¬ (R.form x).row.2.natAbs < T).card ≤ 3 * X * T := by
  have hB : D.card * (2 * X / T + 1) ≤ 3 * X * T := by
    have hsmall : T * (2 * X / T + 1) ≤ 3 * X := by
      rw [Nat.mul_add, mul_one]
      have := Nat.mul_div_le (2 * X) T
      omega
    calc D.card * (2 * X / T + 1)
        ≤ T * T * (2 * X / T + 1) := Nat.mul_le_mul_right _ hD
      _ = T * (2 * X / T + 1) * T := by ring
      _ ≤ 3 * X * T := Nat.mul_le_mul_right _ hsmall
  exact (R.multiplicity hs ht).trans hB

theorem bound (R : Recording S D) (hs : ∀ x ∈ S, Box X x) (ht : 0 < T)
    (hD : D.card ≤ T * T) : S.card ≤ 15 * X * T := by
  by_cases htx : T ≤ X
  · rw [← card_filter_add_card_filter_not (s := S) (fun x => (R.form x).row.2.natAbs < T)]
    exact (Nat.add_le_add (R.short hs ht) (R.long hs ht htx hD)).trans_eq (by ring)
  · have hsub : S ⊆ Icc 1 X ×ˢ range X := by
      intro x hx
      obtain ⟨ha, hX, _, hb⟩ := hs _ hx
      exact mem_product.2 ⟨mem_Icc.2 ⟨by omega, hX⟩, mem_range.2 (hb.trans_le hX)⟩
    refine le_trans (card_le_card hsub) ?_
    rw [card_product, Nat.card_Icc, card_range, Nat.add_sub_cancel]
    exact Nat.mul_le_mul (by omega) (le_of_not_ge htx)

end Recording
end ShortGCD.Counting
