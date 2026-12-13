module

public import ShortGCD.Counting.Joint

@[expose] public section

/-! # Finite bounds on low-cost descriptions

Each grid denominator admits at most count(k,Y) hits with a cheap joint
description. Over a whole box of side X, the dependence on the number
of records improves to its square root.
-/

open Finset
open scoped Classical
open ShortGCD.Modulus.Transfer

namespace ShortGCD.Counting

variable {k X Y : ℕ} {G : Finset Point}

theorem rankin (k : ℕ) (hY : 0 < Y) :
    (count k Y : ℝ) ≤ flags k * ((limit k Y : ℝ) *
      (Real.exp 1 * (1 + Real.log (limit k Y) / slots k)) ^ slots k) := by
  have hlim : 2 ≤ limit k Y := by
    unfold limit
    have hh : 1 ≤ 8 ^ k * Y := by exact Nat.succ_le_iff.2 (by positivity)
    rw [mul_assoc]
    omega
  rw [count, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (card_smallTuples_rankin (by unfold slots; omega) hlim)
    (Nat.cast_nonneg _)

namespace Graph

theorem joint_fixed (g : Graph k) (hG : ∀ x ∈ G, Box X x) (Y a : ℕ) :
    ((g.cheap G Y).filter fun x => x.1 = a).card ≤ count k Y := by
  obtain ⟨R⟩ := g.encoding hG Y
  exact (R.fixed (fun x h => hG x (mem_cheap.1 h).1) a).trans_eq (card_records k Y)

theorem joint_box (g : Graph k) (hG : ∀ x ∈ G, Box X x) (Y : ℕ) :
    (g.cheap G Y).card ≤ 15 * X * ((count k Y).sqrt + 1) := by
  obtain ⟨R⟩ := g.encoding hG Y
  refine R.bound (fun x h => hG x (mem_cheap.1 h).1) (by omega) ?_
  rw [card_records]
  exact (Nat.lt_succ_sqrt _).le

/-- A family can share the same arithmetic estimate. Only the number
of records under the square root is multiplied by the size of the family. -/
theorem joint_family {ι : Type} (I : Finset ι) (g : ι → Graph k)
    (hG : ∀ x ∈ G, Box X x) (Y : ℕ) :
    (I.biUnion fun i => (g i).cheap G Y).card ≤
      15 * X * ((I.card * count k Y).sqrt + 1) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i0, _⟩
  · simp
  let S := I.biUnion fun i => (g i).cheap G Y
  let R := fun i => Classical.choice ((g i).encoding hG Y)
  have hsel : ∀ x ∈ S, ∃ i ∈ I, x ∈ (g i).cheap G Y := fun _ h => mem_biUnion.1 h
  choose f hf hf' using hsel
  let j : Point → ι := fun x => if h : x ∈ S then f x h else i0
  have hj : ∀ x ∈ S, j x ∈ I ∧ x ∈ (g (j x)).cheap G Y := by
    intro x hx
    simpa only [j, hx, ↓reduceDIte] using And.intro (hf x hx) (hf' x hx)
  have hs : ∀ x ∈ S, Box X x := fun x h => hG x (mem_cheap.1 (hj x h).2).1
  have hrecord : Nonempty (Recording S (I ×ˢ records k Y)) := by
    refine ⟨⟨fun x => (j x, (R (j x)).code x), fun x => (R (j x)).form x, ?_, ?_, ?_⟩⟩
    · exact fun x h => mem_product.2 ⟨(hj x h).1, (R _).mem _ (hj x h).2⟩
    · exact fun x h => (R _).holds _ (hj x h).2
    · intro x hx y hy he
      simp only [Prod.mk.injEq] at he
      have hy' := (hj _ hy).2
      obtain ⟨he, he'⟩ := he
      rw [← he] at he' hy' ⊢
      exact (R _).agree _ (hj _ hx).2 _ hy' he'
  obtain ⟨A⟩ := hrecord
  refine A.bound hs (by omega) ?_
  rw [card_product, card_records]
  exact (Nat.lt_succ_sqrt _).le

end Graph
end ShortGCD.Counting
