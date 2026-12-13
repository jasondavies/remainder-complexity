module

public import ShortGCD.Counting.Geometry

@[expose] public section

/-! # How many pairs can share one affine constraint?

A record specifies an integral linear form taking the value 1 or 2.
Small second coefficients can be counted without using the record.
For large coefficients the first coordinates of hits must be spaced.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

structure Constraint where
  row : Row
  target : ℕ

namespace Constraint

def holds (F : Constraint) (x : Point) : Prop :=
  0 < F.target ∧ F.target ≤ 2 ∧ F.row.atPoint x = F.target

variable {F : Constraint} {x y : Point} {X T : ℕ}

lemma ne_zero (hx : Box X x) (h : F.holds x) : F.row.2 ≠ 0 := by
  intro h0
  obtain ⟨h1, h2, he⟩ := h
  rw [Row.atPoint, h0, zero_mul, add_zero] at he
  have hd : (x.1 : ℤ) ∣ F.target := ⟨F.row.1, he.symm.trans (mul_comm _ _)⟩
  exact Nat.not_dvd_of_pos_of_lt h1 (h2.trans_lt hx.1) (Int.ofNat_dvd.1 hd)

lemma fixed (hx : Box X x) (h : F.holds x) (h' : F.holds y) (ha : x.1 = y.1) : x = y := by
  have he := h.2.2.trans h'.2.2.symm
  rw [Row.atPoint, Row.atPoint, ha] at he
  exact Prod.ext ha (by exact_mod_cast mul_left_cancel₀ (ne_zero hx h) (add_left_cancel he))

/-- Equal short records, even when the coefficient of a is different. -/
lemma short {F' : Constraint} (h : F.holds x) (h' : F'.holds y)
    (ha : x.1 = y.1) (hv : F.row.2 = F'.row.2) (hw : F.target = F'.target)
    (hq : F.target * x.2 / x.1 = F'.target * y.2 / y.1) : x = y := by
  have h1 := h.2.2
  have h2 := h'.2.2
  rw [Row.atPoint, ha, hv, hw] at h1
  rw [Row.atPoint] at h2
  rw [ha, hw] at hq
  have hr : F'.target * x.2 ≡ F'.target * y.2 [MOD y.1] := by
    refine Nat.modEq_iff_dvd.2 ⟨F.row.1 * y.2 - F'.row.1 * x.2, ?_⟩
    push_cast
    linear_combination x.2 * h2 - y.2 * h1
  have hd := Nat.mod_add_div (F'.target * x.2) y.1
  rw [hr, hq, Nat.mod_add_div] at hd
  exact Prod.ext ha (mul_left_cancel₀ h'.1.ne' hd.symm)

/-- Equal records force a spacing of at least |v|/2 in the first
coordinate. The bucket indexed by floor(2a/T) is therefore injective
when |v| ≥ T. -/
lemma long (hx : Box X x) (h : F.holds x) (h' : F.holds y) (ht : 0 < T)
    (hT : T ≤ F.row.2.natAbs) (hq : 2 * x.1 / T = 2 * y.1 / T) : x = y := by
  have h1 := h.2.2
  have h2 := h'.2.2
  rw [Row.atPoint] at h1 h2
  have hdvd : F.row.2 ∣ (F.target : ℤ) * (x.1 - (y.1 : ℤ)) := by
    refine ⟨(x.1 : ℤ) * y.2 - (y.1 : ℤ) * x.2, ?_⟩
    linear_combination y.1 * h1 - x.1 * h2
  have hs : ((F.target : ℤ) * (x.1 - (y.1 : ℤ))).natAbs < T := by
    have hd := Nat.mod_add_div (2*x.1) T
    rw [hq] at hd
    have he := Nat.mod_add_div (2*y.1) T
    have hmx := Nat.mod_lt (2*x.1) ht
    have hmy := Nat.mod_lt (2*y.1) ht
    have hw : F.target = 1 ∨ F.target = 2 := by have := h.1; have := h.2.1; omega
    rcases hw with hw | hw <;> rw [hw] <;> omega
  have he := Nat.eq_zero_of_dvd_of_lt (Int.natAbs_dvd_natAbs.2 hdvd) (hs.trans_le hT)
  have hw : (F.target : ℤ) ≠ 0 := by exact_mod_cast h.1.ne'
  apply fixed hx h h'
  exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 (Int.natAbs_eq_zero.1 he)).resolve_left hw)

end Constraint

/-- Combine two known values without assuming the rows are independent. -/
noncomputable def combine (r s : Row) (u v : ℕ) : Constraint :=
  ⟨(u.gcdA v * r.1 + u.gcdB v * s.1, u.gcdA v * r.2 + u.gcdB v * s.2), u.gcd v⟩

lemma combine_holds {r s : Row} {x : Point} {u v : ℕ}
    (h : r.atPoint x = u) (h' : s.atPoint x = v)
    (hu : 0 < u) (hg : u.gcd v ≤ 2) : (combine r s u v).holds x := by
  refine ⟨Nat.gcd_pos_of_pos_left _ hu, hg, ?_⟩
  dsimp only [combine, Row.atPoint]
  rw [Nat.gcd_eq_gcd_ab, ← h, ← h']
  unfold Row.atPoint
  ring

end ShortGCD.Counting
