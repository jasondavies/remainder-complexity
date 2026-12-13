module

public import ShortGCD.Counting.Geometry

@[expose] public section

/-! # Productive histories of remainder expressions

Record the entire ancestry of a node. Equal histories of a term give
the same integer coefficients, and their sets of inputs are intervals
in the ratio order. Equal results at distinct calls are permitted.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

inductive Expr where
  | a
  | b
  | rem (u v : Expr)

inductive Hist where
  | nil
  | call (s t : Hist) (q : ℕ)

namespace Expr

def depth : Expr → ℕ
  | a | b => 0
  | rem u v => max u.depth v.depth + 1

def val (x : Point) : Expr → ℕ
  | a => x.1
  | b => x.2
  | rem u v => u.val x % v.val x

def Strict (x : Point) : Expr → Prop
  | a | b => True
  | rem u v => u.Strict x ∧ v.Strict x ∧ 0 < v.val x ∧ v.val x < u.val x ∧
      0 < u.val x % v.val x

def hist (x : Point) : Expr → Hist
  | a | b => .nil
  | rem u v => .call (u.hist x) (v.hist x) (u.val x / v.val x)

def row (x : Point) : Expr → Row
  | a => (1,0)
  | b => (0,1)
  | rem u v => (u.row x).reduce (v.row x) (u.val x / v.val x)

noncomputable def cell (G : Finset Point) (u : Expr) (x : Point) :=
  G.filter fun y => u.Strict y ∧ u.hist y = u.hist x

variable {x y z : Point} {u v : Expr} {G : Finset Point}

lemma pos {X : ℕ} (hx : Box X x) (hu : u.Strict x) : 0 < u.val x := by
  cases u with
  | a => exact lt_trans (by decide : 0 < 2) hx.1
  | b => exact hx.2.2.1
  | rem u v => exact hu.2.2.2.2

lemma row_eq (he : u.hist x = u.hist y) : u.row x = u.row y := by
  induction u with
  | a | b => rfl
  | rem u v ihu ihv =>
    simp only [hist, Hist.call.injEq] at he
    simp only [row, ihu he.1, ihv he.2.1, he.2.2]

lemma eval_row (u : Expr) (x : Point) : (u.row x).atPoint x = u.val x := by
  induction u with
  | a | b => simp [row, val, Row.atPoint]
  | rem u v ihu ihv =>
    rw [row, Row.reduce_at, ihu, ihv, val]
    have h : ((u.val x % v.val x : ℕ) : ℤ) + (v.val x : ℤ) * (u.val x / v.val x : ℕ) = u.val x :=
      by exact_mod_cast Nat.mod_add_div (u.val x) (v.val x)
    linarith

@[simp] lemma mem_cell : y ∈ u.cell G x ↔ y ∈ G ∧ u.Strict y ∧ u.hist y = u.hist x :=
  mem_filter

lemma self (hx : x ∈ G) (hu : u.Strict x) : x ∈ u.cell G x := mem_cell.2 ⟨hx, hu, rfl⟩

lemma cell_eq (h : u.hist x = u.hist y) : u.cell G x = u.cell G y := by
  ext
  simp only [mem_cell, h]

lemma shared (h : z ∈ u.cell G x) (h' : z ∈ u.cell G y) : u.hist x = u.hist y :=
  (mem_cell.1 h).2.2.symm.trans (mem_cell.1 h').2.2

/-- Strict positivity of both pieces of the modulus cut expresses a
specified productive quotient, including the two strict endpoints. -/
lemma cut {a b q : ℕ} (hq : 1 ≤ q) :
    (0 < b ∧ b < a ∧ 0 < a % b ∧ a / b = q) ↔
      (0 < (a : ℤ) - q * b ∧ 0 < (b : ℤ) - ((a : ℤ) - q * b)) := by
  constructor
  · rintro ⟨hb, _, hr, rfl⟩
    have h : ((a % b : ℕ) : ℤ) + (b : ℤ) * (a / b : ℕ) = a := by exact_mod_cast Nat.mod_add_div a b
    have hlt : (a % b : ℕ) < b := Nat.mod_lt _ hb
    rw [mul_comm (b : ℤ)] at h
    omega
  · rintro ⟨h1, h2⟩
    have hb : 0 < b := by omega
    have hlo : q * b < a := by exact_mod_cast sub_pos.1 h1
    have hhi : a < (q + 1) * b := by
      rw [add_mul, one_mul]
      exact_mod_cast (show (a : ℤ) < q * b + b by linarith)
    have he := Nat.div_eq_of_lt_le hlo.le hhi
    have hmul : b ≤ q * b := Nat.le_mul_of_pos_left b hq
    refine ⟨hb, hmul.trans_lt hlo, ?_, he⟩
    have := Nat.mod_add_div a b
    rw [he, mul_comm b] at this
    omega

lemma cell_intervals {X : ℕ} (hG : ∀ x ∈ G, Box X x) (hu : u.Strict x) :
    Intervals G (u.cell G x) := by
  induction u with
  | a | b =>
    simp only [cell, Strict, hist, and_self, filter_true]
    exact ⟨Subset.rfl, fun _ _ _ _ _ h _ _ => h⟩
  | rem u v ihu ihv =>
    obtain ⟨hsu, hsv, hp, hlt, _⟩ := hu
    have hJ := inter_intervals (ihu hsu) (ihv hsv)
    let q := u.val x / v.val x
    have hq : 1 ≤ q := Nat.div_pos hlt.le hp
    let f := (u.row x).reduce (v.row x) q
    let g := (v.row x).reduce f 1
    have htest (y : Point) :
        y ∈ (rem u v).cell G x ↔
        y ∈ u.cell G x ∩ v.cell G x ∧ 0 < f.atPoint y ∧ 0 < g.atPoint y := by
      have hform (eu : u.hist y = u.hist x) (ev : v.hist y = v.hist x) :
          (0 < f.atPoint y ∧ 0 < g.atPoint y) ↔
            0 < v.val y ∧ v.val y < u.val y ∧ 0 < u.val y % v.val y ∧ u.val y / v.val y = q := by
        dsimp only [f, g]
        rw [← row_eq eu, ← row_eq ev, cut hq]
        simp only [Row.reduce_at, eval_row, Int.natCast_one, one_mul]
      simp only [mem_cell, mem_inter, Strict, hist, Hist.call.injEq]
      constructor
      · rintro ⟨hy, ⟨ha, hb, hc, hd, he⟩, eu, ev, ef⟩
        exact ⟨⟨⟨hy, ha, eu⟩, hy, hb, ev⟩, (hform eu ev).2 ⟨hc, hd, he, ef⟩⟩
      · rintro ⟨⟨⟨hy, ha, eu⟩, _, hb, ev⟩, hfg⟩
        obtain ⟨hc, hd, he, ef⟩ := (hform eu ev).1 hfg
        exact ⟨hy, ⟨ha, hb, hc, hd, he⟩, eu, ev, ef⟩
    refine ⟨fun a ha => (mem_cell.1 ha).1, ?_⟩
    intro a ha b hb y hy h1 h2
    obtain ⟨ha, ha1, ha2⟩ := (htest _).1 ha
    obtain ⟨hb, hb1, hb2⟩ := (htest _).1 hb
    have hpos : ∀ z ∈ G, 0 < z.1 := fun z hz => lt_trans (by decide : 0 < 2) (hG z hz).1
    apply (htest _).2
    refine ⟨hJ.2 _ ha _ hb _ hy h1 h2, ?_, ?_⟩
    · exact Row.middle (hpos _ (hJ.1 ha)) (hpos _ hy) (hpos _ (hJ.1 hb)) h1 h2 ha1 hb1
    · exact Row.middle (hpos _ (hJ.1 ha)) (hpos _ hy) (hpos _ (hJ.1 hb)) h1 h2 ha2 hb2

end Expr
end ShortGCD.Counting
