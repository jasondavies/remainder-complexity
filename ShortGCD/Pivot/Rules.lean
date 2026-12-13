module

public import ShortGCD.Packed.Prime

@[expose] public section

/-! # Reversible descriptions for Euclidean steps with multipliers
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

abbrev State := ℕ × ℕ
abbrev Entry := ℕ × ℕ

def Valid (p : State) := 0 < p.2 ∧ p.2 < p.1

/-- An entry consists of a multiplier and a label. A single decoder
must recover the reduced old state from the two outputs, the entry,
the common divisor and the residue used by the multiplier. -/
structure Rules where
  stretch : ℕ
  menu : State → Finset Entry
  read : State → Entry → ℕ → ℕ → State

def Rules.Fits (R : Rules) (J : ℕ) : Prop :=
  1 ≤ R.stretch ∧ R.stretch ≤ J ∧ ∀ q, #(R.menu q) ≤ J ∧
    ∀ e ∈ R.menu q, 0 < e.1 ∧ e.1 ≤ 2^J

namespace Rules

structure Code (R : Rules) (p q : State) (e : Entry) (f : ℕ) : Prop where
  avail : e ∈ R.menu q
  factor : f ∈ e.1.divisors
  small : f * q.2 < q.1
  read : ∃ v < q.1, (e.1 / f * v) % q.1 = q.2 ∧
    R.read q e f v = (p.1 % p.2, p.2)

/-- A backward condition. No algorithm for selecting the entry, or
even for evaluating the decoder, is imposed. -/
structure Step (R : Rules) (p q : State) : Prop where
  before : Valid p
  after : Valid q
  size : q.1 ≤ R.stretch * p.2
  divides : p.1.gcd p.2 ∣ q.1.gcd q.2
  code : ∃ e f, R.Code p q e f

/-- Reaching the unit value in at most the specified number of steps. -/
inductive Hits (R : Rules) : ℕ → State → Prop
  | done {p n} : Valid p → p.2 = 1 → Hits R n p
  | step {p q n} : Step R p q → Hits R n q → Hits R (n+1) p

variable {R : Rules} {p q p' : State} {n f : ℕ} {e : Entry}

lemma Hits.valid (h : R.Hits n p) : Valid p := by
  cases h with
  | done h _ => exact h
  | step s _ => exact s.before

lemma Hits.coprime (h : R.Hits n p) : p.1.Coprime p.2 := by
  induction h with
  | done _ he => simp [he]
  | @step p q _ s _ ih =>
    have hd := s.divides
    rw [show q.1.gcd q.2 = 1 from ih] at hd
    exact Nat.dvd_one.mp hd

lemma Code.unique (h : R.Code p q e f) (h' : R.Code p' q e f)
    (hc : q.1.Coprime q.2) (hr : p.1 / p.2 = p'.1 / p'.2) : p = p' := by
  obtain ⟨v,hv,hz,hu⟩ := h.read
  obtain ⟨v',hv',hz',hu'⟩ := h'.read
  have he : q.1.gcd (e.1 / f) = 1 := by
    have hc' : q.1.Coprime (e.1 / f * v) := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,hz,Nat.gcd_comm]
      exact hc
    exact (Nat.coprime_mul_iff_right.mp hc').1
  have hm : (e.1 / f * v) ≡ (e.1 / f * v') [MOD q.1] := hz.trans hz'.symm
  obtain rfl := (hm.cancel_left_of_coprime he).eq_of_lt_of_lt hv hv'
  have hl := hu.symm.trans hu'
  have hy : p.2 = p'.2 := (Prod.mk.inj hl).2
  refine Prod.ext ?_ hy
  calc
    _ = p.2 * (p.1 / p.2) + p.1 % p.2 := (Nat.div_add_mod ..).symm
    _ = p'.2 * (p'.1 / p'.2) + p'.1 % p'.2 := by rw [hr,(Prod.mk.inj hl).1,hy]
    _ = _ := Nat.div_add_mod ..

end Rules

end ShortGCD.Pivot
