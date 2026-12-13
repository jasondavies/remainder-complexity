module

public import ShortGCD.Bezout.State
public import ShortGCD.Bezout.Tables
public import ShortGCD.Bezout.Choice

@[expose] public section

/-! # The same arithmetic round from the first step to the last
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

variable {n m k L b d D T r s g H a : ℕ} {x u v : Row m}

open State

variable {table : Fin k → Row m} {z : State m} {p : Setting n}

def factorOf (T : ℕ) (h : Bool) := if h then T else 1

def offer (T a : ℕ) (x : Row m) (table : Fin k → Row m) (z : State m) (i : Label k) :
    State m :=
  match (show Option (Fin k ×ₗ Bool) from i) with
  | none => z
  | some j => tryRow (factorOf T (ofLex j).2) a x (table (ofLex j).1) z

def score (a : ℕ) (z : State m) := if 0 < z.w then z.w else a+1

def advance (T a : ℕ) (x : Row m) (table : Fin k → Row m) (z : State m) : State m :=
  let f := offer T a x table z
  f (first (fun i => score a (f i)))

lemma advance_le (hz : Valid a x z) (T : ℕ) (table : Fin k → Row m) :
    (advance T a x table z).w ≤ z.w ∧ 0 < (advance T a x table z).w := by
  let f := offer T a x table z
  have hh : score a (advance T a x table z) ≤ score a z :=
    first_le (fun i => score a (f i)) ⊥
  have := hz.bounded
  rw [score,score,ite_eq_left hz.pos] at hh
  split at hh <;> omega

theorem valid (hz : Valid a x z) (T : ℕ) (table : Fin k → Row m) :
    Valid a x (advance T a x table z) := by
  have hu (i : Label k) (h : 0 < (offer T a x table z i).w) :
      Valid a x (offer T a x table z i) := by
    cases i with
    | none => exact hz
    | some j => exact update hz _ _ h
  exact hu (first (fun i => score a (offer T a x table z i))) (advance_le hz T table).2

lemma minimum (hz : Valid a x z) (i : Fin k) (h : Bool)
    (hp : 0 < cut (factorOf T h) z.w (form x (table i))) :
    (advance T a x table z).w ≤ cut (factorOf T h) z.w (form x (table i)) := by
  have he : score a (advance T a x table z) ≤
      score a (tryRow (factorOf T h) a x (table i) z) :=
    first_le (fun j => score a (offer T a x table z j)) (↑(toLex (i,h)))
  rwa [score,ite_eq_left (advance_le hz T table).2,score,ite_eq_left
    (show 0 < (tryRow (factorOf T h) a x (table i) z).w from hp)] at he

def run (T a : ℕ) (x : Row m) (table : Fin k → Row m) : ℕ → State m → State m
  | 0,z => z
  | t+1,z => run T a x table t (advance T a x table z)

theorem run_bounds (hz : Valid a x z) (T : ℕ) (table : Fin k → Row m) (t : ℕ) :
    Valid a x (run T a x table t z) ∧ (run T a x table t z).w ≤ z.w := by
  induction t generalizing z with
  | zero => exact ⟨hz,le_rfl⟩
  | succ t ih =>
    obtain ⟨hv,hl⟩ := ih (valid hz T table)
    exact ⟨hv,hl.trans (advance_le hz T table).1⟩

lemma run_add (T a : ℕ) (x : Row m) (table : Fin k → Row m) (t s : ℕ) (z : State m) :
    run T a x table (t+s) z = run T a x table s (run T a x table t z) := by
  induction t generalizing z with
  | zero => rw [zero_add]; rfl
  | succ t ih => rw [Nat.succ_add,run,run,ih]

end ShortGCD.Bezout
