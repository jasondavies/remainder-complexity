module

public import ShortGCD.Bezout.Voting
public import ShortGCD.Bezout.Evidence

@[expose] public section

/-! # Choosing a positive coordinate and handling zero and empty inputs
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

open State

variable {n m k t : ℕ} {x : Row m} {z : State m} {p : Setting n} {table : Fin k → Row m}

/-- A zero sentinel makes the choice total even on the empty input. -/
abbrev Index (m : ℕ) := WithBot (Fin m)

def read (x : Row m) (i : Index m) : ℕ :=
  match (show Option (Fin m) from i) with
  | none => 0
  | some j => x j

def rank (x : Row m) (i : Index m) := mark (read x i ≤ 0)

def pivot (x : Row m) := first (rank x)

def base (x : Row m) := read x (pivot x)

theorem picked {i : Fin m} (h : pivot x = (i : Index m)) : 0 < x i := by
  have he := (first_iff (rank x) (↑i)).mp h
  have ht := he.2 ⊥ (WithBot.bot_lt_coe i)
  by_contra! hn
  simp [rank,read,mark,hn] at ht

lemma no_pivot (h : pivot x = ⊥) : ∀ i, x i = 0 := by
  intro i
  have he := first_le (rank x) (↑i)
  rw [←show pivot x = first (rank x) from rfl,h] at he
  by_contra hh
  simp [rank,mark,read,hh] at he

theorem base_lt (hx : Fits n x) : base x < 2^n := by
  unfold base
  cases pivot x with
  | none => exact pow_pos (by decide) _
  | some i => exact hx i

/-- State after any number of rounds, with the pivot chosen from the data. -/
def state (p : Setting n) (x : Row m) (r : Fin k → Row m) (t : ℕ) :=
  run p.T (base x) x r t (start (base x))

theorem on_input {i : Fin m} (h : pivot x = (i : Index m)) (p : Setting n)
    (table : Fin k → Row m) (t : ℕ) :
    Valid (x i) x (state p x table t) := by
  unfold state base
  rw [h]
  exact (run_bounds (begin_run (picked h)) p.T table t).1

lemma trivial_step (h : ∀ i, x i = 0) (T : ℕ) (table : Fin k → Row m) :
    advance T 0 x table (start 0) = start 0 := by
  let f (i : Label k) := score 0 (offer T 0 x table (start 0) i)
  have he (i) : f i = 1 := by
    cases i with
    | none => rfl
    | some j => simp [f,score,offer,tryRow,cut,form,h]
  have ht : first f = ⊥ := by
    apply (first_iff f _).mpr
    simp [he]
  change offer T 0 x table (start 0) (first f) = _
  rw [ht]
  rfl

theorem on_zero (h : pivot x = ⊥) (p : Setting n) (table : Fin k → Row m) (t : ℕ) :
    state p x table t = start 0 := by
  have hb : base x = 0 := by unfold base; rw [h]; rfl
  unfold state
  rw [hb]
  induction t with
  | zero => rfl
  | succ t ih => rw [run,trivial_step (no_pivot h),ih]

theorem bounded_state (hx : Fits n x) (p : Setting n) (table : Fin k → Row m) (t : ℕ) :
    (state p x table t).w < 2^n ∧ Fits n (state p x table t).u := by
  cases hi : pivot x with
  | none =>
    rw [on_zero hi]
    exact ⟨pow_pos (by decide) _,fun _ => pow_pos (by decide) _⟩
  | some i =>
    have hv := on_input hi p table t
    exact ⟨hv.bounded.trans_lt (hx i),fun j => (hv.coeffs j).trans (hx i)⟩

end ShortGCD.Bezout
