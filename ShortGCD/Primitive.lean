module

public import Mathlib

@[expose] public section

/-! # A standalone statement of the fast gcd theorem

See `ShortGCD.Acceleration.primitive_counterexample` for the proof.
The program is a finite table. Its only data operation is partial
remainder. The fuel bounds execution from outside and cannot be read
by the program. Each instruction, including a halt, uses one unit.
-/

namespace ShortGCD.Primitive

inductive Instruction (k : ℕ) (ι : Type) where
  | halt (i : Fin k)
  | branch (i : Fin k) (yes no : ι)
  | rem (dst x y : Fin k) (next : ι)

abbrev Store (k : ℕ) := Fin k → Option ℕ

variable {k : ℕ} {ι : Type}

/-- Initialise registers 0 and 1. Any other register may be undefined. -/
def initial (a b : ℕ) (scratch : Store k) : Store k := fun i =>
  if i.val = 0 then some a else if i.val = 1 then some b else scratch i

/-- A timeout, an uninitialised read or a zero divisor gives no result. -/
def run (P : ι → Instruction k ι) : ℕ → ι → Store k → Option ℕ
  | 0, _, _ => none
  | fuel+1, l, s =>
    match P l with
    | .halt i => s i
    | .branch i yes no =>
      match s i with
      | none => none
      | some v => run P fuel (if v = 0 then yes else no) s
    | .rem dst i j next =>
      match s i, s j with
      | some x, some y =>
        if y = 0 then none else run P fuel next (Function.update s dst (some (x % y)))
      | _, _ => none

def bits (u : ℕ) := Nat.log 2 u + 1

/-- One fixed table, starting at line 0. Its time bound is independent of
scratch contents. On positive inputs of reduced smaller bit length L the
cost is O(L/log L). At a zero input the integer bound applies even for
u = 0. The last clause spells out uniform sublogarithmic time. -/
def FastGCD : Prop :=
  ∃ k ≥ 2, ∃ n : ℕ, ∃ P : Fin (n+1) → Instruction k (Fin (n+1)), ∃ t : ℕ → ℕ → ℕ,
    (∀ a b scratch, run P (t a b) 0 (initial a b scratch) = some (Nat.gcd a b)) ∧
    (∃ B : ℕ, 0 < B ∧ ∀ a b u : ℕ, min a b ≤ u * Nat.gcd a b →
      bits (bits u) * t a b ≤ B * bits u) ∧
    (∀ r : ℝ, 0 < r → ∃ A : ℕ, ∀ a b : ℕ, A ≤ a → 0 < b →
      (t a b : ℝ) < r * Real.logb 2 a)

end ShortGCD.Primitive
