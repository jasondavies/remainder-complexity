module

public import ShortGCD.Primitive

@[expose] public section

/-! # One-pass gcd on a nonempty stream

The first input is supplied in register 0. The only access to the rest
of the stream is `read`. Every read, including the final one, costs a step.
See `ShortGCD.Acceleration.streaming_gcd` for the construction.
-/

namespace ShortGCD.Streaming

open Primitive (bits Store)

inductive Instruction (k : ℕ) (ι : Type) where
  | read (ret dst : Fin k) (next : ι)
  | branch (i : Fin k) (yes no : ι)
  | rem (dst x y : Fin k) (next : ι)

variable {k : ℕ} {ι : Type}

/-- On a read, either store the next input and advance or return the
designated register at end of input. No length or index is supplied. -/
def run (P : ι → Instruction k ι) : ℕ → ι → Store k → List ℕ → Option ℕ
  | 0, _, _, _ => none
  | fuel+1, l, s, xs =>
    match P l with
    | .read i j next =>
      match xs with
      | [] => s i
      | x :: ys => run P fuel next (Function.update s j (some x)) ys
    | .branch i yes no =>
      match s i with
      | none => none
      | some v => run P fuel (if v = 0 then yes else no) s xs
    | .rem dst i j next =>
      match s i, s j with
      | some x, some y =>
        if y = 0 then none else run P fuel next (Function.update s dst (some (x % y))) xs
      | _, _ => none

/-- First positive input, or zero on the all-zero stream. -/
def first : ℕ → List ℕ → ℕ
  | a, [] => a
  | a, b :: xs => if a = 0 then first b xs else a

/-- One table and one register count for streams of every length.
If n is the total number of entries and L the bit length of the ratio
of the first positive input to the final gcd, the bound is
O(n + L / log(2 + L/n)). For all-zero inputs take u = 1. -/
def FastGCD : Prop :=
  ∃ k ≥ 2, ∃ ι : Type, Finite ι ∧ ∃ (P : ι → Instruction k ι) (start : ι)
    (t : ℕ → List ℕ → ℕ) (C : ℕ), 0 < C ∧
    (∀ a xs (s : Store k), (∀ i, i.val = 0 → s i = some a) →
      run P (t a xs) start s xs = some (xs.foldl Nat.gcd a)) ∧
    (∀ a xs u, first a xs ≤ u * xs.foldl Nat.gcd a →
      bits (bits u / (xs.length+1) + 1) * t a xs ≤ C * (bits u + (xs.length+1)))

end ShortGCD.Streaming
