module

public import ShortGCD.Acceleration.Pivot

@[expose] public section

/-! # Counting mass in intervals that may overlap

A clipped linear function records the mass covered up to a given
coordinate. Adding these functions overestimates the covered mass,
which suffices for the estimates below.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset Deterministic.Initialization
open scoped Classical

variable {A : Finset ℕ} {f r : ℕ → ℕ} {m n i u v : ℕ}


def clip (u v x : ℕ) := min v (x-u)
def allowance (A : Finset ℕ) (f r : ℕ → ℕ) (x : ℕ) := ∑ i ∈ A, clip (f i) (r i) x

theorem clip_mono (u v : ℕ) : Monotone (clip u v) :=
  fun x y h => by unfold clip; omega

theorem allowance_mono (A : Finset ℕ) (f r : ℕ → ℕ) : Monotone (allowance A f r) :=
  fun _ _ h => sum_le_sum fun _ _ => clip_mono _ _ h

theorem allowance_le (A : Finset ℕ) (f r : ℕ → ℕ) (x : ℕ) :
    allowance A f r x ≤ ∑ i ∈ A, r i :=
  sum_le_sum fun _ _ => min_le_left _ _

theorem allowance_growth (hi : i ∈ A) (hf : f i ≤ m) (h : m ≤ n) (hr : n ≤ f i+r i) :
    allowance A f r m + (n-m) ≤ allowance A f r n := by
  have he : clip (f i) (r i) m + (n-m) = clip (f i) (r i) n := by unfold clip; omega
  have hs := allowance_mono (A.erase i) f r h
  unfold allowance at *
  rw [← add_sum_erase A _ hi,← add_sum_erase A (fun j => clip (f j) (r j) n) hi]
  omega

theorem allowance_const (A : Finset ℕ) (f : ℕ → ℕ) (r x : ℕ) :
    allowance A f (fun _ => r) x ≤ #A*r := by
  simpa only [sum_const,smul_eq_mul] using allowance_le A f (fun _ => r) x


theorem clip_growth (hu : u ≤ m) (h : m ≤ n) (hv : n ≤ u+v) :
    clip u v m + (n-m) = clip u v n := by unfold clip; omega

theorem allowances (f r : ℕ → ℕ) (N m : ℕ) :
    allowance (range N) f r m ≤ mass r N := allowance_le ..

end ShortGCD.Acceleration
