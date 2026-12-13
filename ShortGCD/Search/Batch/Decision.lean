module

public import ShortGCD.Search.Play
public import ShortGCD.Search.Query

@[expose] public section

/-! # Finite search trees with either set of observations
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Batch

open Query Function

/-- A finite decision tree. The first k locations already hold values
when this subtree is entered. The only unbounded leaf is Euclid on the
two original inputs. The order branch is available only for w = 0. -/
inductive Tree (w : ℕ) : ℕ → Type
  | ret {k} (i : Fin k) : Tree w k
  | mod {k} (i j : Fin k) (t : Tree w (k+1)) : Tree w k
  | test {k} (i : Fin k) (t f : Tree w k) : Tree w k
  | lt {k} (hw : w = 0) (i j : Fin k) (t f : Tree w k) : Tree w k
  | euclid {k} : Tree w k

inductive Exec {w : ℕ} : {k : ℕ} → Tree w k → Store → ℕ → ℕ → Prop
  | ret {k} (i : Fin k) (s) : Exec (.ret i : Tree w k) s 0 (s i)
  | mod {k c z} {s : Store} {i j : Fin k} {t : Tree w (k+1)} : 0 < s j →
      Exec t (update s k (s i % s j)) c z → Exec (.mod i j t) s (c+1) z
  | yes {k c z} {s : Store} {i : Fin k} {t f : Tree w k} :
      s i = 0 → Exec t s c z → Exec (.test i t f) s c z
  | no {k c z} {s : Store} {i : Fin k} {t f : Tree w k} :
      s i ≠ 0 → Exec f s c z → Exec (.test i t f) s c z
  | left {k c z} {s : Store} {i j : Fin k} {t f : Tree w k} {hw : w = 0} :
      s i < s j → Exec t s c z → Exec (.lt hw i j t f) s c z
  | right {k c z} {s : Store} {i j : Fin k} {t f : Tree w k} {hw : w = 0} :
      s j ≤ s i → Exec f s c z → Exec (.lt hw i j t f) s c z
  | euclid {k} (s : Store) : Exec (.euclid : Tree w k) s
      (TotalGuess.divisions (s 0) (s 1)) (Nat.gcd (s 0) (s 1))

variable {w k c z : ℕ} {s : Store} {q : Tree w k}

/-- In the zero-test case the decision trees are ordinary register
blocks with a fixed tail call to Euclid. -/
def block : {k : ℕ} → Tree 1 k → Deterministic.Block
  | _,.ret i => .ret i
  | k,.mod i j t => .mod k i j (block t)
  | _,.test i t f => .test i (block t) (block f)
  | _,.lt hw _ _ _ _ => nomatch hw
  | _,.euclid => .again

theorem Exec.compile {q : Tree 1 k} (e : Exec q s c z) :
    Play fallback (block q) s c z := by
  induction e with
  | ret => exact .ret ..
  | mod hp _ ih => exact .mod hp ih
  | yes hp _ ih => exact .yes hp ih
  | no hp _ ih => exact .no hp ih
  | left => contradiction
  | right => contradiction
  | euclid => exact .again (ordinary _)

end Batch

end ShortGCD.Search
