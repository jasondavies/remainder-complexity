module

public import ShortGCD.Counting.Rank

@[expose] public section

/-! # Recovering a missing divisor

For a fixed dividend and a smaller positive remainder, the possible
divisors lie in the divisor set of their difference. Record the rank
there or the pair of a dyadic scale and the rank at that scale.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

namespace Divisor

def scale (y z : ℕ) := Nat.log 2 (y / z)

/-- With local ranks off, every eligible divisor has the same label 0. -/
def band (localRank : Bool) (y z : ℕ) :=
  if localRank then scale y z else 0

def choices (x z : ℕ) (localRank : Bool) (j : ℕ) :=
  (x-z).divisors.filter fun d => z < d ∧ band localRank d z = j

/-- Zero-based rank in increasing numerical order. -/
noncomputable def place (x y z : ℕ) (localRank : Bool) :=
  Rank.index (choices x z localRank (band localRank y z)) (fun _ => 0) y

variable {x y z y' : ℕ} {b : Bool}

lemma mem (h : y < x) (hp : 0 < y) (he : x % y = z) :
    y ∈ choices x z b (band b y z) := by
  have hlt : z < y := he ▸ Nat.mod_lt _ hp
  have hs := Nat.mod_add_div x y
  rw [he] at hs
  refine mem_filter.2 ⟨Nat.mem_divisors.2 ⟨⟨x / y, by omega⟩, by omega⟩, hlt, rfl⟩

theorem recover (h : y < x) (hp : 0 < y) (he : x % y = z)
    (h' : y' < x) (hp' : 0 < y') (he' : x % y' = z)
    (hb : band b y z = band b y' z) (hr : place x y z b = place x y' z b) : y = y' := by
  unfold place at hr
  have hy := mem (b := b) h hp he
  rw [hb] at hy hr
  exact Rank.index_inj hy (mem h' hp' he') hr

lemma interval (hy : z < y) (hz : 0 < z) :
    2 ^ scale y z * z ≤ y ∧ y < 2 ^ (scale y z + 1) * z := by
  have h := Nat.div_pos hy.le hz
  exact ⟨(Nat.le_div_iff_mul_le hz).1 (Nat.pow_log_le_self 2 h.ne'),
    (Nat.div_lt_iff_lt_mul hz).1 (Nat.lt_pow_succ_log_self (by decide) _)⟩

end Divisor
end ShortGCD.Counting
