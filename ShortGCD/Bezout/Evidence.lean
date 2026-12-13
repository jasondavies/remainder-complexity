module

public import ShortGCD.Bezout.Descent

@[expose] public section

/-! # Small signed coefficients and exact success and failure guarantees
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

open State
variable {n m k L b d D T r s g H a : ℕ} {x u v : Row m}

variable {p : Setting n} {i : Fin m} {table : Fin k → Row m}

def result (p : Setting n) (x : Row m) (i : Fin m) (table : Fin k → Row m) :=
  run p.T (x i) x table p.rounds (start (x i))

def weight (x : Row m) (i : Fin m) (z : State m) (j : Fin m) : ℤ :=
  (z.u j : ℤ) + if j = i then 1 - (correction (x i) x z : ℤ) else 0

theorem combination {z : State m} (h : Valid (x i) x z) :
    ∑ j, (x j : ℤ)*weight x i z j = z.w := by
  have he : (x i : ℤ) + ∑ j, (x j : ℤ) * z.u j =
      (z.w : ℤ) + (x i : ℤ)*correction (x i) x z := by
    exact_mod_cast (show x i + ∑ j, x j * z.u j =
      z.w + x i*correction (x i) x z from identity h)
  simp only [weight,mul_add,sum_add_distrib,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true]
  linarith

theorem weight_bound {z : State m} (h : Valid (x i) x z) (hx : Fits n x) (j : Fin m) :
    |weight x i z j| ≤ (1+m*2^n : ℕ) := by
  have hc := size h hx
  have hj := (h.coeffs j).trans (hx i)
  have hm : 2^n ≤ m*2^n := Nat.le_mul_of_pos_left _ (by have := i.isLt; omega)
  unfold weight
  rw [abs_le]
  split <;> omega

def Certificate (x : Row m) (i : Fin m) (n : ℕ) (z : State m) :=
  z.w = gcd x ∧ (∑ j, (x j : ℤ)*weight x i z j = gcd x) ∧
    ∀ j, |weight x i z j| ≤ (1+m*2^n : ℕ)

/-- An unsuccessful computation cannot report an incorrect answer. -/
theorem verification (p : Setting n) (hx : Fits n x) (hi : 0 < x i) (table : Fin k → Row m) :
    accepts x (result p x i table) ↔ Certificate x i n (result p x i table) := by
  have hz := (run_bounds (begin_run hi) p.T table p.rounds).1
  rw [result,accepts_iff hz]
  exact ⟨fun he => ⟨he,(combination hz).trans (by rw [he]),weight_bound hz hx⟩, And.left⟩

def Works (p : Setting n) (table : Fin k → Row m) :=
  ∀ (x : Row m), Fits n x → ∀ i, 0 < x i → Certificate x i n (result p x i table)

theorem works (h : p.universal table) : Works p table := by
  intro x hx i hi
  apply (verification p hx hi table).mp
  rw [result,accepts_iff (run_bounds (begin_run hi) p.T table p.rounds).1]
  exact completed (begin_run hi) hx (hx i) h

theorem few_failures (p : Setting n) (m s : ℕ) :
    2^s*#{r ∈ p.samples m s | ¬ Works p r} ≤ #(p.samples m s) := by
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (p.failure m s)
  intro r hr
  obtain ⟨hl,hb⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨hl,hb ∘ works⟩

theorem table_size (p : Setting n) (m s : ℕ) :
    p.count m s ≤ 16*n*(n*(m+1)+s) := by
  unfold Setting.count
  exact Nat.mul_le_mul_right _ (by have := p.cost.2; omega)

/-- For all arities and requested error exponents the same number of rounds suffices. -/
theorem parallel_bezout (hn : 0 < n) :
    ∃ p : Setting n, Fast p ∧ ∀ m s : ℕ, 0 < s →
      p.count m s ≤ 16*n*(n*(m+1)+s) ∧
      2^s * #{r ∈ p.samples m s | ¬ Works p r} ≤ #(p.samples m s) ∧
      ∃ r ∈ p.samples m s, Works p r := by
  obtain ⟨p,hp⟩ := configure hn
  refine ⟨p,hp,fun m s hs => ⟨table_size p m s,few_failures p m s,?_⟩⟩
  obtain ⟨r,hr,ht⟩ := p.exists_table m hs
  exact ⟨r,hr,works ht⟩

end ShortGCD.Bezout
