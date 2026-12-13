module

public import ShortGCD.Bezout.Parameters
public import ShortGCD.Bezout.Translations
public import ShortGCD.Bezout.Cancellation

@[expose] public section

/-! # One random table works at every intermediate value on every input
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

open Deterministic

variable {n m k L b d D T r s g H a : ℕ} {x u v : Row m}

def width (n m : ℕ) := n+bitLength m+1

def extent (n m : ℕ) := 2^width n m

def tests (n m : ℕ) :=
  (range (2^n) ×ˢ box m (2^n)).filter fun t =>
    2 ≤ t.1 ∧ ∃ u : Row m, form t.2 u ≡ 1 [MOD t.1]

lemma card_tests (n m : ℕ) : #(tests n m) ≤ 2^(n*(m+1)) := by
  apply (card_filter_le _ _).trans
  rw [card_product,card_range,card_box,← pow_mul,← pow_add,add_comm n (n*m),
    ← Nat.mul_succ]

lemma enough (hb : b < 2^n) (m : ℕ) : 2*m*b ≤ extent n m := by
  have he : m ≤ 2^(bitLength m) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  rw [extent,width,pow_succ,pow_add,mul_comm _ 2,mul_comm 2 m,mul_assoc,
    mul_comm 2 b,← mul_assoc,mul_comm m b,mul_comm 2 (2^n*2^bitLength m)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hb.le he)

namespace Setting

variable (p : Setting n)

def count (m s : ℕ) := 8*p.D*(n*(m+1)+s)

def prizes (b : ℕ) := if 2*p.T ≤ b then targets p.T b p.d else targets 1 b 1

lemma prizes_range (b : ℕ) : p.prizes b ⊆ range b := by
  unfold prizes
  split <;> exact filter_subset _ _

lemma prizes_card (hb : 2 ≤ b) : b ≤ 4*p.D * #(p.prizes b) := by
  unfold prizes
  split
  · exact targets_large p.pos (by assumption) p.dense
  · exact (targets_small hb).trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ p.cost.1))

def accepted (t : ℕ × Row m) := hits (extent n m) t.1 t.2 (p.prizes t.1)

theorem abundance {t : ℕ × Row m} (ht : t ∈ tests n m) :
    p.accepted t ⊆ box m (extent n m) ∧
      #(box m (extent n m)) ≤ 8*p.D * #(p.accepted t) := by
  obtain ⟨h,hp,u,hu⟩ := mem_filter.mp ht
  have hb := mem_range.mp (mem_product.mp h).1
  refine ⟨filter_subset _ _,?_⟩
  rw [show 8*p.D = 2*(4*p.D) by ring]
  exact hit_density (by omega : 0 < t.1) (p.prizes_range t.1) hu
    (p.prizes_card hp) (enough hb m)

def universal (table : Fin k → Row m) := ¬ misses (tests n m) p.accepted table

def samples (m s : ℕ) := draws (box m (extent n m)) (p.count m s)

theorem failure (m s : ℕ) :
    2^s * #{r ∈ p.samples m s | ¬ p.universal r} ≤ #(p.samples m s) := by
  have h : 0 < 8*p.D := Nat.mul_pos (by decide) p.cost.1
  simpa only [samples,count,universal,not_not] using
    sampling h (card_tests n m) (fun _ ht => p.abundance ht) s

theorem exists_table (m : ℕ) (hs : 0 < s) :
    ∃ r ∈ p.samples m s, p.universal r := by
  have hf := p.failure m s
  have hp : 0 < #(p.samples m s) := by
    rw [samples,card_draws,card_box,extent]
    positivity
  have hl : #{r ∈ p.samples m s | ¬ p.universal r} < #(p.samples m s) := by
    have h₂ : 2 ≤ 2^s := (Nat.pow_le_pow_right (by decide) hs : 2^1 ≤ 2^s)
    nlinarith
  obtain ⟨r,hr,he⟩ := exists_mem_notMem_of_card_lt_card hl
  exact ⟨r,hr,Classical.byContradiction (fun h => he (mem_filter.mpr ⟨hr,h⟩))⟩

end Setting

end ShortGCD.Bezout
