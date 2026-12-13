module

public import ShortGCD.Search.Tape.Deadline

@[expose] public section

/-! # Summing a sharp deadline profile for a fixed tape
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Tape

open Query

variable {S : Finset ℕ} {t : ℕ → ℕ} {a b c d r i u : ℕ}

def paid (S : Finset ℕ) (t : ℕ → ℕ) (u : ℕ) := ∑ j ∈ S, min u (t j)

lemma paid_le (S : Finset ℕ) (t : ℕ → ℕ) (u : ℕ) : paid S t u ≤ ∑ j ∈ S, t j :=
  sum_le_sum fun _ _ => min_le_right ..

/-- If at most i cases finish strictly before b, every other case
pays the entire increment a to b. -/
lemma earn (hab : b = a+r) (he : (S.filter fun j => t j < b).card ≤ i) :
    paid S t a + r*S.card ≤ paid S t b + r*i := by
  have hl : paid S t a + S.card*r ≤
      paid S t b + (S.filter fun j => t j < b).card*r := by
    simp only [paid,← smul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    split <;> omega
  rw [mul_comm r,mul_comm r i]
  exact hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _)

/-- All deadlines strictly below the gate constrain the number of
finished cases. -/
def Limited (S : Finset ℕ) (t : ℕ → ℕ) (d r c : ℕ) :=
  ∀ u ≤ d + r*c, (S.filter fun j => t j ≤ u).Nonempty →
      d + r*(S.filter fun j => t j ≤ u).card ≤ u

lemma Limited.block (h : Limited S t d r c) (hu : u < d+r*(i+1))
    (hg : u ≤ d+r*c) :
    (S.filter fun j => t j ≤ u).card ≤ i := by
  by_contra! hn
  have hh := h u hg (card_pos.mp (Nat.zero_le i |>.trans_lt hn))
  exact hu.not_ge ((Nat.add_le_add_left (Nat.mul_le_mul_left r hn) d).trans hh)

lemma Limited.base (h : Limited S t d r c) : d*S.card ≤ paid S t d := by
  have hl (j : ℕ) (hj : j ∈ S) : d ≤ t j := by
    by_contra! hn
    have := h (t j) (by omega) ⟨j,mem_filter.mpr ⟨hj,le_rfl⟩⟩
    omega
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj => le_min le_rfl (hl j hj)

lemma Limited.partial (h : Limited S t d r c) (hr : 0 < r) (hi : i ≤ c) :
    2*(d+r*i)*S.card + r*i ≤ 2*paid S t (d+r*i) + r*i^2 := by
  induction i with
  | zero => simpa [mul_assoc] using Nat.mul_le_mul_left 2 h.base
  | succ i ih =>
    have h₁ := ih (by omega)
    have he : d + r*(i+1) = d + r*i + r := by ring
    have hh := Nat.mul_le_mul_left r hi
    have hm := h.block (i:=i) (u:=d+r*i+r-1) (by omega) (by omega)
    have hs : (S.filter fun j => t j < d+r*(i+1)).card ≤ i := by
      apply le_trans _ hm
      apply card_le_card
      exact fun j hj => (mem_filter.mpr ⟨(mem_filter.mp hj).1,
        by have := (mem_filter.mp hj).2; omega⟩)
    have := earn he hs
    nlinarith only [this,h₁]

lemma Limited.last (h : Limited S t d r c) (hr : 0 < r) :
    2*(d+r*c+1)*S.card + r*c ≤ 2*(∑ j ∈ S, t j) + r*c^2 + 2*c := by
  have hs := h.partial hr le_rfl
  have he := h.block (i:=c) (u:=d+r*c) (by rw [mul_add,mul_one]; omega) le_rfl
  have hh : (S.filter fun j => t j < d+r*c+1).card ≤ c := by
    simpa only [Nat.lt_succ_iff] using he
  have h₁ := earn (a:=d+r*c) (r:=1) rfl hh
  have h₂ := paid_le S t (d+r*c+1)
  nlinarith only [hs,h₁,h₂]
/-- Retain the lower order cost of generating the first proper
subterms and charge a possible final untested return only once. -/
theorem Limited.linear {w : ℕ} (h : Limited S t d (w+1) c) (hw : w ≤ 1)
    (hc : c+1 ≤ S.card) :
    2*d*S.card + (w+1)*(c+1)*(S.card+1) ≤ 2*(∑ j ∈ S, t j) + 2*w := by
  have he := h.last (Nat.succ_pos _)
  rcases show w = 0 ∨ w = 1 by omega with rfl|rfl
  · nlinarith only [he,Nat.mul_le_mul_left (c+1) hc]
  · nlinarith only [he,Nat.mul_le_mul_left c hc]

theorem Costs.mass {w h T g : ℕ} {a : ℕ → ℕ} {P : Policy w} {F : ∀ d, Chart T d g}
    (r : Costs P h F t a) (hh : 0 < h) (hw : w ≤ 1) (ht : horizon w h ≤ T)
    (hn : (hits h g a).Nonempty) :
    2*(h-1)*(level h).card + (w+1)*(hits h g a).card*((level h).card+1) ≤
      2*(∑ j ∈ level h, t j) + 2*w := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hn).ne'
  have hl : Limited (level h) t (h-1) (w+1) k := by
    intro u hu he
    apply r.early hh hw ht hn _ he
    rw [gate,hk,Nat.mul_succ]
    omega
  rw [hk]
  exact hl.linear hw (hk.symm.le.trans (many h g a))

end Tape

end ShortGCD.Search
