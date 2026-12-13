module

public import ShortGCD.Pivot.Fixed
public import ShortGCD.Pivot.Words

@[expose] public section

/-! # Matching rates for the adaptive and fixed-sequence questions
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

open Deterministic Packed.Graph

variable {A C H n m r : ℕ} {c : List ℕ} {s : Finset ℕ}

/-- The exact-width inputs on which a prescribed list of multipliers
is a successful instruction sequence. -/
def accepted (n : ℕ) (c : List ℕ) := (pairs n).filter fun p => Path c p

/-- Any fixed leading constant in the length is allowed. Only
the threshold on n changes when this constant is increased. -/
theorem fixed_sequence (hC : 0 < C) (hH : 0 < H)
    (hA : 8192*A*C^2 ≤ H) (h : H^4 ≤ C*bitLength n)
    (hl : ∀ a ∈ c, a ≤ 2^(n^C))
    (hk : (c.length+1)*bitLength n^2 ≤ A*n*bitLength (bitLength n))
    (hr : 16*r*(C*bitLength n) ≤ n*bitLength (bitLength n)) :
    2^r * #(accepted n c) ≤ 2^(2*n) := by
  let L := C*bitLength n
  have hp : Precision L H := ⟨hH,h⟩
  have hs : n^C ≤ 2^L := by
    unfold L
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _
  have hb : bitLength (bitLength n) ≤ bitLength L :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.le_mul_of_pos_left _ hC))
  apply hp.fixed_saving hs hl _ _ (hr.trans (Nat.mul_le_mul_left n hb))
  · intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact ⟨(mem_pairs.mp h₁).2.2.1.le,h₂⟩
  · calc
      _ = 8192*C^2*((c.length+1)*bitLength n^2) := by unfold L; ring
      _ ≤ 8192*C^2*(A*n*bitLength (bitLength n)) := Nat.mul_le_mul_left _ hk
      _ = (8192*A*C^2)*n*bitLength (bitLength n) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hA) hb

/-- A budget on the number of bits lost to the choice of labels. -/
lemma loss (hm : (m+1)*bitLength n^2 ≤ A*n*bitLength (bitLength n)) :
    (11+3*bitLength n*m)*bitLength n ≤ 11*A*n*bitLength (bitLength n) := by
  have h := bitLength_pos n
  have hh : bitLength n ≤ bitLength n^2 := by nlinarith
  nlinarith [Nat.zero_le (m*bitLength n^2)]

theorem matched :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ n : ℕ, 4 ≤ n →
      ∃ (s : Finset ℕ) (m : ℕ) (c : List ℕ) (u : ℕ),
        Size n s ∧ Covers n m s ∧ Allowed s m c ∧
        (m+1)*bitLength n^2 ≤ A*n*bitLength (bitLength n) ∧
        n*bitLength (bitLength n) < 4096*(c.length+1)*(3*bitLength n)^2 ∧
        u*bitLength n ≤ 11*A*n*bitLength (bitLength n) ∧
        2^(2*n) ≤ 2^u*#(favorites n s c) ∧
        ∀ r, (8192*A*3^2)^4 ≤ 3*bitLength n → 16*r*(3*bitLength n) ≤ n*bitLength (bitLength n) →
          2^r*#(accepted n c) ≤ 2^(2*n) := by
  obtain ⟨D,hD⟩ := uniform
  let A := D+1
  refine ⟨A,Nat.succ_pos _,?_⟩
  intro n hn
  obtain ⟨s,m,hs,hc,hb⟩ := hD n (by omega)
  obtain ⟨c,hw,hl,hu⟩ := popular hs hc hn
  have hw' := mem_words.mp hw
  have hm : (m+1)*bitLength n^2 ≤ A*n*bitLength (bitLength n) :=
    hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  refine ⟨s,m,c,_,hs,hc,hw',hm,hl,loss hm,hu,?_⟩
  intro r hp hr
  have ha : 0 < A := Nat.succ_pos _
  apply fixed_sequence (by decide : 0 < 3) (by positivity) le_rfl hp _ _ hr
  · intro a he
    have hn' : 3*n ≤ n^3 := by
      have : 3 ≤ n^2 := by nlinarith
      exact (Nat.mul_le_mul_right _ this).trans_eq (by ring)
    exact (hs.2.2 a (hw'.2 a he)).2.trans (Nat.pow_le_pow_right (by decide) hn')
  · exact (Nat.mul_le_mul_right _ (Nat.succ_le_succ hw'.1)).trans hm

end ShortGCD.Pivot
