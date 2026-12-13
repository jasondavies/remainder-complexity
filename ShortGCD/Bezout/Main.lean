module

public import ShortGCD.Bezout.Circuit

@[expose] public section

/-! # Depth, width and polynomial-bit program bounds for arbitrary arity
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

open Deterministic Packed.Elementary
open Parallel (Level)

variable {n m k s d w : ℕ} {p : Setting n}

def sizeLimit (n m s : ℕ) :=
  let K := 16*n*(n*(m+1)+s)
  n + m + 2 + 2*n + (2*K+1) + 2*(m+1) + K*m

lemma monotone_width {b b' : ℕ} (h : b ≤ b') (d : ℕ) :
    TC.width b d ≤ TC.width b' d := by
  rw [TC.width_eq,TC.width_eq]
  exact Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _) _) _

theorem polynomial (p : Setting n) (m s : ℕ) :
    rows n m (p.count m s) ≤ TC.width (sizeLimit n m s) 988 := by
  apply monotone_width
  have h := table_size p m s
  have hh := Nat.mul_le_mul_right m h
  dsimp only [budget,width,bitLength,sizeLimit]
  have := Nat.log_le_self 2 m
  omega

theorem depth (hp : Fast p) :
    length p * bitLength n ^ 2 ≤ 60743680*n*bitLength (bitLength n) ∧
    9*(length p+6) * bitLength n ^ 2 ≤ 547799040*n*bitLength (bitLength n) := by
  have h₁ : length p ≤ 2966*(p.rounds+1) := by unfold length; omega
  have h₂ : 9*(length p+6) ≤ 26748*(p.rounds+1) := by unfold length; omega
  constructor
  · refine (Nat.mul_le_mul_right _ h₁).trans ?_
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 2966 hp).trans_eq (by ring)
  refine (Nat.mul_le_mul_right _ h₂).trans ?_
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 26748 hp).trans_eq (by ring)

/-- Polynomial width in the arity and precision. No arity factor in the depth bound. -/
theorem parallel_gcd (hn : 0 < n) (m : ℕ) :
    ∃ w ≤ TC.width (sizeLimit n m 1) 988, m*n ≤ w ∧
      ∃ L : List (Level w), L.length * bitLength n ^ 2 ≤
        60743680*n*bitLength (bitLength n) ∧ Solves n m L := by
  obtain ⟨p,hp⟩ := configure hn
  obtain ⟨L,hL,hs⟩ := deterministic p m 1 (by decide)
  exact ⟨_,polynomial p _ _,(sizes n m _).1,L,by rw [hL]; exact (depth hp).1,hs⟩

theorem straight_line (hn : 0 < n) (m : ℕ) :
    ∃ w ≤ TC.width (sizeLimit n m 1) 988, ∃ k : ℕ,
      k * bitLength n ^ 2 ≤ 547799040*n*bitLength (bitLength n) ∧
      ∃ (F : Finset ℕ) (f : Wire), 9*#F ≤ 4*k ∧
        Computes (2^(m*n)-1) (2^((w+3)^640)) k (Parallel.load F) f ∧
        ∀ x : Row m, Fits n x → ∃ r : Report m,
          r.Sound x n ∧ r.flag = 1 ∧ f (pack n x) = output n r := by
  obtain ⟨p,hp⟩ := configure hn
  obtain ⟨L,hL,hs⟩ := deterministic p m 1 (by decide)
  obtain ⟨F,hF,S,hc,f,hf,he⟩ := Parallel.arithmetic L
  have hi : 2^(m*n)-1 ≤ 2^(rows n m (p.count m 1))-1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (sizes ..).1) _
  refine ⟨_,polynomial p m 1,9*(L.length+6),by rw [hL]; exact (depth hp).2,
    F,Parallel.packed L,by omega,⟨S,TC.restrict hc hi,f,hf,
      fun x hx => he x (hx.trans hi)⟩,hs⟩

end ShortGCD.Bezout
