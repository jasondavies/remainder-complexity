module

public import ShortGCD.TC.Addition
public import ShortGCD.Parallel.Scale

@[expose] public section

/-! # Conversion between binary words and systems of small residues
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

variable {X α : Type} {A : Context X} {d e k n m a b p : ℕ} {f g : X → ℕ}

variable {P : ℕ} {s : Finset ℕ}

lemma Context.power (A : Context X) (d k : ℕ) : A.cap (d+k) = A.cap d ^ (2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,A.grow,ih,pow_succ 2,pow_mul,sq]

lemma Context.room4 (A : Context X) (d : ℕ) : 4*(A.cap d + 3) ≤ A.cap (d+1) := by
  rw [A.grow]
  nlinarith [A.room d]

set_option exponentiation.threshold 8192 in
theorem Context.source (A : Context X) (d : ℕ) :
    ∃ P s, P ≤ A.cap (d+6) ∧ Source P (A.cap d) s := by
  obtain ⟨P,t,_,_,h,hp,_⟩ := grid_exists (n:=A.cap d) le_rfl
  obtain ⟨s,_,hs⟩ := h.source
  have hu : P ≤ (A.cap d+3)^32 := by
    by_contra! hn
    have h' := Nat.pow_lt_pow_left hn (by decide : 256 ≠ 0)
    rw [← pow_mul] at h'
    exact h'.not_ge hp
  refine ⟨P,s,hu.trans ?_,hs⟩
  rw [show d+6 = d+1+5 by omega,A.power (d+1) 5]
  exact Nat.pow_le_pow_left (by have := A.room4 d; omega) 32

theorem Word.residue (h : Word A d f) (hp : 0 < p) (hb : p ≤ A.cap d) :
    Tiny A (d+1) (fun x => f x % p) := by
  let u (i : Fin (A.cap d)) (x : X) := (2^i.val * digit 2 (f x) i.val)%p
  have hu (i) : Tiny A d (u i) := (h.bits i).map fun y => 2^i.val*y%p
  have he (x) : (∑ i, u i x) % p = f x % p := by
    have hh : (∑ i, u i x) ≡ (∑ i : Fin (A.cap d),
        2^i.val * digit 2 (f x) i.val) [MOD p] := Nat.ModEq.sum fun _ _ => Nat.mod_modEq _ _
    rwa [h.expand] at hh
  simp_rw [← he]
  exact (Tiny.sum hu (by rw [Fintype.card_fin]) (fun _ _ => (Nat.mod_lt _ hp).le.trans hb)).map (·%p)

theorem quotient_wire (h : Source P n s) (hn : n ≤ A.cap d)
    (hf : ∀ p : s, Tiny A d (fun x => f x % p.val)) (hb : ∀ x, f x < 2^n) :
    Tiny A (d+2) (fun x => quotient h (f x)) := by
  have hu : 4*(n+2) ≤ A.cap (d+1) := by have := A.room4 d; omega
  have hm : Fintype.card s ≤ A.cap (d+1) := by rw [Fintype.card_coe,h.card]; omega
  have hp (p : s) (x : X) : part h p (f x % p.val) ≤ A.cap (d+1) := by
    apply le_trans _ hu
    apply Nat.div_le_of_le_mul
    simpa [mul_comm] using Nat.mul_le_mul_left (4*(n+2))
      (show fragment h p (f x%p.val) ≤ Packed.modulus s from (vector_bound h.toPool _).le)
  simp_rw [← h.recover (hb _)]
  exact (Tiny.sum (fun p => ((hf p).map (part h p)).up 1) hm hp).map
    (fun r => (r+(n+2))/(4*(n+2)))

/-- Chinese remainder decoding, including the binary carry computation. -/
theorem reconstruct (h : Source P n s) (hn : n ≤ A.cap d)
    (hf : ∀ p : s, Tiny A d (fun x => f x % p.val)) (hb : ∀ x, f x < 2^n) :
    Word A (d+12) f := by
  let u (i : Option s) (x : X) := pieces h (f x) i % 2^n
  have hw (i) : Word A (d+2) (u i) := by
    apply Tiny.word
    · cases i with
      | none =>
        exact (quotient_wire h hn hf hb).map (fun r => correction n (Packed.modulus s) r % 2^n)
      | some p => exact ((hf p).map (fun r => fragment h p r % 2^n)).up 2
    · exact fun _ => (Nat.mod_lt _ (by positivity : 0 < 2^n)).trans_le
        (Nat.pow_le_pow_right (by decide) (hn.trans (A.mono (by omega))))
  have he (x : X) : (∑ i, u i x) % 2^n = f x := by
    have hu : (∑ i, u i x) ≡ (∑ i, pieces h (f x) i) [MOD 2^n] :=
      Nat.ModEq.sum fun _ _ => Nat.mod_modEq _ _
    exact Eq.trans hu (pieces_mod h (hb x))
  have hc : Fintype.card (Option s) ≤ A.cap (d+2) := by
    rw [Fintype.card_option,Fintype.card_coe,h.card]
    have := A.room4 d
    have := A.mono (by omega : d+1 ≤ d+2)
    omega
  convert (Word.sum hw hc).low n using 1
  exact funext (fun x => (he x).symm)

end ShortGCD.TC
