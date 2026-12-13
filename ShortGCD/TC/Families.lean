module

public import ShortGCD.TC.Converse

@[expose] public section

/-! # Nonuniform threshold depth and length of polynomial-bit integer programs
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

def Poly (f : ℕ → ℕ) := ∃ k : ℕ, ∀ n, f n ≤ (n+2)^k

variable {f g : ℕ → ℕ}

theorem Poly.id : Poly id := ⟨1,by intro n; simp⟩

theorem Poly.const (c : ℕ) : Poly (fun _ => c) :=
  ⟨c,fun _ => Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (by omega) _)⟩

theorem Poly.add (h : Poly f) (h' : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  refine ⟨max k l+1,fun n => ?_⟩
  have h₁ := (hk n).trans (Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_left k l))
  have h₂ := (hl n).trans (Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_right k l))
  rw [pow_succ]
  nlinarith

theorem Poly.mul (h : Poly f) (h' : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  exact ⟨k+l,fun n => (Nat.mul_le_mul (hk n) (hl n)).trans_eq (pow_add ..).symm⟩

theorem Poly.pow (h : Poly f) (a : ℕ) : Poly (fun n => f n ^ a) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k*a,fun n => (Nat.pow_le_pow_left (hk n) a).trans_eq (pow_mul ..).symm⟩

theorem Poly.width (h : Poly f) (d : ℕ) : Poly (fun n => TC.width (f n) d) := by
  simp_rw [width_eq]
  exact ((((h.add (const _)).pow _).add (const _)).pow _)

open Packed.Elementary

variable {S V : Set Wire} {R Q U k : ℕ}

lemma restrict (h : Run R U S k V) (hq : Q ≤ R) : Run Q U S k V := by
  induction h with
  | start h => exact .start (fun f hf x hx => h f hf x (hx.trans hq))
  | drop _ hs ih => exact ih.drop hs
  | step _ hf hg he ih =>
    apply ih.step hf hg
    cases he with
    | add h => exact .add fun x hx => h x (hx.trans hq)
    | sub h => exact .sub fun x hx => h x (hx.trans hq)
    | mul h => exact .mul fun x hx => h x (hx.trans hq)
    | div h => exact .div fun x hx => h x (hx.trans hq)

abbrev Family := ℕ → ℕ → ℕ

/-- The first argument is the input length. Words are zero extended and
the entire output row represents the answer. -/
def Circuits (F : Family) (t : ℕ → ℕ) :=
  ∃ p, Poly p ∧ ∀ n, ∃ w, n ≤ w ∧ w ≤ p n ∧
    ∃ net : List (Level w), net.length ≤ t n ∧
      ∀ x < 2^n, packed net x = F n x

/-- All literals have to fit in the bit bound. The operation count does
not include them, and no bound on their number is necessary here. -/
def Programs (F : Family) (t : ℕ → ℕ) :=
  ∃ p, Poly p ∧ ∀ n, ∃ (U k : ℕ) (s : Finset ℕ), U < 2^(p n) ∧ k ≤ t n ∧
      Computes (2^n-1) U k (load s) (F n)

variable {F : Family} {t : ℕ → ℕ}

set_option exponentiation.threshold 640 in
theorem to_programs (h : Circuits F t) : Programs F (fun n => 9*(t n+6)) := by
  obtain ⟨p,hp,hh⟩ := h
  refine ⟨_,((hp.add (Poly.const 3)).pow 640).add (Poly.const 1),fun n => ?_⟩
  obtain ⟨w,hn,hw,net,ht,he⟩ := hh n
  obtain ⟨s,_,V,hv,l,hl,ho⟩ := arithmetic net
  have hR : 2^n-1 ≤ 2^w-1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hn) _
  have h₁ := Nat.pow_le_pow_left (Nat.add_le_add_right hw 3) 640
  refine ⟨_,_,s,?_,by dsimp; omega,V,restrict hv hR,l,hl,fun x hx =>
    (ho x (hx.trans hR)).trans (he x (by have := pow_pos (by decide : 0 < 2) n; omega))⟩
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le h₁)

theorem to_circuits (h : Programs F t) (ht : Poly t) :
    Circuits F (fun n => 349*(t n+1)+1) := by
  obtain ⟨p,hp,hh⟩ := h
  have hq := (((Poly.id.add hp).add ht).add (Poly.const 1)).width 116
  refine ⟨_,hq,fun n => ?_⟩
  obtain ⟨U,k,s,hu,hk,ha⟩ := hh n
  let B := n+p n+t n+1
  have hb : n+p n+k+1 ≤ B := by unfold B; omega
  obtain ⟨L,hL,he⟩ := arithmetic_converse ha hu hb le_rfl
  exact ⟨width B 116,(show n ≤ B+32 by unfold B; omega).trans (width_ge B 116),
    le_rfl,L,by dsimp; omega,he⟩

/-- In particular this holds for families with Boolean output. -/
theorem equivalence (F : Family) :
    (∃ k, Circuits F (fun _ => k)) ↔ (∃ k, Programs F (fun _ => k)) := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨9*(k+6),to_programs h⟩
  rintro ⟨k,h⟩
  exact ⟨349*(k+1)+1,to_circuits h (Poly.const _)⟩

end ShortGCD.TC
