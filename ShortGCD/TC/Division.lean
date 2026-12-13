module

public import ShortGCD.TC.Reciprocal

@[expose] public section

/-! # Small-depth quotient and remainder of binary words
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

variable {X α : Type} {A : Context X} {d e k n m a b p : ℕ} {f g : X → ℕ}

variable {x y i : ℕ}

lemma Word.scale (hi : i < A.cap d) : Word A (d+1) (fun _ => 2^(i+1)) := by
  apply Word.const
  exact Nat.pow_lt_pow_right (by decide) (by have := A.double d; omega)

theorem Word.reciprocal (h : Word A d f) (hi : i < A.cap d) :
    Word A (d+91) (fun x => TC.reciprocal (A.cap d) (2^(i+1)) (f x)) := by
  let u (j : Fin (A.cap d)) := fun x => (2^(i+1))^j.val *
    (2^(i+1)-f x)^(A.cap d-1-j.val)
  have hh := (Word.scale hi).sub (h.up 1)
  have hu (j : Fin (A.cap d)) : Word A (d+81) (u j) := by
    have hl := A.mono (by omega : d ≤ d+43)
    exact (((Word.scale (X:=X) hi).up 42).pow (j.isLt.le.trans hl)).mul
      (hh.pow ((Nat.sub_le ..).trans ((Nat.sub_le ..).trans hl)))
  exact Word.sum hu (by rw [Fintype.card_fin]; exact A.mono (by omega))

def band (i y : ℕ) := if 2^i ≤ y ∧ y < 2^(i+1) then 1 else 0

lemma Word.band (h : Word A d f) (hi : i < A.cap d) :
    Tiny A (d+33) (fun x => TC.band i (f x)) := by
  have ht := A.double d
  have hc : Word A (d+1) (fun _ => 2^i) :=
    Word.const (Nat.pow_lt_pow_right (by decide) (by omega))
  have h₁ := hc.le (h.up 1)
  have h₂ := (Word.scale hi).le (h.up 1)
  have hm := A.room (d+1+30)
  have hh := h₁.pair h₂ (fun a b => a*(1-b))
    (fun _ => by split <;> omega) (fun _ => by split <;> omega)
  convert hh using 1
  funext x
  unfold TC.band
  split_ifs <;> omega

theorem Word.trial (h : Word A d f) (h' : Word A d g) (hi : i < A.cap d) :
    Word A (d+106) (fun x => TC.trial (A.cap d) i (f x) (g x)) := by
  have h₁ := h.add (Word.const (Nat.one_lt_two_pow (A.pos _).ne'))
  have h₂ := (h₁.up 81).mul (h'.reciprocal hi)
  have hm := (h₂.shift ((i+1)*A.cap d)).mask ((h'.band hi).up 71) (fun x => by
    unfold TC.band
    split <;> decide)
  convert hm using 1
  funext x
  unfold TC.trial TC.band
  split <;> simp

/-- Total natural division. A zero divisor gives zero. -/
theorem Word.div (h : Word A d f) (h' : Word A d g) :
    Word A (d+116) (fun x => f x / g x) := by
  have hc : Fintype.card (Fin (A.cap d)) ≤ A.cap (d+106) := by
    rw [Fintype.card_fin]; exact A.mono (by omega)
  simp_rw [← quotient_sum (h.bound _) (h'.bound _)]
  exact Word.sum (fun i => h.trial h' i.isLt) hc

theorem Word.mod (h : Word A d f) (h' : Word A d g) :
    Word A (d+171) (fun x => f x % g x) := by
  simp_rw [Nat.mod_eq_sub_mul_div]
  exact (h.up 129).sub ((h'.up 116).mul (h.div h'))

end ShortGCD.TC
