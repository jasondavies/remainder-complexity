module

public import ShortGCD.Lucas.Cover
public import ShortGCD.RecursiveCertificate

@[expose] public section

/-! # Consequences for certificates and arbitrary recursive programs

Separate generation of the gcd value from the cost of checking
it on all inputs. The distinction matters in the absence of a
test for one.
-/

namespace ShortGCD.Lucas

open OptimalPaths (generated)
open Recursive

variable {c g i j k m n r s t x y z : ℕ}

variable {d a b : ℕ}

/-- Exact intrinsic cost on the unscaled Fibonacci pairs in the
structure with a one-test, for both coprimeness and gcd. -/
theorem intrinsic_fibonacci (hn : 2 ≤ n) (d : ℕ) :
    (Book.callsCoprimeness (Nat.fib n) (Nat.fib (n-1)) ≤ d ↔
      n ≤ (2^(d+1)+2)/3+2) ∧
    (Book.callsRemGcd (Nat.fib n) (Nat.fib (n-1)) ≤ d ↔
      n ≤ (2^(d+1)+2)/3+2) := by
  have hp : 0 < n := by omega
  have hc : Nat.Coprime (Nat.fib n) (Nat.fib (n-1)) := by
    simpa only [one_mul,fibonacci] using common 1 1 hp
  have ha := Nat.fib_pos.mpr hp
  have hb := Nat.fib_pos.mpr (show 0 < n-1 by omega)
  rw [← Book.callsCoprimeness_eq_callsRemGcd,Book.callsCoprimeness_eq,
    callsCoprimeness_eq_G ha hb hc]
  simpa only [one_mul,and_self] using (fibonacci_exact (by decide : 0 < 1) hp d).1

variable {σ : Type} {ar : σ → ℕ} {B : (f : σ) → Set (Expr ar (ar f))} {e : Expr ar 2}

/-- Even one evaluation that happens to find g must pay the
generation cost. This includes either input order. -/
theorem evaluation_bound (hc : 0 < c) (hg : 0 < g)
    (ha : max a b = g*U c n) (hb : min a b = g*U c (n-1))
    (hr : Eval B ![a,b] e d g) : n ≤ (2^(d+1)+2)/3 + unitIndex c := by
  obtain ⟨V,hs,_,_,hv,hr,_⟩ := Evaluation.diagram hr
  have ht := (generates_of_reach hs.1 hr).mono_cost hv
  rw [← shift_formula]
  apply index_bound hc hg
  apply generated ht
  rw [← ha,← hb]
  rcases le_total a b with h|h
  · simp [max_eq_right h,min_eq_left h,Set.pair_comm]
  · simp [max_eq_left h,min_eq_right h]

/-- The extra call for correctness removes one from the exponent.
All choices of bodies and nesting of calls are allowed. -/
theorem correct_bound
    (h : ∀ a b k v, 0 < a → 0 < b → Evaluation.Returns B e a b k v → v = Nat.gcd a b)
    (hc : 0 < c) (hg : 0 < g) (hn : 3 ≤ n)
    (hr : Evaluation.Returns B e (g*U c n) (g*U c (n-1)) d z) :
    n ≤ (2^d+2)/3 + unitIndex c := by
  have ha := Nat.mul_pos hg (pos hc (show 0 < n by omega))
  have hb := Nat.mul_pos hg (pos hc (show 0 < n-1 by omega))
  have hn' := Nat.mul_lt_mul_of_pos_left (strict hc hn (show n-1 < n by omega)) hg
  have hlow := Evaluation.machine_lower h ha hb hr
  rw [Book.callsGcd_eq] at hlow
  have h₁ := (G_lt_callsGcd ha hb hn'.ne').trans_le hlow
  have h₂ := cost_bound hc hg (show 0 < n by omega)
  rw [shift_formula] at h₂
  exact h₂.trans (Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right
    (Nat.pow_le_pow_right (by decide : 0 < 2) h₁) 2)) _)

end ShortGCD.Lucas
