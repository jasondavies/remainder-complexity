module

public import ShortGCD.Acceleration.Rate
public import ShortGCD.Deterministic.Tail

@[expose] public section

/-! # A deterministic counterexample with logarithmic speedup

The same finite program works for every input and every speed.
Put L = bitLength u, for any upper bound u on the smaller input
after cancellation of the gcd. The integer inequality gives
O(L/log L) worst-case time and applies down to L = 1.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Register GreedyProbe Deterministic
open FixedRegister (reduced)
open scoped Classical

/-- Every instruction counts, including the halt, and only the two
input registers are prescribed. The uniform logarithmic lower bound
on remainder calls fails even with a non-strict inequality. -/
theorem counterexample :
    ∃ k ≥ 2, ∃ P : Program k, P.Deterministic ∧
      (∀ a b (v : ℕ → ℕ), v 0 = a → v 1 = b →
        All P.line (Nat.gcd a b) (time P a b) (0,fun i => v i.val)) ∧
      (∀ a b, ∃ c, P.Returns (TailProgram.inputs k a b) c (Nat.gcd a b)) ∧
      (∀ a b c z, P.Returns (TailProgram.inputs k a b) c z →
        z = Nat.gcd a b ∧ c ≤ time P a b) ∧
      (∃ K : ℕ, ∀ a b, time P a b ≤ K*(TotalGuess.divisions (max a b) (min a b)+1)) ∧
      (∃ C : ℕ, ∀ p a b : ℕ, 0 < a → 0 < b →
        2^(p*(time P a b - 2^(C*(p+1)))) ≤ min a b / Nat.gcd a b) ∧
      (∃ B : ℕ, 0 < B ∧ ∀ a b u : ℕ, 0 < a → 0 < b → min a b / Nat.gcd a b ≤ u →
        bitLength (bitLength u) * time P a b ≤ B * bitLength u) ∧
      (∀ r : ℝ, 0 < r → {x : ℕ × ℕ | x.1 > x.2 ∧ x.2 ≥ 1 ∧
        (time P x.1 x.2:ℝ) ≥ r*Real.logb 2 x.1}.Finite) := by
  obtain ⟨k,hk,P,hP,h,ht⟩ := program
  exact ⟨k,hk,P,hP,h.total,fun a b => (h.total a b).standard.exists,
    fun a b _ _ => (h.total a b).standard.correct,h.linear,ht,ht.integer,fun _ hr => h.finite hr⟩

open Recursive Deterministic.Tail

/-- The translated program has a single body for every internal
function, and a uniform bound on both stacks on every prefix.
The machine counts just the calls to the remainder primitive. -/
theorem recursive_counterexample :
    ∃ k ≥ 2, ∃ P : Program k, P.Deterministic ∧
      (∀ f, ∃ e, body P f = {e}) ∧ IsTailRecursive (body P) (entry P) ∧
      (∀ a b c t, Machine.Steps (body P) (start P a b) c t →
        t.control.length+t.values.length ≤ 2*k+4) ∧
      (∀ a b, ∃ c, Machine.Steps (body P) (start P a b) c (halt P (Nat.gcd a b))) ∧
      (∀ a b c z, Machine.Steps (body P) (start P a b) c (halt P z) →
        z = Nat.gcd a b ∧ c ≤ time P a b) ∧
      (∃ B : ℕ, 0 < B ∧ ∀ a b u : ℕ, 0 < a → 0 < b → min a b / Nat.gcd a b ≤ u →
        bitLength (bitLength u) * time P a b ≤ B * bitLength u) ∧
      (∀ r : ℝ, 0 < r → {x : ℕ × ℕ | x.1 > x.2 ∧ x.2 ≥ 1 ∧
        ∃ c z, Machine.Steps (body P) (start P x.1 x.2) c (halt P z) ∧
          (c:ℝ) ≥ r*Real.logb 2 x.1}.Finite) := by
  obtain ⟨k,hk,P,hP,h,ht⟩ := program
  refine ⟨k,hk,P,hP,singleton P hP,compile_tailRecursive _ 0 pick,
    fun _ _ _ _ => bounded P,?_,correct P h,ht.integer,fun _ hr => exceptions P h hr⟩
  intro a b
  obtain ⟨c,hc⟩ := (h.total a b).standard.exists
  exact ⟨c,(Tail.run P ..).mpr hc⟩

end ShortGCD.Acceleration

namespace ShortGCD.Recursive

/-- Moschovakis's Main Conjecture for finite deterministic recursive
programs. The head is a two-variable term. Internal calls are allowed
in any position. Only remainder calls contribute to the cost c. -/
def MainConjecture :=
  ∀ (σ : Type) [Finite σ] (ar : σ → ℕ)
    (B : (f : σ) → Set (Expr ar (ar f))) (t : Expr ar 2),
    (∀ f, ∃ e, B f = {e}) →
    (∀ a b, 0 < a → 0 < b →
      (∃ c, Eval B ![a,b] t c (Nat.gcd a b)) ∧
      ∀ c z, Eval B ![a,b] t c z → z = Nat.gcd a b) →
    ∃ r : ℝ, 0 < r ∧
      {x : ℕ × ℕ | x.1 > x.2 ∧ x.2 ≥ 1 ∧
        ∃ c, Eval B ![x.1,x.2] t c (Nat.gcd x.1 x.2) ∧
          (c:ℝ) > r*Real.logb 2 x.1}.Infinite

open Deterministic.Tail

theorem not_main_conjecture : ¬MainConjecture := by
  obtain ⟨k,_,P,_,hs,_,_,ht,hc,_,hf⟩ := Acceleration.recursive_counterexample
  intro h
  obtain ⟨r,hr,hi⟩ := h (Sym P) _ (body P) (entry P) hs (by
    intro a b _ _
    obtain ⟨c,he⟩ := ht a b
    exact ⟨⟨c,Machine.eval_iff_steps.mpr he⟩,fun i z e =>
      (hc a b i z (Machine.eval_iff_steps.mp e)).1⟩)
  apply hi
  refine (hf r hr).subset ?_
  rintro ⟨a,b⟩ ⟨hab,hb,c,e,hc'⟩
  exact ⟨hab,hb,c,_,Machine.eval_iff_steps.mp e,hc'.le⟩

end ShortGCD.Recursive
