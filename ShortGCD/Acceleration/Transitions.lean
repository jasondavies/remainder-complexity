module

public import ShortGCD.Acceleration.Main
public import ShortGCD.TransitionCount

@[expose] public section

/-! # Counting all transitions of the gcd program

This includes evaluating the arguments of tail calls, the two
parts of a zero test and the final return. The estimate holds
on all prefixes of executions on all inputs.
-/

noncomputable section

namespace ShortGCD.Deterministic.Tail

open Register Recursive

variable {k : ℕ} {P : Program k} {a b c n : ℕ} {t : Machine.State (arity k (Sym P))}

theorem clock (he : Efficient P) (a b : ℕ) :
    ∃ c n, n ≤ (k+7)*time P a b ∧
      Machine.Timed (body P) (start P a b) c n (halt P (Nat.gcd a b)) := by
  have hs : ![a,b] ∘ (pick (k:=k)) = TailProgram.inputs k a b := by
    funext i
    simp only [Function.comp,pick,TailProgram.inputs]
    split <;> rfl
  have h : All P.line (Nat.gcd a b) (time P a b) (0,![a,b] ∘ pick) := by
    rw [hs]
    exact (he.total a b).standard
  obtain ⟨c,hc⟩ := h.exists
  exact ⟨c,hc.timed h⟩

theorem extend (hd : P.Deterministic) (he : Efficient P)
    (h : Machine.Timed (body P) (start P a b) c n t) :
    ∃ d m, n+m ≤ (k+7)*time P a b ∧ Machine.Timed (body P) t d m (halt P (Nat.gcd a b)) := by
  obtain ⟨_,_,hn,hr⟩ := clock he a b
  obtain ⟨d,m,_,hm,hf⟩ := hr.complete (singleton P hd) rfl h
  exact ⟨d,m,hm.le.trans hn,hf⟩

end ShortGCD.Deterministic.Tail

namespace ShortGCD.Acceleration

open Register GreedyProbe Recursive Deterministic
open Deterministic.Tail

/-- A time bound for all transitions of the recursive machine.
From every reachable state the machine can finish within the
remaining budget. The bound includes control and stack operations
as well as calls to arithmetic primitives. -/
theorem all_transitions :
    ∃ k ≥ 2, ∃ P : Program k, P.Deterministic ∧
      (∀ f, ∃ e, body P f = {e}) ∧ IsTailRecursive (body P) (entry P) ∧
      (∀ a b, ∃ c n, Machine.Timed (body P) (start P a b) c n (halt P (Nat.gcd a b))) ∧
      (∀ a b c n z, Machine.Timed (body P) (start P a b) c n (halt P z) →
        z = Nat.gcd a b ∧ c ≤ time P a b) ∧
      ∃ B K : ℕ, 0 < B ∧ ∀ a b c n t, Machine.Timed (body P) (start P a b) c n t →
        t.control.length+t.values.length ≤ 2*k+4 ∧ c ≤ n ∧
        (∃ d m, n+m ≤ (k+7)*time P a b ∧
          Machine.Timed (body P) t d m (halt P (Nat.gcd a b))) ∧
        n ≤ K*(TotalGuess.divisions (max a b) (min a b)+1) ∧
        (∀ u : ℕ, 0 < a → 0 < b → min a b / Nat.gcd a b ≤ u →
          bitLength (bitLength u)*n ≤ B*bitLength u) := by
  obtain ⟨k,hk,P,hP,h,hr⟩ := program
  obtain ⟨B,hB,hb⟩ := hr.integer
  obtain ⟨K,hK⟩ := h.linear
  refine ⟨k,hk,P,hP,singleton P hP,compile_tailRecursive _ 0 pick,?_,?_,
    (k+7)*B,(k+7)*K,by positivity,?_⟩
  · intro a b
    obtain ⟨c,n,_,hc⟩ := Tail.clock h a b
    exact ⟨c,n,hc⟩
  · intro a b c n z e
    exact Tail.correct P h _ _ _ _ e.steps
  · intro a b c n t e
    have hc := Tail.extend hP h e
    have htime : n ≤ (k+7)*time P a b := by
      obtain ⟨_,m,hm,_⟩ := hc
      exact (Nat.le_add_right n m).trans hm
    refine ⟨Tail.bounded P e.steps,e.calls_le,hc,?_,?_⟩
    · rw [Nat.mul_assoc]
      exact htime.trans (Nat.mul_le_mul_left _ (hK a b))
    · intro u ha ha' hu
      apply (Nat.mul_le_mul_left _ htime).trans
      rw [Nat.mul_left_comm, Nat.mul_assoc]
      exact Nat.mul_le_mul_left (k+7) (hb a b u ha ha' hu)

end ShortGCD.Acceleration
