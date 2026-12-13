module

public import ShortGCD.Lucas.Upper
public import ShortGCD.Lucas.Optimal
public import ShortGCD.Acceleration.Transitions
public import ShortGCD.Acceleration.Primitive

@[expose] public section

/-! # A single deterministic program at all the rates

The general bound and the bound at every Lucas suffix hold
simultaneously. All instructions are counted in the three-instruction
model. The tail-recursive translation counts every machine transition.
-/

namespace ShortGCD.Lucas

open Register Deterministic

variable {c g i j k m n r s t x y z : ℕ}

/-- One fixed table of remainders, zero tests and halts. Work registers
can start undefined. When the ordered pair after j ordinary divisions
is a scaled Lucas pair of index n, time is O(j + log(n+1)).
The inputs do not include j, g, c, n or an input length. -/
theorem primitive :
    ∃ k ≥ 2, ∃ m : ℕ, ∃ Q : Fin (m+1) → Primitive.Instruction k (Fin (m+1)),
    ∃ t : ℕ → ℕ → ℕ,
      (∀ a b scratch, Primitive.run Q (t a b) 0 (Primitive.initial a b scratch) =
        some (Nat.gcd a b)) ∧
      (∃ B : ℕ, 0 < B ∧ ∀ a b u : ℕ, min a b ≤ u * Nat.gcd a b →
        Primitive.bits (Primitive.bits u) * t a b ≤ B * Primitive.bits u) ∧
      (∃ K : ℕ, ∀ a b, t a b ≤ K*(TotalGuess.divisions (max a b) (min a b)+1)) ∧
      (∃ C : ℕ, ∀ a b j g c n, 0 < g → 0 < c → 0 < n →
        turn^[j] (max a b,min a b) = (g*U c n,g*U c (n-1)) →
        t a b ≤ C*(j+Primitive.bits n)) ∧
      (∀ r : ℝ, 0 < r → ∃ A : ℕ, ∀ a b : ℕ, A ≤ a → 0 < b →
        (t a b : ℝ) < r * Real.logb 2 a) := by
  obtain ⟨k,hk,P,hd,he,hr,K,hK⟩ := program
  obtain ⟨m,Q,hQ⟩ := NoCopies.compile hk P hd
  obtain ⟨hb,hu⟩ := Acceleration.extra_instruction he hr
  obtain ⟨L,hL⟩ := he.linear
  refine ⟨k,hk,m,Q,fun a b => time P a b+1,
    fun a b s => hQ a b s _ _ (he.total a b).standard,hb,⟨L+1,?_⟩,⟨K+1,?_⟩,hu⟩
  · intro a b
    rw [Nat.succ_mul]
    exact Nat.add_le_add (hL a b) (Nat.succ_pos _)
  · intro a b j g c n hg hc hn hx
    rw [Nat.succ_mul]
    exact Nat.add_le_add (hK a b j g c n hg hc hn hx)
      ((bitLength_pos n).trans_le (Nat.le_add_left ..))

open Recursive
open Deterministic.Tail

/-- The full two-stack machine meets the same three bounds.
The inequalities and space bound hold at every reachable state. -/
theorem recursive :
    ∃ k ≥ 2, ∃ P : Program k, P.Deterministic ∧
      (∀ f, ∃ e, body P f = {e}) ∧ IsTailRecursive (body P) (entry P) ∧
      (∀ a b, ∃ d t, Machine.Timed (body P) (Tail.start P a b) d t (halt P (Nat.gcd a b))) ∧
      (∀ a b d t z, Machine.Timed (body P) (Tail.start P a b) d t (halt P z) → z = Nat.gcd a b) ∧
      ∃ B K C : ℕ, ∀ a b d t s, Machine.Timed (body P) (Tail.start P a b) d t s →
        s.control.length+s.values.length ≤ 2*k+4 ∧ d ≤ t ∧
        (∃ i j, t+j ≤ (k+7)*time P a b ∧ Machine.Timed (body P) s i j (halt P (Nat.gcd a b))) ∧
        t ≤ K*(TotalGuess.divisions (max a b) (min a b)+1) ∧
        (∀ u : ℕ, 0 < a → 0 < b → min a b / Nat.gcd a b ≤ u →
          bitLength (bitLength u)*t ≤ B*bitLength u) ∧
        (∀ j g c n, 0 < g → 0 < c → 0 < n →
          turn^[j] (max a b,min a b) = (g*U c n,g*U c (n-1)) →
          t ≤ C*(j+bitLength n)) := by
  obtain ⟨k,hk,P,hd,he,hr,C,hC⟩ := program
  obtain ⟨B,_,hb⟩ := hr.integer
  obtain ⟨K,hK⟩ := he.linear
  refine ⟨k,hk,P,hd,singleton P hd,compile_tailRecursive _ 0 pick,?_,?_,
    (k+7)*B,(k+7)*K,(k+7)*C,?_⟩
  · intro a b
    obtain ⟨d,t,_,hr⟩ := Tail.clock he a b
    exact ⟨d,t,hr⟩
  · exact fun a b d _ z hr => (Tail.correct P he a b d z hr.steps).1
  · intro a b d t s h
    have hs := Tail.extend hd he h
    have ht : t ≤ (k+7)*time P a b := by
      obtain ⟨_,j,hj,_⟩ := hs
      exact (Nat.le_add_right t j).trans hj
    refine ⟨Tail.bounded P h.steps,h.calls_le,hs,?_,?_,?_⟩
    · rw [Nat.mul_assoc]
      exact ht.trans (Nat.mul_le_mul_left _ (hK a b))
    · intro u ha hb' hu
      apply (Nat.mul_le_mul_left _ ht).trans
      rw [Nat.mul_left_comm, Nat.mul_assoc]
      exact Nat.mul_le_mul_left (k+7) (hb a b u ha hb' hu)
    · intro j g c n hg hc hn hx
      rw [Nat.mul_assoc]
      exact ht.trans (Nat.mul_le_mul_left _ (hC a b j g c n hg hc hn hx))

end ShortGCD.Lucas
