module

public import ShortGCD.Acceleration.Rate
public import ShortGCD.Deterministic.Combine

@[expose] public section

/-! # Adding a specialized search without sacrificing the worst-case bound

The extra circuit can diverge or propose wrong answers on inputs
outside its domain. On each input where it succeeds its own cost
gives a second bound on the very same deterministic program.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Register Deterministic

theorem with_search {I : Type} [Finite I] (Q : Deterministic.Cycle I) :
    ∃ k ≥ 2, ∃ P : Program k, P.Deterministic ∧ Efficient P ∧ Rate P ∧
      ∃ K : ℕ, ∀ a b n, Q.Hit (Q.boot a b) n (Nat.gcd a b) → time P a b ≤ K*(n+1) := by
  obtain ⟨s,A,hs⟩ := stages
  obtain ⟨J,_,m,D,hm⟩ := (Race.algorithm s).cycle_from
  let : Fintype I := Fintype.ofFinite _
  let : Fintype J := Fintype.ofFinite _
  let t := m.combine Q
  let P := t.layout.program
  have h (a b n : ℕ) (e : m.Hit (m.boot a b) n (Nat.gcd a b) ∨
      Q.Hit (Q.boot a b) n (Nat.gcd a b)) :
      Computes P a b ((n+1)*t.overhead) :=
    fun v h₀ h₁ => (Cycle.Returns.combine e).all_from v h₀ h₁
  have compiled (a b n : ℕ) (e : Fits s a b n) :
      Computes P a b (D*t.overhead*(n+1)) := by
    obtain ⟨j,hj,hr⟩ := hm a b n e
    intro v h₀ h₁
    apply (h a b j (.inl (Cycle.Finishes.hit hr)) v h₀ h₁).weaken
    rw [mul_right_comm D t.overhead]
    exact Nat.mul_le_mul_right _ hj
  obtain ⟨he,hr⟩ := certify hs compiled
  refine ⟨t.layout.width,by unfold Block.Layout.width; omega,P,t.layout.single,he,hr,t.overhead,?_⟩
  intro a b n e
  rw [mul_comm t.overhead]
  exact (h a b n (.inr e)).bound

end ShortGCD.Acceleration
