module

public import ShortGCD.Packed.Copies

@[expose] public section

/-! # Realizing a prescribed finite set of opening values -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

namespace Printing

open Deterministic Acceleration.Packet

variable {a b n m j L C t : ℕ} {S : Finset ℝ} {p q : Pair} {z : ℝ}

theorem mod_nat (ha : Calc S n (a:ℝ)) (hb : Calc S m (b:ℝ)) :
    Calc S (n+m+1) ↑(a%b) := by
  rw [←residue_nat]
  exact (Expressions.take_residue ha hb (by positivity) (by positivity)).2

theorem attach_route (h : 0 < a)
    (h₁ : Route S t (copies q a)) (h₂ : Route S t (copies q (a+1)))
    (h₃ : Route S t (copies q (12*a))) (h₄ : Route S t (copies q (11*a+16))) :
    Route S (4*t+3) {↑(a*q.x+q.y:ℕ)} := by
  rw [show 4*t+3 = t+t+(t+t)+3 by omega]
  refine ((h₁.pair h₂).pair (h₃.pair h₄)).trans ?_
  rw [←attach q.lt h]
  apply Route.get
  exact mod_nat (mod_nat (.get (by simp [copies])) (.get (by simp [copies])))
    (mod_nat (.get (by simp [copies])) (.get (by simp [copies])))

def Form (q : Pair) (j : ℕ) (z : ℝ) :=
  ∃ a : ℕ, 64*a < 2^j ∧ (z = a*(q.x:ℝ) ∨ (0 < a ∧ z = a*(q.x:ℝ)+q.y))

theorem Form.route (h : Form q j z) (r : ∀ a < 2^j, Route S t (copies q a)) :
    Route S (4*t+3) {z} := by
  obtain ⟨a,ha,rfl|⟨hp,rfl⟩⟩ := h
  · rw [←Nat.cast_mul]
    exact ((r a (by omega)).finish
      (singleton_subset_iff.mpr (mem_insert_self ..))).cost (by omega)
  · rw [←Nat.cast_mul,←Nat.cast_add]
    exact attach_route hp (r _ (by omega)) (r _ (by omega))
      (r _ (by omega)) (r _ (by omega))

def openingCost (C j n : ℕ) := (n+1)*(4*(C*(j+1))+3)

theorem Ready.install (h : Ready L C) (p : Pair) (j n : ℕ)
    (f : Pair → Finset ℝ) (hs : ∀ q, #(f q) ≤ n) (hf : ∀ q, ∀ z ∈ f q, Form q j z) :
    Route (packet L p) (openingCost C j n) {↑p.gcd} ∨
    ∃ q : Pair, q.gcd = p.gcd ∧ q.x ≤ p.x ∧
      Route (packet L p) (openingCost C j n) (f q) := by
  rcases h p j with h|⟨q,hg,hx,r⟩
  · left
    exact h.cost ((by omega : C*(j+1) ≤ 4*(C*(j+1))+3).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))
  exact .inr ⟨q,hg,hx,(Route.gather fun z hz => (hf q z hz).route r).cost
    (Nat.mul_le_mul_right _ ((hs q).trans (Nat.le_succ n)))⟩

end Printing

end ShortGCD.Packed
