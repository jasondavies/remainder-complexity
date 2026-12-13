module

public import ShortGCD.Lucas.Circuit
public import ShortGCD.Lucas.Restart
public import ShortGCD.Acceleration.Combine

@[expose] public section

/-! # Logarithmic time in the index of a Lucas suffix

For the same fixed deterministic program both the general bound
and the bound for every occurrence of a repeated quotient suffix
hold. No parameter of the promise is supplied to the program.
-/

noncomputable section

namespace ShortGCD.Lucas

open Deterministic Register

variable {c g i j k m n r s t x y z : ℕ}

def scaled (g c n : ℕ) : Pair := (g*U c n,g*U c (n-1))

theorem scaled_gcd (c g : ℕ) (hn : 0 < n) :
    Nat.gcd (scaled g c n).1 (scaled g c n).2 = g := by
  change Nat.gcd (g*(pair c n).1) (g*(pair c n).2) = g
  rw [Nat.gcd_mul_left,pair_gcd _ hn,mul_one]

lemma step_index (hc : 0 < c) (hn : 0 < n) :
    ∃ m, 0 < m ∧ m ≤ n ∧ turn (pair c n) = pair c m := by
  by_cases hl : 4 ≤ n
  · exact ⟨n-1,by omega,by omega,turn_large hc hl⟩
  interval_cases n
  · exact ⟨1,by decide,by decide,by simp [turn,pair]⟩
  · exact ⟨1,by decide,by decide,by simp [turn,pair,Nat.mod_one]⟩
  · rcases (show 1 ≤ c from hc).eq_or_lt with e|e
    · exact ⟨1,by decide,by decide,by simp [← e,turn,pair,Nat.mod_one]⟩
    refine ⟨2,by decide,by decide,?_⟩
    rw [turn,ite_eq_right (by simpa [pair] using hc.ne')]
    simp only [pair,show 3-1 = 2 by decide,mod_first]
    simp [Nat.mod_eq_of_lt e]

lemma scale_turn (hg : 0 < g) (c n : ℕ) :
    turn (scaled g c n) = (g*(turn (pair c n)).1,g*(turn (pair c n)).2) := by
  simp only [turn,scaled,pair,mul_eq_zero,hg.ne',false_or,Nat.mul_mod_mul_left]
  by_cases h : U c (n-1) = 0 <;> simp only [h,ite_false,ite_true]

lemma suffix (hc : 0 < c) (hg : 0 < g) (hn : 0 < n) (i : ℕ) :
    ∃ m, 0 < m ∧ m ≤ n ∧ turn^[i] (scaled g c n) = scaled g c m := by
  induction i with
  | zero => exact ⟨n,hn,le_rfl,rfl⟩
  | succ i ih =>
    obtain ⟨m,hm,hl,he⟩ := ih
    obtain ⟨k,hk,hk',ht⟩ := step_index hc hm
    refine ⟨k,hk,hk'.trans hl,?_⟩
    rw [Function.iterate_succ_apply',he,scale_turn hg,ht]
    rfl

def specialized := (Restart.delay Circuit.loop).sorted

/-- One unchecked search includes the necessary restarts. -/
theorem hit {a b : ℕ} (hc : 0 < c) (hg : 0 < g) (hn : 0 < n)
    (he : turn^[j] (max a b,min a b) = scaled g c n) :
    specialized.Hit (specialized.boot a b) (3*(j+4*bitLength n)) (Nat.gcd a b) := by
  let A := (max a b,min a b)
  have h : Nat.gcd A.1 A.2 = g := by
    rw [← turns_gcd A j,show turn^[j] A = _ from he,scaled_gcd _ _ hn]
  have hp : 0 < j+4*bitLength n := by have := bitLength_pos n; omega
  unfold specialized
  rw [Cycle.sorted_boot,← sorted_gcd a b]
  apply Restart.schedule (a:=A) Circuit.loop hp
  intro d hd _
  obtain ⟨m,hm,hl,hf⟩ := suffix hc hg hn (d-j)
  have ht : turn^[d] A = scaled g c m := by
    rw [← hf,← show turn^[j] A = _ from he,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
  obtain ⟨t,ht',hr⟩ := Circuit.returns hc hm
  have hl' : Nat.log 2 m ≤ Nat.log 2 n := Nat.log_mono_right hl
  refine ⟨t,by unfold bitLength; omega,?_⟩
  rw [ht,h]
  simpa only [scaled,mul_one] using Cycle.Returns.scale hg hr

theorem program :
    ∃ k ≥ 2, ∃ P : Program k, P.Deterministic ∧ Efficient P ∧ Acceleration.Rate P ∧
      ∃ K : ℕ, ∀ a b j g c n, 0 < g → 0 < c → 0 < n →
        turn^[j] (max a b,min a b) = scaled g c n →
        time P a b ≤ K*(j+bitLength n) := by
  obtain ⟨k,hk,P,hd,he,hr,K,hK⟩ := Acceleration.with_search specialized
  refine ⟨k,hk,P,hd,he,hr,K*13,?_⟩
  intro a b j g c n hg hc hn ha
  apply (hK a b _ (hit hc hg hn ha)).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by have := bitLength_pos n; omega)


end ShortGCD.Lucas
