module

public import ShortGCD.Deterministic.Route
public import ShortGCD.Deterministic.Cluster

@[expose] public section

/-! # A repeated multiplier

Counting all crossed sites forces one small multiplier to occur
at least twice the coefficient allowance. We also bound the length
of the route and the scale of its last center.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open scoped Classical

variable {e : ℕ → ℕ} {k h N C X Y M : ℕ} {ms : List ℕ}

def fee (k : ℕ) := 42 * budget k

lemma limit_pow (k : ℕ) : limit k ^ 42 = 2^fee k := by
  rw [limit,← pow_mul,mul_comm,fee]

lemma limit_pos (k : ℕ) : 0 < limit k := pow_pos (by decide) _

lemma count_room (hk : 4 ≤ k) :
    k * (10*k + 301*k*((cap k+1)*(2*k))) < reach k := by
  have hc : 0 < cap k := by unfold cap; positivity
  have h₁ : k*k ≤ k^3 * cap k := by
    rw [← sq]
    exact (Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 2 ≤ 3)).trans
      (Nat.le_mul_of_pos_right _ hc)
  calc
    _ ≤ k * (10*k + 301*k*((2*cap k)*(2*k))) := by
      gcongr
      omega
    _ ≤ 2^11 * k^3 * cap k := by nlinarith only [h₁,Nat.zero_le (k^3 * cap k)]
    _ ≤ 2^11 * (2^k)^3 * 2^(36*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    _ < _ := by
      rw [← pow_mul,← pow_add,← pow_add]
      exact exp_lt (by omega)

lemma repeat_some (hk : 4 ≤ k)
    (h : reach k ≤ k * (10*k + 301*k * cheap k ms)) :
    ∃ M ≤ cap k, 2*k ≤ ms.count M := by
  by_contra! hf
  have h₁ : cheap k ms ≤ (cap k+1)*(2*k) := by
    exact mass_upper (f:=fun i => ms.count i)
      (fun i hi => (hf i (Nat.le_of_lt_succ hi)).le)
  have h₂ := Nat.mul_le_mul_left k (Nat.add_le_add_left (Nat.mul_le_mul_left (301*k) h₁) (10*k))
  exact (count_room hk).not_ge (h.trans h₂)

namespace Slice

local notation "V" => front e h

variable (s : Slice e N k h)
include s

lemma high_count (hc : V 2 ≤ 2^(4*k)*C) :
    reach k ≤ k * (10*k + #(safeBelow V k C)) := by
  let S := sites (bits V) k (width k) (reach k)
  have hk := s.large
  have hr := reach_room hk
  have ht := (stride_big s.pos).trans (reach_big hk)
  have hh : S ⊆ range (10*k) ∪ safeBelow V k C := by
    intro j hj
    by_cases hi : j < 10*k
    · exact mem_union_left _ (mem_range.mpr hi)
    apply mem_union_right
    apply mem_filter.mpr
    have hj' := mem_range.mp (mem_filter.mp hj).1
    refine ⟨hj,Nat.le_of_mul_le_mul_left ?_ (show 0 < 2^(4*k) by positivity)⟩
    exact (decay s.front_segment (i:=2) (j:=j) (t:=4*k) (by omega) (by omega)).trans hc
  have h₀ := s.forward.dense (reach k) (by omega) (by omega)
  have ha := (card_le_card hh).trans (card_union_le ..)
  rw [card_range] at ha
  exact h₀.trans (Nat.mul_le_mul_left _ ha)

lemma repeated (hu : C ≤ V 2) (hc : V 2 ≤ 2^(4*k)*C) :
    ∃ Y ms M, Route V k C Y ms ∧ 0 < M ∧ M ≤ cap k ∧ 2*k ≤ ms.count M := by
  obtain ⟨Y,ms,hr,hl⟩ := s.route hu
  have hh := (s.high_count hc).trans (Nat.mul_le_mul_left k (Nat.add_le_add_left hl (10*k)))
  obtain ⟨M,hM,ht⟩ := repeat_some s.large hh
  exact ⟨Y,ms,M,hr,hr.pos (Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) s.pos) ht),hM,ht⟩

lemma budget_lower : 4*k ≤ budget k := by
  have := (stride_big s.pos).trans (reach_big s.large)
  exact (show 4*k ≤ reach k by omega).trans (budget_reach s.large)

lemma initial_high (hc : V 2 ≤ 2^(4*k)*C) : V 2 ≤ limit k ^ 42 * C :=
  hc.trans (Nat.mul_le_mul_right _
    ((exp_le s.budget_lower).trans (Nat.le_self_pow (by decide) _)))

lemma move_high {j : ℕ} (hl : V (reach k) ≤ C)
    (hm : Move C (V j) (limit k) M X) : V 2 ≤ limit k ^ 42 * X := by
  have h₀ := s.lower (i:=reach k) (by have := reach_room s.large; omega)
  rw [show 42 = 41+1 by decide,pow_succ',mul_assoc]
  exact h₀.trans (Nat.mul_le_mul (exp_le (budget_big s.large)) (hl.trans hm.margin))

lemma route_high (hr : Route V k C Y ms) (hc : V 2 ≤ limit k ^ 42 * C) :
    V 2 ≤ limit k ^ 42 * Y := by
  induction hr with
  | stop => exact hc
  | step hl _ hm _ ih => exact ih (s.move_high hl hm)

lemma route_length (hr : Route V k C Y ms) (hu : C ≤ V 2)
    (hc : V 2 ≤ 2^(4*k)*C) : ms.length ≤ fee k := by
  have hh := hr.shrinks.trans (hu.trans (s.route_high hr (s.initial_high hc)))
  have hp : 0 < Y := Nat.pos_of_mul_pos_left
    (s.upos.trans_le (s.route_high hr (s.initial_high hc)))
  rw [limit_pow] at hh
  exact le_exponent (Nat.le_of_mul_le_mul_right hh hp)

end Slice

end ShortGCD.Deterministic.Initialization
