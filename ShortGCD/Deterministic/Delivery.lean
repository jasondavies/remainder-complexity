module

public import ShortGCD.Deterministic.Transport

@[expose] public section

/-! # Routing shifts to their requested outputs

On occurrences of the chosen multiplier we can increase the
displacement by either prescribed increment. The live set retains
the two inputs so that each Euclidean operand can be regenerated.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open scoped Classical

variable {e : ℕ → ℕ} {k h N C Y x y i j z M L d : ℕ} {ms : List ℕ}

def amount (M x y i j : ℕ) := i*(M*x) + j*(M*y)

lemma feed (hc : i+j ≤ (L::ms).count M) (x y : ℕ) :
    ∃ f i' j', (f = 0 ∨ f = x ∨ f = y) ∧ i'+j' ≤ ms.count M ∧
      L*f + amount M x y i' j' = amount M x y i j := by
  simp only [List.count_cons,beq_iff_eq] at hc
  by_cases hh : i+j ≤ ms.count M
  · exact ⟨0,i,j,.inl rfl,hh,by simp⟩
  have he : L = M := by split at hc <;> omega
  subst L
  simp only [ite_true] at hc
  cases i with
  | succ i =>
    exact ⟨x,i,j,.inr (.inl rfl),by omega,by unfold amount; rw [Nat.succ_mul]; omega⟩
  | zero =>
    cases j with
    | succ j =>
      exact ⟨y,0,j,.inr (.inr rfl),by omega,by unfold amount; rw [Nat.succ_mul]; omega⟩
    | zero => omega

lemma amount_le (hi : i ≤ k) (hj : j ≤ k) (hxy : y < x)
    (hk : 4*k ≤ budget k) (hm : M ≤ cap k) :
    amount M x y i j ≤ limit k ^ 13 * x := by
  have hb : M ≤ limit k ^ 12 := by
    refine hm.trans ?_
    rw [limit,← pow_mul]
    exact exp_le (by omega)
  have hu : i+j ≤ limit k := (show i+j ≤ budget k by omega).trans Nat.lt_two_pow_self.le
  calc
    _ ≤ i*(M*x)+j*(M*x) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hxy.le)) _
    _ = (i+j)*M*x := by ring
    _ ≤ limit k * limit k ^ 12 * x := Nat.mul_le_mul_right _ (Nat.mul_le_mul hu hb)
    _ = _ := by rw [← pow_succ']

structure Protected (e : ℕ → ℕ) (N k h z : ℕ) : Prop where
  final : z ≤ e (N+1)
  scale : 2^width k * z ≤ front e h 2

lemma fee_bound (hk : 4 ≤ k) : fee k ≤ width k :=
  (Nat.mul_le_mul_right _ (by decide : 42 ≤ 10000)).trans (budget_width hk)

lemma Protected.le (hz : Protected e N k h z) (hk : 4 ≤ k)
    (hc : front e h 2 ≤ limit k ^ 42 * C) : z ≤ C := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (limit_pos k) 42)
  refine le_trans ?_ (hz.scale.trans hc)
  rw [limit_pow]
  exact Nat.mul_le_mul_right _ (exp_le (fee_bound hk))

local notation "V" => front e h
local notation "U" => front e h 2

namespace Slice

variable (s : Slice e N k h) (hz : Protected e N k h z)
include s hz

lemma build_front (hj : j ≤ width k) : Build z {e 0,e 1} 3 (N+1) (V j) :=
  build_euclid s.seg hz.final (by have := s.after; omega)

lemma build_residue (hr : ∃ i ≤ width k, residue e h i = C) :
    Build z {e 0,e 1} 9 ((N+1)+(N+1)+1) C := by
  obtain ⟨i,hi,rfl⟩ := hr
  have ha := s.after
  have hb := s.space
  have hc := s.pos
  have h₀ := build_euclid s.seg hz.final (n:=h+1-i) (by omega)
  have h₁ := s.build_front hz (j:=2) (by omega)
  have hu : z ≤ U := hz.final.trans (s.seg.mono (by omega) le_rfl)
  exact h₀.rem h₁ hu

theorem begin_plan (c : Cluster e k h C x y) :
    Plan z {e 0,e 1} (4*((N+1)+(N+1)+1)) (live (e 0) (e 1) C x y 0) := by
  have h₀ := s.build_residue hz c.center
  have h₁ := s.build_residue hz c.plusX
  have h₂ := s.build_residue hz c.plusY
  have hw : #({e 0,e 1} : Finset ℕ) ≤ 2 :=
    (card_insert_le ..).trans (by simp)
  unfold live
  rw [add_zero]
  exact h₀.four h₁ h₂ h₀ (by omega)

theorem deliver (hr : Route V k C Y ms) (hc : U ≤ limit k ^ 42 * C)
    (hx : boxes k * x < U) (hxy : y < x) (ht : i+j ≤ ms.count M)
    (hd : d+amount M x y i j ≤ limit k ^ 13*x) :
    Plan z (live (e 0) (e 1) C x y d) (4*(N+1+2)*ms.length)
      (live (e 0) (e 1) Y x y (d+amount M x y i j)) := by
  induction hr generalizing d i j with
  | stop =>
    simp only [List.count_nil] at ht
    rw [show i = 0 by omega,show j = 0 by omega,amount,zero_mul,zero_mul,zero_add,
      add_zero,List.length_nil,mul_zero]
    exact .drop (Subset.refl _)
  | @step C X Y j₀ L ms hl hj hm tail ih =>
    obtain ⟨f,i',j',hf,ht',he⟩ := feed ht x y
    have hc' := s.move_high hl hm
    have hd' : d+L*f+amount M x y i' j' ≤ limit k ^ 13*x := by omega
    have hu : 2 ≤ limit k :=
      exp_le (a:=1) ((reach_pos k).trans_le (budget_reach s.large))
    have h₁ := transport_live (s.build_front hz hj) hm hu (hz.le s.large hc')
      (d:=d) (by omega) hxy hf (margin_room s.large hx hc)
    have h₂ := ih hc' ht' hd'
    rw [add_assoc d,he] at h₂
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact h₁.trans h₂

end Slice

end ShortGCD.Deterministic.Initialization
