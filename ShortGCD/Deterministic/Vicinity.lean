module

public import ShortGCD.Deterministic.Slice

@[expose] public section

/-! # Euclidean values near an active center

Choose the first safe index at or after the three candidates.
The bit mass up to that index controls all nearby digits. If this
move crosses any safe index, the bound improves to an absolute
multiple of `k`.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset GreedyProbe
open scoped Classical

variable {e v : ℕ → ℕ} {k h N C i j g D u : ℕ}

def budget (k : ℕ) := k^2 * reach k

lemma budget_big (_hk : 4 ≤ k) : k * reach k ≤ budget k :=
  Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)

lemma budget_reach (hk : 4 ≤ k) : reach k ≤ budget k :=
  Nat.le_mul_of_pos_left _ (show 0 < k^2 by positivity)

lemma budget_width (hk : 4 ≤ k) : 10000 * budget k ≤ width k := by
  rw [budget,← mul_assoc]
  exact width_big hk

lemma room (hk : 4 ≤ k) : k * reach k ≤ width k :=
  (budget_big hk).trans (le_trans (by have := budget_reach hk; omega : budget k ≤ 10000*budget k)
    (budget_width hk))

lemma reach_room (hk : 4 ≤ k) : reach k + 1 ≤ width k := by
  have := reach_pos k
  have := budget_width hk
  have := budget_reach hk
  omega

structure Vicinity (v : ℕ → ℕ) (k C i g D : ℕ) : Prop where
  seg : Segment v (width k+1)
  large : 4 ≤ k
  loc : i+2 ≤ reach k
  low : v (i+3) < C
  high : C ≤ v (i+2)
  left : i ≤ g
  right : g < k * reach k
  safe : Safe (bits v) k (width k) g
  first : ∀ j, i ≤ j → j < g → ¬Safe (bits v) k (width k) j
  cost : D = 2*k + (mass (bits v) (g+1) - mass (bits v) i) / 1000
  bound : D ≤ budget k

lemma Slice.location (s : Slice e N k h)
    (hl : front e h (reach k) ≤ C) (hu : C ≤ front e h 2) :
    ∃ i g D, Vicinity (front e h) k C i g D := by
  let v := front e h
  have hk := s.large
  have hs : Segment v (width k+1) := s.front_segment
  have hr := reach_room hk
  have ha := (stride_big s.pos).trans (reach_big hk)
  have hex : ∃ i, v (i+3) < C := by
    refine ⟨reach k-2,?_⟩
    rw [show reach k-2+3 = reach k+1 by omega]
    exact (hs.desc _ (by omega)).trans_le hl
  let i := Nat.find hex
  have hi : v (i+3) < C := Nat.find_spec hex
  have h₁ : i+2 ≤ reach k := by
    have : i ≤ reach k-2 := Nat.find_min' hex (by
      rw [show reach k-2+3 = reach k+1 by omega]
      exact (hs.desc _ (by omega)).trans_le hl)
    omega
  have h₂ : C ≤ v (i+2) := by
    by_cases h : i = 0
    · rw [h]; exact hu
    have hn := Nat.find_min hex (show i-1 < i by omega)
    rw [show i-1+3 = i+2 by omega] at hn
    omega
  have h₃ : k*(i+1) ≤ k*reach k := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨j,hj,hj',hsafe⟩ := s.forward.next s.pos (h₃.trans (room hk))
  have hey : ∃ g, i ≤ g ∧ Safe (bits v) k (width k) g := ⟨j,hj,hsafe⟩
  let g := Nat.find hey
  have hg : g ≤ j := Nat.find_min' hey ⟨hj,hsafe⟩
  have hg' : g < k * reach k := hg.trans_lt (hj'.trans_le h₃)
  obtain ⟨hg₀,hg₁⟩ := Nat.find_spec hey
  refine ⟨i,g,_,hs,hk,h₁,hi,h₂,hg₀,hg',hg₁,?_,rfl,?_⟩
  · intro t ht ht' ht''
    exact Nat.find_min hey ht' ⟨ht,ht''⟩
  · have hh : mass (bits v) (g+1) ≤ budget k := by
      apply (s.forward.bound _ (le_trans hg' (room hk))).trans
      rw [budget,sq,mul_assoc]
      exact Nat.mul_le_mul_left _ hg'
    unfold v at hh
    have : 4*k ≤ budget k := by
      have ht : 4 ≤ reach k := by omega
      have := Nat.mul_le_mul_left k ht
      rw [mul_comm k 4] at this
      exact this.trans (budget_big hk)
    omega

namespace Vicinity

variable (H : Vicinity v k C i g D)
include H

lemma pos : 0 < C := Nat.zero_lt_of_lt H.low
lemma min_cost : 2*k ≤ D := (Nat.le_add_right ..).trans H.cost.ge
lemma dpos : 0 < D := by have := H.large; have := H.min_cost; omega
lemma base : 2 ≤ 2^D := exp_le (a:=1) H.dpos
lemma gmem : g < width k := H.right.trans_le (room H.large)
lemma index : i+3 ≤ width k := by
  have := reach_room H.large
  have := H.loc
  omega

lemma near_bits (hi : i ≤ j) (hj : j < width k) (hv : v i ≤ (2^D)^200 * v j) :
    bits v j ≤ D := by
  rw [← pow_mul] at hv
  have h₁ := bits_from H.seg hi (by omega) hv
  have h₂ := H.cost
  have h₃ := H.left
  have h₄ := H.gmem
  have h₅ := H.large
  rcases le_total j g with h|h
  · have := H.safe j hj i (g+1) h₃ (by omega) hi (by omega) (by omega)
    omega
  · have ht := H.safe j hj i (j+1) h₃ (by omega) hi (by omega) (by omega)
    rw [mass_succ] at ht
    omega

lemma near_ratio (hi : i ≤ j) (hj : j < width k) (hv : v i ≤ (2^D)^200 * v j) :
    v j < 2^D * v (j+1) :=
  (digit_ratio H.seg (by omega : j < width k+1)).trans_le
    (Nat.mul_le_mul_right _ (exp_le (H.near_bits hi hj hv)))

lemma close (hj : j ≤ 3) : v i ≤ (2^D)^j * v (i+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht := ih (by omega)
    have hv := H.near_ratio (Nat.le_add_right i j)
      (by have := H.index; omega) (ht.trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by positivity) (by omega))))
    rw [pow_succ,mul_assoc,← Nat.add_assoc]
    exact ht.trans (Nat.mul_le_mul_left _ hv.le)

lemma comparable : v i < (2^D)^3 * C :=
  (H.close (j:=3) le_rfl).trans_lt (Nat.mul_lt_mul_of_pos_left H.low (by positivity))


lemma cheaper (hg : v i ≤ (2^D)^44 * v g) : D ≤ 3*k := by
  rw [← pow_mul] at hg
  have h₁ := bits_from H.seg H.left (Nat.le_succ_of_le H.gmem.le) hg
  have h₂ := H.safe.self H.gmem
  have h₃ := H.cost
  rw [mass_succ] at h₃
  have := H.large
  omega

lemma crossing {C' : ℕ} (hl : C ≤ (2^D)^41 * C') (hj : j < width k)
    (hs : Safe (bits v) k (width k) j) (h₁ : C' < v j) (h₂ : v j ≤ C) :
    D ≤ 3*k ∧ i ≤ j ∧ j ≤ i+300*k := by
  have hi : i ≤ j := by
    by_contra! hh
    have ht := H.seg.mono (show j+1 ≤ i+2 by omega) (by have := H.index; omega)
    have hu := H.seg.desc j (by omega)
    have := H.high
    omega
  have hg : g ≤ j := le_of_not_gt fun h => H.first _ hi h hs
  have ht : v i ≤ (2^D)^44 * v j := by
    rw [show 44 = 3+41 by decide,pow_add,mul_assoc]
    exact H.comparable.le.trans (Nat.mul_le_mul_left _
      (hl.trans (Nat.mul_le_mul_left _ h₁.le)))
  have hc := H.cheaper (ht.trans (Nat.mul_le_mul_left _ (H.seg.mono hg (by omega))))
  rw [← pow_mul] at ht
  have := distance H.seg (by omega) ht
  have := H.large
  exact ⟨hc,hi,by omega⟩

end Vicinity

end ShortGCD.Deterministic.Initialization
