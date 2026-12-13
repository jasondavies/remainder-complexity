module

public import ShortGCD.Acceleration.OneBand

@[expose] public section

/-! # Passage from one threshold to the next

Cut at edges above the upper threshold. Each cut adds just one
endpoint allowance, and the edge itself contributes to neither
truncated sum.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic.Initialization
open scoped Classical

variable {S : ℕ → Prop} {e : ℕ → ℕ} {H w g k m l i j N : ℕ}


def excess (k : ℕ) (e : ℕ → ℕ) (i : ℕ) := if k < edge e i then 1 else 0
abbrev count (k : ℕ) (e : ℕ → ℕ) := mass (excess k e)
def parts (k : ℕ) (e : ℕ → ℕ) (n : ℕ) := count k e n + 1

theorem parts_le (k m N : ℕ) (e : ℕ → ℕ) :
    k * parts k e N ≤ low m e N + k * parts m e N := by
  have h : mass (fun i => k*excess k e i) N ≤
      mass (fun i => below m e i + k*excess m e i) N := by
    apply mass_le
    intro i _
    unfold below excess
    split_ifs <;> simp only [mul_one,mul_zero] <;> omega
  rw [mass_scale,mass_add,mass_scale] at h
  unfold parts count low
  rw [Nat.mul_succ,Nat.mul_succ]
  omega

theorem parts_size (k N : ℕ) (e : ℕ → ℕ) : k * parts k e N ≤ mass (edge e) N + k := by
  have h : mass (fun i => k*excess k e i) N ≤ mass (edge e) N := by
    apply mass_le
    intro i _
    unfold excess
    split <;> simp only [mul_one,mul_zero] <;> omega
  rw [mass_scale] at h
  unfold parts count
  rw [Nat.mul_succ]
  omega

theorem count_positions (s : Segment e N) (k : ℕ) :
    N ≤ 2*(low k e N + parts k e N) := by
  let u := fun i => below k e i + excess k e i
  have hh : ∀ i < N, 0 < edge e i → 0 < u i := by
    intro i _ h
    unfold u below excess
    split_ifs <;> omega
  have hv : ∀ i ≤ N, i ≤ 2*mass u i + 1 := by
    intro i hi
    induction i using Nat.strong_induction_on with
    | h i ih =>
      match i with
      | 0 | 1 => omega
      | j+2 =>
        have := ih j (by omega) (by omega)
        have h₁ := hh j (by omega)
        have h₂ := hh (j+1) hi
        have h₃ := pair_edge s hi
        rw [mass_succ,mass_succ]
        omega
  have ht := hv N le_rfl
  unfold u at ht
  rw [mass_add] at ht
  unfold low parts count
  omega

theorem split_low (e : ℕ → ℕ) (k i j : ℕ) :
    low k e (i+j) = low k e i + low k (fun n => e (i+n)) j :=
  (mass_forward (below k e) i j).symm

theorem split_count (e : ℕ → ℕ) (k i j : ℕ) :
    count k e (i+j) = count k e i + count k (fun n => e (i+n)) j :=
  (mass_forward (excess k e) i j).symm

theorem split_at (h : i+1+j = N) (hm : m < edge e i) (hk : k ≤ m) :
    low k e N = low k e i + low k (fun n => e (i+1+n)) j ∧
    low m e N = low m e i + low m (fun n => e (i+1+n)) j ∧
    parts m e N = parts m e i + parts m (fun n => e (i+1+n)) j := by
  have hl : ∀ u ≤ m, low u e (i+1) = low u e i := by
    intro u hu
    rw [low,mass_succ,below,ite_eq_right (by omega),add_zero]
  have hc : count m e (i+1) = count m e i + 1 := by
    rw [count,mass_succ,excess,ite_eq_left hm]
  rw [← h,split_low e k (i+1),hl k hk,split_low e m (i+1),hl m le_rfl]
  unfold parts
  rw [split_count e m (i+1),hc]
  omega


theorem Sample.components (s : Sample S e N w g) (q : Scale H k l)
    (hk : k ≤ m) (hno : ¬Success S H w g) :
    2*l*low k e N ≤ (l+3)*low m e N + l*slack H k l*parts m e N := by
  induction N using Nat.strong_induction_on generalizing e with
  | h N ih =>
    by_cases hh : ∃ i < N, m < edge e i
    · obtain ⟨i,hi,hm⟩ := hh
      let j := N-(i+1)
      have he : i+1+j=N := by unfold j; omega
      have h₁ : Sample S e i w g := by simpa using s.take 0 i (by omega)
      have h₂ := s.take (i+1) j he.le
      have h₃ := ih i hi h₁
      have h₄ := ih j (by omega) h₂
      obtain ⟨ha,hb,hc⟩ := split_at he hm hk
      rw [ha,hb,hc,mul_add,mul_add (l+3),mul_add (l*slack H k l)]
      omega
    · push Not at hh
      have he : low m e N = mass (edge e) N := by
        apply le_antisymm (mass_le (fun i _ => below_le))
        exact mass_le (by
          intro i hi
          rw [below,ite_eq_left (hh i hi)])
      have ht := s.one_band q hno
      have hu := Nat.le_mul_of_pos_right (l*slack H k l)
        (show 0 < parts m e N by unfold parts; omega)
      rw [he,← total_edge k,mul_add, Nat.add_mul, Nat.add_mul (l) 3]
      rw [Nat.add_mul] at ht
      rw [mul_assoc]
      omega

end ShortGCD.Acceleration
