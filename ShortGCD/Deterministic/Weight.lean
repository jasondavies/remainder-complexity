module

public import ShortGCD.Deterministic.Mass

@[expose] public section

/-! # Controlling the influence of large digits

Use the sum of bit lengths as the distance along the sequence.
A digit of size `d` can spoil at most `20000*d` units of mass.
Charging the entire spoiled region before choosing a cut gives
density estimates on all the selected prefixes at once.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open scoped Classical

variable {d : ℕ → ℕ} {i j n K M N m p : ℕ}

def small (d : ℕ → ℕ) (K i : ℕ) := if d i < K then d i else 0
def medium (d : ℕ → ℕ) (K M i : ℕ) :=
  if K ≤ d i ∧ d i < M then d i else 0

def Spoils (d : ℕ → ℕ) (K M j i : ℕ) : Prop :=
  K ≤ d j ∧ d j < M ∧ mass d j ≤ mass d i + 10000*d j ∧
    mass d (i+1) ≤ mass d j + 10000*d j

def Good (d : ℕ → ℕ) (N K M i : ℕ) : Prop :=
  d i < K ∧ ∀ j < N, ¬Spoils d K M j i

def credit (d : ℕ → ℕ) (N K M i : ℕ) :=
  if Good d N K M i then d i else 0

def penalty (d : ℕ → ℕ) (N K M m i : ℕ) :=
  if M ≤ d i then (m+2)*K else d i - credit d N K M i

def huge (d : ℕ → ℕ) (M m K i : ℕ) :=
  if M ≤ d i then (m+2)*K else 0

def charge (d : ℕ → ℕ) (K M j i : ℕ) :=
  if Spoils d K M j i then d i else 0

lemma credit_bound (d : ℕ → ℕ) (N K M i : ℕ) : credit d N K M i ≤ K := by
  unfold credit
  split
  next h => exact h.1.le
  omega

lemma charge_bound (d : ℕ → ℕ) (K M j n : ℕ) :
    mass (charge d K M j) n ≤ 20000 * medium d K M j := by
  by_cases h : K ≤ d j ∧ d j < M
  · let y := mass d j
    let R := 10000 * d j
    let F (i : ℕ) := min (mass d i + R - y) (2*R)
    suffices mass (charge d K M j) n ≤ F n by
      rw [medium,ite_eq_left h]
      exact this.trans ((min_le_right _ _).trans (by dsimp [R]; omega))
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mass_succ]
      have hm := mass_mono d n.le_succ
      rw [charge]
      split
      next hs =>
        obtain ⟨_,_,hl,hu⟩ := hs
        dsimp [F,R,y] at ih ⊢
        rw [mass_succ] at hu ⊢
        omega
      next =>
        rw [Nat.add_zero]
        exact ih.trans (min_le_min (Nat.sub_le_sub_right (Nat.add_le_add_right hm _) _) le_rfl)
  · have he : charge d K M j = fun _ => 0 := by
      funext i
      exact ite_eq_right fun hs => h ⟨hs.1,hs.2.1⟩
    simp [he,mass_const]

lemma all_charges (d : ℕ → ℕ) (K M N : ℕ) :
    mass (fun i => mass (fun j => charge d K M j i) N) N ≤
      20000 * mass (medium d K M) N := by
  rw [← mass_scale]
  change (∑ i ∈ range N, ∑ j ∈ range N, charge d K M j i) ≤ _
  rw [sum_comm]
  exact mass_le (f:=fun j => mass (charge d K M j) N) fun _ _ => charge_bound ..

lemma penalty_le (hi : i < N) :
    penalty d N K M m i ≤ huge d M m K i + mass (fun j => charge d K M j i) N := by
  unfold penalty huge
  split
  · omega
  next h =>
    by_cases hg : Good d N K M i
    · simp [credit, hg]
    have hb : ∃ j < N, Spoils d K M j i := by
      by_cases hl : d i < K
      · exact by
          by_contra! hh
          exact hg ⟨hl,hh⟩
      exact ⟨i,hi,by unfold Spoils; rw [mass_succ]; omega⟩
    obtain ⟨j,hj,hs⟩ := hb
    have he : d i = charge d K M j i := (ite_eq_left hs).symm
    exact le_trans (Nat.sub_le ..) (by
      rw [Nat.zero_add]
      exact he.le.trans (single_le_sum (f:=fun j => charge d K M j i)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)))

lemma huge_le (d : ℕ → ℕ) (M m K N : ℕ) :
    M * mass (huge d M m K) N ≤ ((m+2)*K) * mass d N := by
  rw [← mass_scale,← mass_scale]
  apply mass_le
  intro i _
  unfold huge
  split
  next h => rw [Nat.mul_comm M]; exact Nat.mul_le_mul_left _ h
  simp

lemma mass_small (d : ℕ → ℕ) (N K M m : ℕ) (h : K ≤ M) :
    mass (small d K) N ≤ mass (credit d N K M) N + mass (penalty d N K M m) N := by
  rw [← mass_add]
  apply mass_le
  intro i _
  unfold small penalty
  split_ifs <;> omega


lemma weighted_cut (hk : 0 < K) (hKM : K ≤ M) (hN : M ≤ N)
    (hM : 100 * ((m+2)*K) * (p+1) ≤ M)
    (hU : N ≤ 2*mass (small d K) N) (hd : mass d N ≤ p*N)
    (hband : 10^8 * mass (medium d K M) N ≤ mass (small d K) N) :
    ∃ h, m+2 ≤ h ∧ h+(m+2) < N ∧ Good d N K M h ∧
      PassRight (credit d N K M) (penalty d N K M m) N h ∧
      PassLeft (credit d N K M) (penalty d N K M m) h := by
  have h₀ : 100 * ((m+2)*K) ≤ N :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos p)).trans (hM.trans hN)
  have h₁ : 100 * mass (huge d M m K) N ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (hk.trans_le hKM)
    rw [mul_left_comm]
    calc
      _ ≤ 100 * (((m+2)*K) * (p*N)) :=
        Nat.mul_le_mul_left _ ((huge_le ..).trans (Nat.mul_le_mul_left _ hd))
      _ = 100 * ((m+2)*K) * p * N := by ring
      _ ≤ M*N := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ p.le_succ).trans hM)
  have h₂ : mass (penalty d N K M m) N ≤ mass (huge d M m K) N +
      20000 * mass (medium d K M) N := by
    refine le_trans (mass_le (fun i hi => penalty_le hi)) ?_
    rw [mass_add]
    exact Nat.add_le_add_left (all_charges ..) _
  have h₃ := mass_small d N K M m hKM
  have h₄ := Nat.le_mul_of_pos_right (m+2) hk
  obtain ⟨h,hl,hr,hc,hs,ht⟩ := cut (credit_bound d N K M) (w:=penalty d N K M m)
    (m:=m+2) (N:=N) (by omega) (by omega)
  refine ⟨h,hl,hr,?_,hs,ht⟩
  by_contra hf
  simp [credit,hf] at hc

end ShortGCD.Deterministic.Initialization
