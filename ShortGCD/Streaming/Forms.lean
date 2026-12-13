module

public import Mathlib

@[expose] public section

/-! # Controlling all remainder terms on a box of inputs

At each depth we will choose a box on which each term is linear
and is either identically zero or positive. We use a small radix
perturbation of an integer point to avoid accidental cancellations.
-/

namespace ShortGCD.Streaming.Lower

open Finset

variable {m k n B H d : ℕ}

abbrev Point (m : ℕ) := Fin m → ℕ
abbrev Row (m : ℕ) := Fin m → ℤ

/-- An arbitrary number of gates in each of n parallel rounds.
Totalising the operation at zero only enlarges the available set. -/
inductive Term : ℕ → (Point m → ℕ) → Prop
  | input (i : Fin m) : Term 0 (fun x => x i)
  | zero : Term 0 (fun _ => 0)
  | keep {n f} : Term n f → Term (n+1) f
  | rem {n f g} : Term n f → Term n g → Term (n+1) (fun x => f x % g x)

theorem Term.bound {x : Point m} {f : Point m → ℕ}
    (h : Term n f) (hv : ∀ i, x i ≤ B) : f x ≤ B := by
  induction h with
  | input i => exact hv _
  | zero => exact Nat.zero_le _
  | keep _ ih => exact ih
  | rem _ _ ih _ => exact (Nat.mod_le _ _).trans ih

def dot (c : Row m) (x : Point m) : ℤ := ∑ i, c i * x i

def Small (B : ℕ) (c : Row m) : Prop := ∀ i, |c i| ≤ (B : ℤ)

def Near (u x : Point m) (d : ℕ) : Prop :=
  0 < d ∧ ∀ i, |(x i : ℤ) - d * (u i : ℤ)| ≤ d

variable {u v x y : Point m} {c r : Row m}

theorem near_self (u : Point m) : Near u u 1 := by simp [Near]

lemma Small.mono (h : Small B c) (hb : B ≤ H) : Small H c :=
  fun i => (h i).trans (by exact_mod_cast hb)

def difference (c r : Row m) (q : ℕ) : Row m := fun i => c i - q * r i

theorem Small.difference {q : ℕ} (hc : Small B c) (hr : Small B r) :
    Small ((q+1)*B) (difference c r q) := by
  intro i
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg q)]
  push_cast
  nlinarith only [hc i,mul_le_mul_of_nonneg_left (hr i) (Int.natCast_nonneg q)]

lemma dot_difference (c r : Row m) (q : ℕ) (x : Point m) :
    dot (difference c r q) x = dot c x - q * dot r x := by
  unfold dot difference
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma dot_error {R : ℕ} (h : Small B c)
    (hv : ∀ i, |(x i : ℤ) - d * (u i : ℤ)| ≤ R) :
    |dot c x - d * dot c u| ≤ (m:ℤ) * B * R := by
  unfold dot
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _ : Fin m, (B:ℤ) * R)
  · apply sum_le_sum
    intro i _
    rw [mul_left_comm (d:ℤ),← mul_sub,abs_mul]
    exact mul_le_mul (h i) (hv i) (abs_nonneg _) (by positivity)
  · simp [mul_assoc]

lemma positive {M : ℕ} (h : Small B c) (hv : Near v x d)
    (hm : m*B < M) (hc : (M:ℤ) ≤ dot c v) : 0 < dot c x := by
  have ht := (abs_le.mp (dot_error h hv.2)).1
  have hp : (m:ℤ)*B < dot c v := lt_of_lt_of_le (by exact_mod_cast hm) hc
  have hd : (0:ℤ) < d := by exact_mod_cast hv.1
  linarith only [ht,mul_lt_mul_of_pos_right hp hd]

/-- The integer digits at a radix strictly larger than every coefficient
cannot cancel. Look at the least place with a nonzero coefficient. -/
lemma radix {p : ℕ} (h : Small H c) (hp : H < p)
    (hz : (p:ℤ)^m ∣ ∑ i, c i * (p:ℤ)^i.val) : c = 0 := by
  by_contra hn
  let S := univ.filter (fun i => c i ≠ 0)
  have he : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hm⟩ := exists_min_image S Fin.val he
  have hnz := (mem_filter.mp hj).2
  have hd : (p:ℤ)^(j.val+1) ∣ c j * (p:ℤ)^j.val := by
    have h₀ := dvd_trans (pow_dvd_pow (p:ℤ) j.isLt) hz
    rw [← add_sum_erase _ _ (mem_univ j)] at h₀
    apply (dvd_add_left ?_).mp h₀
    apply Finset.dvd_sum
    intro i hi
    by_cases h' : c i = 0
    · simp [h']
    have he : j.val ≤ i.val := hm i (mem_filter.mpr ⟨mem_univ _,h'⟩)
    have hi' : j.val ≠ i.val := fun hh => (mem_erase.mp hi).1 (Fin.ext hh.symm)
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (lt_of_le_of_ne he hi')) _
  rw [pow_succ,mul_comm (c j)] at hd
  have hp' : (p:ℤ) ≠ 0 := by omega
  have ha := (mul_dvd_mul_iff_left (pow_ne_zero j.val hp')).mp hd
  exact hnz (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ha (by
    have := abs_le.mp (h j)
    omega))

def Separated (H : ℕ) (v : Point m) : Prop :=
  ∀ c, Small H c → (dot c v = 0 → c = 0) ∧ (0 < dot c v → (m:ℤ)*H < dot c v)

lemma Separated.nonneg {H d : ℕ} (hv : Separated H v) (hn : Near v x d)
    (hs : Small H c) (hc : 0 ≤ dot c v) :
    0 ≤ dot c x ∧ (dot c x = 0 ↔ dot c v = 0) := by
  rcases hc.eq_or_lt with he|hl
  · have := (hv c hs).1 he.symm
    subst c
    simp [dot]
  · have h' := positive (M:=m*H+1) hs hn (Nat.lt_succ_self _) (by
      have := (hv c hs).2 hl
      push_cast
      omega)
    exact ⟨h'.le,iff_of_false h'.ne' hl.ne'⟩

/-- The new center. The high part is a scaled copy of the old center,
while the low part remembers which coordinate this is. -/
def lift (u : Point m) (p W : ℕ) : Point m :=
  fun i => W * (2*W*p^m*u i + p^i.val)

theorem separate_lift {p W : ℕ} (hp : H < p) (hW : m*H < W) (u : Point m) :
    Separated H (lift u p W) := by
  intro c hc
  have hw : (0:ℤ) < W := by omega
  have he : dot c (lift u p W) =
      W * ((p:ℤ)^m * (2 * W * dot c u) + ∑ i, c i * (p:ℤ)^i.val) := by
    unfold dot lift
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  constructor
  · rw [he,mul_eq_zero]
    intro h
    have h₁ := h.resolve_left hw.ne'
    apply radix hc hp
    rw [show ∑ i, c i * (p:ℤ)^i.val = -((p:ℤ)^m * (2 * W * dot c u)) by linarith]
    exact dvd_neg.mpr (dvd_mul_right ..)
  · rw [he]
    intro h
    apply lt_of_lt_of_le (b:=(W:ℤ)) (by exact_mod_cast hW)
    exact le_mul_of_one_le_right hw.le (Int.add_one_le_of_lt (pos_of_mul_pos_right h hw.le))

end ShortGCD.Streaming.Lower
