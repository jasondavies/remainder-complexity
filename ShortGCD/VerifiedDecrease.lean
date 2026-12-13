module

public import ShortGCD.WordGrid

@[expose] public section

/-! # Certifying very large decreases with few tests

All the conditions in a chain can be tested by remainders and zero
tests on the displayed witnesses. The lower bound does not assume that
they have been constructed correctly. For honest data the successive
witnesses can be formed by a fixed number of word operations per step.

This addresses checking progress in a proposed calculation. It gives
no bound on the cost of finding its initial state deterministically.
-/

namespace ShortGCD.FixedRegister.Decrease

variable {a b n u v w x y : ℕ}

/-- Two calls suffice for strict comparison on positive inputs. -/
theorem less_iff (ha : 0 < a) (hb : 0 < b) :
    a < b ↔ a%b ≠ 0 ∧ (a%b)%a = 0 := by
  constructor
  · intro h
    rw [Nat.mod_eq_of_lt h,Nat.mod_self]
    exact ⟨ha.ne',rfl⟩
  · rintro ⟨hr,hs⟩
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) (Nat.dvd_of_mod_eq_zero hs)).trans_lt
      (Nat.mod_lt _ hb)

/-- Divisibility constraints for one squaring of the lower bound.
Strict comparisons use `less_iff` and equality on positive values is
mutual divisibility. -/
structure Step (w u v x : ℕ) : Prop where
  above : w < u
  higher : u < v
  same : v % u = w
  base : u % w = 0
  left : x % u = 0
  right : x % v = 0
  pos : 0 < x

theorem Step.square (h : Step w u v x) : u*u ≤ w*x := by
  have hg : Nat.gcd u v = w := by
    rw [Nat.gcd_rec,h.same,Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero h.base)]
  have hl : Nat.lcm u v ≤ x :=
    Nat.le_of_dvd h.pos (Nat.lcm_dvd (Nat.dvd_of_mod_eq_zero h.left)
      (Nat.dvd_of_mod_eq_zero h.right))
  calc
    u*u ≤ u*v := Nat.mul_le_mul_left _ h.higher.le
    _ = w*Nat.lcm u v := by rw [← Nat.gcd_mul_lcm,hg]
    _ ≤ w*x := Nat.mul_le_mul_left _ hl

inductive Chain (w : ℕ) : ℕ → ℕ → Prop
  | start {u : ℕ} (h : w < u) (hd : u % w = 0) : Chain w 0 u
  | grow {n u v x : ℕ} (h : Chain w n u) (hs : Step w u v x) : Chain w (n+1) x

/-- Sound even if the registers purporting to hold the word calculation
were corrupted. The check only needs the current and next witnesses. -/
theorem Chain.sound (h : Chain w n u) (hw : 0 < w) : w*2^(2^n) ≤ u := by
  induction h with
  | @start u h hd =>
    obtain ⟨d,hd⟩ := Nat.dvd_of_mod_eq_zero hd
    have h₂ : 2 ≤ d := by
      by_contra! hh
      have hu := Nat.mul_le_mul_left w (show d ≤ 1 by omega)
      rw [Nat.mul_one,← hd] at hu
      omega
    simpa using Nat.mul_le_mul_left w h₂ |>.trans_eq hd.symm
  | @grow n u v x h hs ih =>
    apply Nat.le_of_mul_le_mul_left _ hw
    calc
      w*(w*2^(2^(n+1))) = (w*2^(2^n))*(w*2^(2^n)) := by
        rw [pow_succ (2:ℕ) n, pow_mul]
        ring
      _ ≤ u*u := Nat.mul_le_mul ih ih
      _ ≤ w*x := hs.square

def term : ℕ → ℕ
  | 0 => 2
  | n+1 => term n*(term n+1)

theorem term_gt (n : ℕ) : 1 < term n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [term]
    exact ih.trans_le (Nat.le_mul_of_pos_right _ (by omega))

theorem term_bound (n : ℕ) : term n+1 ≤ 2^(2^(n+1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ (2:ℕ) (n+1),pow_mul,term]
    nlinarith [Nat.pow_le_pow_left ih 2]

theorem honest (hw : 0 < w) (n : ℕ) :
    Chain w n (term n*w) := by
  induction n with
  | zero =>
    exact .start (by simp [term]; omega) (Nat.mod_eq_zero_of_dvd (dvd_mul_left ..))
  | succ n ih =>
    have hu := Nat.mul_lt_mul_of_pos_right (term_gt n) hw
    rw [one_mul] at hu
    have h₁ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (term n)) hw
    refine .grow (v:=(term n+1)*w) ih ⟨hu,h₁,?_,?_,?_,?_,?_⟩
    · rw [add_mul,one_mul,Nat.add_mod_left,Nat.mod_eq_of_lt hu]
    · exact Nat.mod_eq_zero_of_dvd (dvd_mul_left ..)
    · rw [term,mul_right_comm]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_right ..)
    · rw [term,mul_assoc]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_left ..)
    · exact Nat.mul_pos (by have := term_gt (n+1); omega) hw

/-- For a target of b bits there is an honest certificate checking
more than b bits of decrease. It needs only ⌊log₂ b⌋+1 stages, and
the largest multiplier is strictly less than 2^(4b). -/
theorem certificate {b : ℕ} (hb : 0 < b) (hw : 0 < w) :
    let n := Nat.log 2 b + 1
    (∀ u, Chain w n u → w * 2^b < u) ∧
      Chain w n (term n*w) ∧ term n < 2^(4*b) := by
  intro n
  refine ⟨?_,honest hw n,?_⟩
  · intro u h
    apply lt_of_lt_of_le _ (h.sound hw)
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_pow_succ_log_self (by decide) b)) hw
  · have he : 2^(n+1) ≤ 4*b := by
      unfold n
      rw [pow_succ,pow_succ]
      have := Nat.pow_log_le_self 2 hb.ne'
      omega
    exact lt_of_lt_of_le (Nat.lt_of_succ_le (term_bound n)) (Nat.pow_le_pow_right (by decide) he)

open Pulses Pulses.Item Finset

noncomputable section

/-- Both multiples and the next word are produced by one fixed circuit
of depth two. The two multiples can be read by reducing modulo the
current center. -/
theorem witnesses {M : Device} {z : ℝ} {i : ℕ}
    (hone : 1 ∈ M.consts) (hB : term (i+1) ≤ M.B)
    (hs : 2*(M.B:ℝ)^16*|z| ≤ M.Z) :
    M.Flow 16 {word (term i),raw z} 2
      {word (term (i+1)),raw z,raw (term i*z),raw ((term i+1:ℕ)*z)} := by
  have ht : term i+1 ≤ term (i+1) := by
    rw [term]
    exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt (term_gt i))
  have hb := ht.trans hB
  have hp : 0 < M.B := by omega
  have hB₂ : M.B ≤ M.B^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hp
  have bound (a : ℕ) (ha : a ≤ M.B) : |(a:ℝ)*z| ≤ M.Z := by
    have h₁ : M.B ≤ 2*M.B^16 := by
      have : M.B ≤ M.B^16 := by
        simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 16)
      omega
    rw [abs_mul,Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast ha.trans h₁) (abs_nonneg _)).trans hs
  let S : Finset Item := {word (term i),raw z}
  have t : M.Reach S 0 (word (term i)) := .mem (by simp [S])
  have t' : M.Reach S 1 (word (term i+1:ℕ)) :=
    t.addN (.const hone) (hb.trans hB₂)
  have z' : M.Reach S 1 (raw z) := .mem (by simp [S])
  apply Device.bulk
  · exact Nat.mul_le_mul_right 4 (show _ ≤ 4 from by
      exact le_trans (card_insert_le ..) (Nat.add_le_add_right
        (le_trans (card_insert_le ..) (Nat.add_le_add_right
          (le_trans (card_insert_le ..) (by simp)) _)) _))
  intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact (t.depth (by decide : 0 ≤ 1)).mulN t' (hB.trans hB₂)
  · exact z'.depth (by decide)
  · exact (t.depth (by decide : 0 ≤ 1)).mulR z' hs (bound _ (by omega))
  · exact t'.mulR z' hs (bound _ hb)

end

end ShortGCD.FixedRegister.Decrease
