module

public import ShortGCD.Deterministic.Mass
public import ShortGCD.GreedyProbe

@[expose] public section

/-! # Finite Euclidean estimates

All estimates here hold directly on natural numbers. In particular
the separation bound only uses digits up to a prescribed index.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset GreedyProbe
open scoped Classical

variable {e : ℕ → ℕ} {a b n t N i j : ℕ}

def digit (e : ℕ → ℕ) (i : ℕ) := e i / e (i+1)
def bits (e : ℕ → ℕ) (i : ℕ) := Nat.log 2 (digit e i) + 1

lemma bits_pos (e : ℕ → ℕ) (i : ℕ) : 0 < bits e i := Nat.succ_pos _

lemma digit_lt (e : ℕ → ℕ) (i : ℕ) : digit e i < 2^bits e i :=
  Nat.lt_pow_succ_log_self (by decide) _

lemma bits_power (e : ℕ → ℕ) (i : ℕ) (h : 0 < digit e i) :
    2^bits e i ≤ 2 * digit e i := by
  rw [bits,pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 h.ne')

lemma le_exponent (h : 2^a ≤ (2:ℕ)^b) : a ≤ b :=
  (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h

lemma lt_exponent (h : 2^a < (2:ℕ)^b) : a < b :=
  (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h

lemma exp_le (h : a ≤ b) : (2:ℕ)^a ≤ 2^b := Nat.pow_le_pow_right (by decide) h

lemma exp_lt (h : a < b) : (2:ℕ)^a < 2^b := Nat.pow_lt_pow_right (by decide) h

variable (s : Segment e N)
include s

lemma equation (hi : i+2 ≤ N) :
    e i = digit e i * e (i+1) + e (i+2) := by
  rw [digit,s.step i hi,mul_comm,Nat.div_add_mod]

lemma digit_pos (hi : i < N) : 0 < digit e i :=
  Nat.div_pos (s.desc i hi).le (s.pos _ hi)

lemma digit_ratio (hi : i < N) : e i < 2^bits e i * e (i+1) := by
  rw [← Nat.div_lt_iff_lt_mul (s.pos _ hi)]
  exact digit_lt ..

lemma digit_weight (hi : i < N) : 2^bits e i * e (i+1) ≤ 2 * e i := by
  apply (Nat.mul_le_mul_right _ (bits_power e i (digit_pos s hi))).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

lemma decay (h : i+2*t ≤ j) (hj : j ≤ N) : 2^t * e j ≤ e i := by
  induction t generalizing i with
  | zero => simpa using s.mono (i:=i) (j:=j) (by omega) hj
  | succ t ih =>
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ (ih (i:=i+2) (by omega))).trans (s.half i (by omega))

lemma distance (hj : j ≤ N) (h : e i ≤ 2^t * e j) : j ≤ i+2*t+1 := by
  by_contra! hf
  have hl := (decay s (i:=i) (t:=t+1) (by omega) hj).trans h
  have := le_exponent (Nat.le_of_mul_le_mul_right hl (s.pos _ hj))
  omega

lemma ratio_le_bits (h : i ≤ j) (hj : j ≤ N) :
    2^mass (bits e) i * e i ≤ 2^mass (bits e) j * e j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    refine (ih (by omega)).trans ?_
    rw [mass_succ,pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ (digit_ratio s hj).le

lemma ratio_of_bits (h : i ≤ j) (hj : j ≤ N)
    (ht : mass (bits e) j ≤ mass (bits e) i + t) : e i ≤ 2^t * e j := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^mass (bits e) i by positivity)
  rw [← mul_assoc,← pow_add]
  exact (ratio_le_bits s h hj).trans (Nat.mul_le_mul_right _ (exp_le ht))

lemma bits_le_ratio (h : i ≤ j) (hj : j ≤ N) :
    2^mass (bits e) j * e j ≤ 2^(mass (bits e) i + (j-i)) * e i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have hh := Nat.mul_le_mul_left 2 (ih (by omega))
    rw [← mul_assoc 2 _ (e i),← pow_succ' _ (mass (bits e) i + (j-i)),show mass (bits e) i + (j-i) + 1 =
      mass (bits e) i + (j+1-i) by omega] at hh
    refine le_trans ?_ hh
    rw [mass_succ,pow_add,mul_assoc,mul_left_comm 2 _ (e j)]
    exact Nat.mul_le_mul_left _ (digit_weight s hj)

lemma bits_of_ratio (h : i ≤ j) (hj : j ≤ N) (ht : e i ≤ 2^t * e j) :
    mass (bits e) j ≤ mass (bits e) i + (j-i) + t := by
  apply le_exponent
  apply Nat.le_of_mul_le_mul_right _ (s.pos _ hj)
  rw [pow_add _ _ t,mul_assoc]
  exact (bits_le_ratio s h hj).trans (Nat.mul_le_mul_left _ ht)

lemma bits_from (h : i ≤ j) (hj : j ≤ N) (ht : e i ≤ 2^t * e j) :
    mass (bits e) j ≤ mass (bits e) i + 3*t + 1 := by
  have := distance s hj ht
  have := bits_of_ratio s h hj ht
  omega


/-- An absolute difference bound expressed without truncated subtraction. -/
def Apart (r x y : ℕ) := x+r ≤ y ∨ y+r ≤ x

omit s in
lemma Apart.mono {r t x y : ℕ} (h : Apart r x y) (ht : t ≤ r) : Apart t x y := by
  unfold Apart at *
  omega

/-- The two quantities in `ht` are invariant under a simultaneous
Euclidean descent of the basis and its coefficients. -/
lemma height (n : ℕ) (hn : i+n+1 ≤ N) {u v : ℕ} (hab : 0 < a+b)
    (ht : e (i+n) * (v*a + u*b) < u*e i + v*e (i+1)) :
    Apart (e (i+n+1)) (a*e i) (b*e (i+1)) := by
  induction n generalizing i a b u v with
  | zero =>
    simp only [Nat.add_zero] at ht ⊢
    have hi := s.desc i hn
    by_cases ha : a = 0
    · left
      rw [ha,zero_mul,zero_add]
      exact Nat.le_mul_of_pos_left _ (by omega)
    by_cases hb : b = 0
    · right
      rw [hb,zero_mul,zero_add]
      exact hi.le.trans (Nat.le_mul_of_pos_left _ (by omega))
    have h₁ := Nat.le_mul_of_pos_right v (show 0 < a by omega)
    have h₂ := Nat.le_mul_of_pos_right u (show 0 < b by omega)
    have h₃ := Nat.mul_le_mul_left (e i) (Nat.add_le_add h₁ h₂)
    have h₄ := Nat.mul_le_mul_left v hi.le
    rw [mul_add,mul_comm (e i) v,mul_comm (e i) u] at h₃
    omega
  | succ n ih =>
    let q := digit e i
    have he : e i = q * e (i+1) + e (i+2) := equation s (by omega)
    have hx : a*e i = q*a*e (i+1) + a*e (i+2) := by rw [he]; ring
    by_cases hh : b ≤ q*a
    · right
      have ha : 0 < a := by
        by_contra! hf
        rw [show a = 0 by omega,mul_zero] at hh
        omega
      have := Nat.mul_le_mul_right (e (i+1)) hh
      have := (s.mono (show i+2 ≤ i+(n+1)+1 by omega) hn).trans
        (Nat.le_mul_of_pos_left _ ha)
      omega
    let c := b - q*a
    have hc : b = c + q*a := (Nat.sub_add_cancel (by omega)).symm
    have hi : i+1+n = i+(n+1) := by omega
    have ht' : e (i+1+n) * (u*c + (u*q+v)*a) <
        (u*q+v)*e (i+1) + u*e (i+1+1) := by
      rw [hi,show u*c+(u*q+v)*a = v*a+u*b by rw [hc]; ring,
        show (u*q+v)*e (i+1)+u*e (i+1+1) = u*e i+v*e (i+1) by rw [he]; ring]
      exact ht
    have hv := ih (by omega) (by omega) ht'
    rw [hi,show i+1+1 = i+2 by omega] at hv
    have hy : b*e (i+1) = c*e (i+1)+q*a*e (i+1) := by rw [hc,add_mul]
    unfold Apart at hv ⊢
    omega

lemma separate (hi : i ≤ j) (hj : j+1 ≤ N) (hab : 0 < a+b) (ht : b*e j < e i) :
    Apart (e (j+1)) (a*e i) (b*e (i+1)) := by
  have hl := height s (i:=i) (j-i) (by omega) (u:=1) (v:=0) hab
    (by simpa [Nat.add_sub_of_le hi,mul_comm] using ht)
  rwa [Nat.add_sub_of_le hi] at hl

end ShortGCD.Deterministic.Initialization
