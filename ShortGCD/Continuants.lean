module

public import Mathlib

@[expose] public section

/-! # Controlling a linear combination by the Euclidean algorithm

At a pair x,y write the original larger input as C x + B y
and a positive stored value as h x + k y. The determinant
B h − C k changes sign on each division. If its absolute
value is less than C, the stored value is at least x.
-/

namespace ShortGCD.Continuants

variable {A B C H Q a b x y z : ℕ} {h k : ℤ}

lemma coefficients (hw : 0 < h*x+k*y)
    (hl : -(C:ℤ) < B*h-C*k) (hr : (B:ℤ)*h-C*k < C) :
    1 ≤ h ∧ 0 ≤ k := by
  have hx := Int.natCast_nonneg x
  have hy := Int.natCast_nonneg y
  have h₀ := Int.natCast_nonneg B
  have hh : 0 < h ∨ 0 < k := by
    by_contra! he
    exact hw.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg he.1 hx)
      (mul_nonpos_of_nonpos_of_nonneg he.2 hy))
  have hc : (0:ℤ) ≤ C := by positivity
  constructor
  · by_contra! hz
    have hh' := hh.resolve_left (by omega)
    have ha := mul_nonpos_of_nonneg_of_nonpos h₀ (by omega : h ≤ 0)
    have hb := le_mul_of_one_le_right hc (show 1 ≤ k by omega)
    omega
  · by_contra! hz
    have hh' := hh.resolve_right (by omega)
    have ha := mul_nonneg h₀ hh'.le
    have hb := le_mul_of_one_le_right hc (show 1 ≤ -k by omega)
    rw [mul_neg] at hb
    omega

theorem minimum (hw : 0 < z) (he : (z:ℤ) = h*x+k*y)
    (hl : -(C:ℤ) < B*h-C*k) (hr : (B:ℤ)*h-C*k < C) : x ≤ z := by
  have hp : 0 < h*x+k*y := he ▸ (show (0:ℤ) < z by exact_mod_cast hw)
  obtain ⟨hh,hk⟩ := coefficients hp hl hr
  have hx : (x:ℤ) ≤ h*x := le_mul_of_one_le_left (by positivity) hh
  exact_mod_cast (hx.trans (le_add_of_nonneg_right (mul_nonneg hk (Int.natCast_nonneg y)))).trans he.ge

/-- A bound on the ordinary partial quotients, including the last one. -/
inductive Digits (Q : ℕ) : ℕ → ℕ → Prop
  | stop (a : ℕ) : Digits Q a 0
  | step {a b : ℕ} : 0 < b → b ≤ a → a/b ≤ Q → Digits Q b (a%b) → Digits Q a b

lemma Digits.approx (hd : Digits Q x y) (hw : 0 < z)
    (he : (z:ℤ) = h*x+k*y) (ha : A = C*x+B*y)
    (hc : B ≤ C) (hu : C ≤ (Q+1)*H) (hb : B ≤ H)
    (ht : |(B:ℤ)*h-C*k| ≤ H) :
    A ≤ (Q+2)*H*z := by
  induction hd generalizing h k B C with
  | stop x =>
    simp only [Nat.cast_zero,mul_zero,add_zero] at he ha
    have hx : x ≤ z := Nat.le_of_dvd hw (by
      exact_mod_cast (show (x:ℤ) ∣ z from ⟨h,he.trans (mul_comm ..)⟩))
    exact ha.le.trans (Nat.mul_le_mul (hu.trans (Nat.mul_le_mul_right _ (by omega))) hx)
  | @step x y hy hy' hq _ ih =>
    by_cases hs : H < C
    · have hh := abs_le.mp ht
      have hx := minimum hw he (by omega : -(C:ℤ) < B*h-C*k) (by omega)
      calc
        A ≤ C*z + B*z := ha.le.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hx)
          (Nat.mul_le_mul_left _ (hy'.trans hx)))
        _ = (C+B)*z := by rw [add_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ (by rw [Nat.succ_mul (Q+1)]; omega)
    let q := x/y
    have hx : x = q*y+x%y := by unfold q; rw [mul_comm,add_comm,Nat.mod_add_div]
    have hp : 0 < q := Nat.div_pos hy' hy
    apply ih (h:=q*h+k) (k:=h) (B:=C) (C:=q*C+B)
    · have hx' : (x:ℤ) = (q:ℤ)*y+(x%y:ℕ) := by exact_mod_cast hx
      rw [he,hx']
      ring
    · rw [ha]
      conv_lhs => lhs; rhs; rw [hx]
      ring
    · exact (Nat.le_mul_of_pos_left C hp).trans (Nat.le_add_right ..)
    · rw [Nat.succ_mul]
      exact Nat.add_le_add (Nat.mul_le_mul hq (by omega)) hb
    · omega
    · push_cast
      rw [show (C:ℤ)*(q*h+k)-((q:ℤ)*C+B)*h = -(B*h-C*k) by ring,abs_neg]
      exact ht

theorem Digits.separation (hd : Digits Q a b) (hw : 0 < z)
    (he : (z:ℤ) = h*a+k*b) (hh : 0 < H) (ht : |k| ≤ H) :
    a ≤ (Q+2)*H*z := by
  apply hd.approx (C:=1) (B:=0) hw he (by simp) (by decide) (Nat.mul_pos (Nat.succ_pos _) hh) (by omega)
  simpa using ht

end ShortGCD.Continuants
