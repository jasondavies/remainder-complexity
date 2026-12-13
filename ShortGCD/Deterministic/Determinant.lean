module

public import ShortGCD.Deterministic.Boxes

@[expose] public section

/-! # A bound on the gcd of two differences

An area in the plane of the integer coefficients can also be
measured using the actual remainders and one coefficient. The spacing
of the first pair and the growth of the last coefficient force
this area to be nonzero.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open scoped Classical

variable {u v x y z a b c A B C P Q d T : ℕ}

private lemma div_abs {D : ℤ} (h : (d:ℤ) ∣ D * u) : d ∣ D.natAbs * u := by
  obtain ⟨t,ht⟩ := h
  have he := congrArg Int.natAbs ht
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
  exact ⟨_,he⟩

lemma Apart.absolute (h : Apart u (T*x) (T*y)) : u ≤ T * ((y:ℤ)-x).natAbs := by
  have he : ((T*y:ℕ):ℤ)-((T*x:ℕ):ℤ) = (T:ℤ)*((y:ℤ)-x) := by push_cast; ring
  have ht := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_natCast] at ht
  unfold Apart at h
  omega

private lemma area {D : ℤ} (hx : x < u) (hy : y < u) (hz : z < u)
    (hP : 0 < P) (hQ : T*P ≤ Q) (hxy : Apart u (T*x) (T*y))
    (he : D*u = (Q:ℤ)*((y:ℤ)-x) - (P:ℤ)*((z:ℤ)-x)) :
    D ≠ 0 ∧ D.natAbs ≤ Q+P := by
  have h₁ : ((y:ℤ)-x).natAbs < u := by omega
  have h₂ : ((z:ℤ)-x).natAbs < u := by omega
  constructor
  · intro h
    rw [h,zero_mul,eq_comm,sub_eq_zero] at he
    have ha := congrArg Int.natAbs he
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at ha
    have h₃ := Nat.mul_lt_mul_of_pos_left h₂ hP
    have h₄ := Nat.mul_le_mul_left P hxy.absolute
    rw [← mul_assoc,mul_comm P T] at h₄
    have := h₄.trans (Nat.mul_le_mul_right _ hQ)
    omega
  · apply Nat.le_of_mul_le_mul_right _ (Nat.zero_lt_of_lt hx)
    rw [← Int.natAbs_natCast u,← Int.natAbs_mul,he]
    refine (Int.natAbs_sub_le ..).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
      Int.natAbs_natCast,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left Q h₁.le) (Nat.mul_le_mul_left P h₂.le)

private lemma differences {a b : ℤ}
    (hy : (y:ℤ)-x = P*v + a*u) (hz : (z:ℤ)-x = Q*v + b*u)
    (hx' : x < u) (hy' : y < u) (hz' : z < u)
    (hP : 0 < P) (hQ : T*P ≤ Q) (hxy : Apart u (T*x) (T*y))
    (hd : (d:ℤ) ∣ (y:ℤ)-x) (hd' : (d:ℤ) ∣ (z:ℤ)-x) :
    d ≤ (Q+P) * Nat.gcd v u := by
  let D := (Q:ℤ)*a - P*b
  have he : D*u = (Q:ℤ)*((y:ℤ)-x) - (P:ℤ)*((z:ℤ)-x) := by
    rw [hy,hz]
    unfold D
    ring
  have he' : D*v = a*((z:ℤ)-x) - b*((y:ℤ)-x) := by
    rw [hy,hz]
    unfold D
    ring
  obtain ⟨hn,hb⟩ := area hx' hy' hz' hP hQ hxy he
  have h₁ : d ∣ D.natAbs * u :=
    div_abs (he.symm ▸ dvd_sub (dvd_mul_of_dvd_right hd (Q:ℤ)) (dvd_mul_of_dvd_right hd' (P:ℤ)))
  have h₂ : d ∣ D.natAbs * v :=
    div_abs (he'.symm ▸ dvd_sub (dvd_mul_of_dvd_right hd' a) (dvd_mul_of_dvd_right hd b))
  have hh := Nat.dvd_gcd h₂ h₁
  rw [Nat.gcd_mul_left] at hh
  refine (Nat.le_of_dvd ?_ hh).trans (Nat.mul_le_mul_right _ hb)
  exact Nat.mul_pos (Int.natAbs_pos.mpr hn)
    (Nat.gcd_pos_of_pos_right v (Nat.zero_lt_of_lt hx'))

theorem gcd_residues (hu : 0 < u) (ha : A < B) (hb : 2*T*B ≤ C)
    (ht : 0 < T) (hx : x = A*v%u) (hy : y = B*v%u) (hz : z = C*v%u)
    (hxy : Apart u (T*x) (T*y))
    (hd : (d:ℤ) ∣ (y:ℤ)-x) (hd' : (d:ℤ) ∣ (z:ℤ)-x) :
    d ≤ 2*C * Nat.gcd v u := by
  have h₀ : B ≤ T*B := Nat.le_mul_of_pos_left _ ht
  rw [mul_assoc] at hb
  have hr (b r : ℕ) (he : r = b*v%u) : (r:ℤ) + (↑(b*v/u:ℕ):ℤ)*u = (b:ℤ)*v := by
    exact_mod_cast (by rw [he,mul_comm _ u,Nat.mod_add_div] : r + b*v/u*u = b*v)
  have diff (b r : ℕ) (hl : A ≤ b) (he : r = b*v%u) :
      (r:ℤ)-x = (↑(b-A:ℕ):ℤ)*v + ((↑(A*v/u:ℕ):ℤ)-↑(b*v/u:ℕ))*u := by
    rw [Nat.cast_sub hl]
    linear_combination hr b r he - hr A x hx
  refine le_trans (differences (diff B y ha.le hy) (diff C z (by omega) hz)
    (hx.trans_lt (Nat.mod_lt _ hu)) (hy.trans_lt (Nat.mod_lt _ hu))
    (hz.trans_lt (Nat.mod_lt _ hu)) (by omega) ?_ hxy hd hd') (Nat.mul_le_mul_right _ (by omega))
  exact (Nat.mul_le_mul_left T (Nat.sub_le B A)).trans (by omega)

end ShortGCD.Deterministic.Initialization
