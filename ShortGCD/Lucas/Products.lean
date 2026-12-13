module

public import ShortGCD.Lucas.Numbers

@[expose] public section

/-! # Addition identities and the two rounding estimates

At shift i the remaining index is m and the index of the
larger input is i+m. All signed equalities are over the integers.
-/

namespace ShortGCD.Lucas

variable {c g i j k m n r s t x y z : ℕ}

theorem addition (c i m : ℕ) :
    U c (i+m+1) = U c (i+1)*U c (m+1) + U c i*U c m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => rw [step,two,one]; ring
  | more m ih ih' =>
    rw [show i+(m+2)+1 = i+m+1+2 by omega,step,show i+m+1+1 = i+(m+1)+1 by omega,
      ih',ih,show m+2+1 = m+1+2 by omega,step c (m+1),step c m]
    ring

lemma add_left (c i : ℕ) (hm : 0 < m) :
    U c (i+m) = U c (i+1)*U c m + U c i*U c (m-1) := by
  obtain _|m := m
  · omega
  exact addition c i m

lemma add_right (c m : ℕ) (hi : 0 < i) :
    U c (i+m) = U c i*U c (m+1) + U c (i-1)*U c m := by
  obtain _|i := i
  · omega
  rw [Nat.succ_add]
  exact addition c i m

lemma add_prev (c : ℕ) (hi : 0 < i) (hm : 0 < m) :
    U c (i+m-1) = U c i*U c m + U c (i-1)*U c (m-1) := by
  rw [show i+m-1 = i-1+m by omega,add_left _ _ hm,Nat.sub_add_cancel hi]

lemma next (c : ℕ) (hi : 0 < i) :
    U c (i+1) = c*U c i + U c (i-1) := by
  obtain _|i := i
  · omega
  exact step c i

/-- A version of the determinant identity that also handles unequal indices. -/
lemma determinant (c : ℕ) (hi : 0 < i) (hm : i ≤ m) :
    (U c i:ℤ)*U c (m-1) - U c (i-1)*(U c m:ℤ) =
    (-1:ℤ)^(i+1) * U c (m-i) := by
  induction i,hi using Nat.le_induction generalizing m with
  | base => simp
  | succ i hi ih =>
    have h := ih (show i ≤ m-1 by omega)
    rw [show m-1-i = m-(i+1) by omega] at h
    rw [next c hi,Nat.add_sub_cancel]
    have he : U c m = c*U c (m-1)+U c (m-1-1) := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega)] using next c (by omega : 0 < m-1)
    rw [he,pow_succ _ (i+1)]
    push_cast
    linear_combination -h

lemma cassini (c : ℕ) (hi : 0 < i) :
    (U c i:ℤ)*U c i - U c (i-1)*(U c (i+1):ℤ) = (-1:ℤ)^(i+1) := by
  simpa using determinant c hi (Nat.le_succ i)

lemma twice_index (c : ℕ) (hi : 0 < i) :
    U c (2*i) = U c i*(U c (i+1)+U c (i-1)) := by
  rw [two_mul,add_left _ _ hi]; ring

lemma rounding (c : ℕ) (hi : 0 < i) (hm : i ≤ m) :
    (U c i:ℤ)*U c (i+m) =
      U c (2*i)*(U c m:ℤ) + (-1:ℤ)^(i+1)*U c i*U c (m-i) := by
  have h := determinant c hi hm
  rw [add_left c i (hi.trans_le hm),twice_index c hi]
  push_cast
  linear_combination (U c i:ℤ)*h

lemma offset (hc : 0 < c) (hi : 2 ≤ i) (hm : i < m) :
    0 < U c i*U c (m-i) ∧ U c i*U c (m-i) < U c m := by
  have ht := pos hc (show 0 < m-i by omega)
  have ha := add_left c i (show 0 < m-i by omega)
  rw [Nat.add_sub_cancel' hm.le] at ha
  exact ⟨Nat.mul_pos (pos hc (by omega)) ht,
    (Nat.mul_lt_mul_of_pos_right (lt_next hc hi) ht).trans_le
      ((Nat.le_add_right ..).trans ha.ge)⟩

lemma even_round (hc : 0 < c) (hi : 2 ≤ i) (hm : i < m) (he : Even i) :
    (U c i:ℤ)*U c (i+m) < U c (2*i)*(U c m:ℤ) ∧
    (U c i:ℤ)*U c (i+m) ≤ U c (2*i-1)*(U c (m+1):ℤ) := by
  have hp : 0 < i := by omega
  constructor
  · have hh : (0:ℤ) < U c i*(U c (m-i):ℤ) := by exact_mod_cast (offset hc hi hm).1
    rw [rounding c hp hm.le,pow_succ,he.neg_one_pow]
    linarith
  have hh := determinant c hp (show i ≤ m+1 by omega)
  rw [Nat.add_sub_cancel,pow_succ,he.neg_one_pow,one_mul,neg_one_mul] at hh
  have h₁ : (U c i:ℤ)*U c m ≤ U c (i-1)*(U c (m+1):ℤ) := by omega
  rw [add_right c m hp,two_mul,add_prev c hp hp]
  push_cast
  linear_combination (U c (i-1):ℤ)*h₁

lemma odd_round (hc : 0 < c) (hi : 2 ≤ i) (hm : i < m) (he : Odd i) :
    (U c i:ℤ)*U c (i+m) < (U c (2*i)+1:ℤ)*U c m := by
  have hh : (U c i:ℤ)*U c (m-i) < U c m := by exact_mod_cast (offset hc hi hm).2
  rw [rounding c (by omega) hm.le,pow_succ,he.neg_one_pow]
  linarith


lemma triple (hc : 0 < c) (hi : 3 ≤ i) :
    3*((U c (i+1):ℤ)-1) ≤ U c i*(U c (i+1):ℤ) := by
  by_cases hd : 3 ≤ U c i
  · have hd' : (3:ℤ) ≤ U c i := by exact_mod_cast hd
    linarith only [mul_le_mul_of_nonneg_right hd' (Int.natCast_nonneg (U c (i+1)))]
  have he : 2 ≤ U c 3 := by
    have h := sum_le hc 1
    rw [two,one,show 1+2 = 3 by decide] at h
    omega
  have hf : i = 3 := by
    by_contra h
    have := strict hc hi (by omega : 3 < i)
    omega
  subst i
  rw [step c 1,two,one] at hd
  have : c = 1 := by nlinarith
  subst c
  norm_num [U]

lemma triple_left (hc : 0 < c) (hm : 2 ≤ m) :
    3*(U c m:ℤ) ≤ 2*(U c (m+1):ℤ) := by
  have hs := next c (by omega : 0 < m)
  suffices h : 3*U c m ≤ 2*U c (m+1) by exact_mod_cast h
  rcases (show 1 ≤ c from hc).eq_or_lt with h|h
  · have hz := next c (by omega : 0 < m-1)
    rw [Nat.sub_add_cancel (by omega),← h,one_mul] at hz
    rw [← h,one_mul] at hs
    have hl := mono hc (Nat.sub_le (m-1) 1)
    rw [← h] at hl
    rw [← h]
    omega
  · have := Nat.mul_le_mul_right (U c m) h
    omega

lemma triple_bound (hc : 0 < c) (hi : 3 ≤ i) (hm : 0 < m) {w : ℤ}
    (hw : w < U c (i+1)) :
    3*w*U c m ≤ U c i*(U c (i+m):ℤ) := by
  have h : 3*w ≤ U c i*(U c (i+1):ℤ) := by have := triple hc hi; omega
  have hx := mul_le_mul_of_nonneg_right h (Int.natCast_nonneg (U c m))
  rw [add_left c i hm]
  push_cast
  linarith only [hx,show (0:ℤ) ≤ U c i*(U c i*(U c (m-1):ℤ)) by positivity]

end ShortGCD.Lucas
