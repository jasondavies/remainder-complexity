module

public import ShortGCD.Lucas.Products
public import ShortGCD.Continuants

@[expose] public section

/-! # Signed coefficients for a full parallel round

At shift i write w for the coefficient of the second input,
with sign reversed when i is even. Two inequalities bound w
and its negative relative to the represented value. They also
apply to the complementary representation when needed.
-/

namespace ShortGCD.Lucas

variable {c g i j k m n r s t x y z : ℕ}

variable {w v : ℤ}

/-- The identity is over the integers. There is no bound on the first coefficient. -/
def Linear (c n i x : ℕ) (w : ℤ) :=
  ∃ a b : ℤ, (x:ℤ) = a*U c n + b*U c (n-1) ∧ w = (-1:ℤ)^(i+1)*b

def Band (c n i x : ℕ) :=
  x ≤ U c n ∧ ∃ w : ℤ, Linear c n i x w ∧ -(U c i:ℤ) ≤ w ∧
    w < U c (i+1) ∧ (Even i → w ≤ U c i)

theorem Linear.complement (h : Linear c n i x w) (hx : x ≤ U c n) :
    Linear c n i (U c n-x) (-w) := by
  obtain ⟨a,b,he,rfl⟩ := h
  refine ⟨1-a,-b,?_,by ring⟩
  rw [Nat.cast_sub hx,he]
  ring

theorem Linear.coordinates (h : Linear c (i+m) i x w) (hi : 0 < i) (hm : 0 < m) :
    ∃ p q : ℤ, (x:ℤ) = p*U c m+q*U c (m-1) ∧
      (U c i:ℤ)*p-U c (i+1)*q = w := by
  obtain ⟨a,b,he,rfl⟩ := h
  refine ⟨a*U c (i+1)+b*U c i,a*U c i+b*U c (i-1),?_,?_⟩
  · rw [he,add_prev c hi hm,add_left c i hm]
    push_cast
    ring
  · linear_combination b * cassini c hi

theorem Band.le (hc : 0 < c) (hi : 2 ≤ i) (hm : 0 < m)
    (hb : Band c (i+m) i x) (hx : 0 < x) : U c m ≤ x := by
  obtain ⟨_,w,h,hl,hr,_⟩ := hb
  obtain ⟨p,q,he,rfl⟩ := h.coordinates (by omega) hm
  have := lt_next hc hi
  exact Continuants.minimum hx he (by omega) hr

private lemma first_nonneg {p q : ℤ} (hy : (0:ℤ) < y) (he : (x:ℤ) = p*y+q*z)
    (hq : q ≤ 0) : 0 ≤ p := by
  by_contra! h
  have := add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos h hy)
    (mul_nonpos_of_nonpos_of_nonneg hq (Int.natCast_nonneg z))
  omega

theorem Linear.upper (h : Linear c (i+m) i x w)
    (hc : 0 < c) (hi : 0 < i) (hm : 0 < m) (hr : w < U c (i+1)) :
    w*U c m ≤ U c i*(x:ℤ) := by
  obtain ⟨p,q,he,rfl⟩ := h.coordinates hi hm
  have hp : (0:ℤ) < U c m := by exact_mod_cast pos hc hm
  have hq : 0 ≤ q := by
    by_contra! hq
    have ht := first_nonneg hp he (by omega)
    have := mul_nonneg (Int.natCast_nonneg (U c i)) ht
    have hh := le_mul_of_one_le_right (Int.natCast_nonneg (U c (i+1))) (show 1 ≤ -q by omega)
    rw [mul_neg] at hh
    omega
  rw [he]
  linarith only [show (0:ℤ) ≤ U c (i+1)*q*U c m by positivity,
    show (0:ℤ) ≤ U c i*(q*U c (m-1)) by positivity]

theorem Linear.lower (h : Linear c (i+m) i x w)
    (hc : 0 < c) (hi : 2 ≤ i) (hm : 0 < m) (hl : -(U c i:ℤ) ≤ w) :
    -w*U c (m+1) ≤ U c i*(x:ℤ) := by
  rcases le_or_gt 0 w with h₀|h₀
  · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h₀) (by positivity)).trans
      (by positivity)
  obtain ⟨p,q,he,hw⟩ := h.coordinates (by omega) hm
  have hp : (0:ℤ) < U c m := by exact_mod_cast pos hc hm
  have hq : 1 ≤ q := by
    by_contra! hq
    have ht := first_nonneg hp he (by omega)
    have := mul_nonneg (Int.natCast_nonneg (U c i)) ht
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (U c (i+1))) (by omega : q ≤ 0)
    omega
  have ht : (c:ℤ) ≤ p := by
    have ht : (c:ℤ)*U c i < U c (i+1) := by
      rw [next c (show 0 < i by omega),Nat.cast_add,Nat.cast_mul]
      exact lt_add_of_pos_right _ (by exact_mod_cast pos hc (by omega : 0 < i-1))
    have hh := le_mul_of_one_le_right (Int.natCast_nonneg (U c (i+1))) hq
    have hr : (c:ℤ)*U c i < (p+1)*U c i := by linarith
    have := lt_of_mul_lt_mul_right hr (Int.natCast_nonneg _)
    omega
  have hx : (U c (m+1):ℤ) ≤ x := by
    rw [he,next c hm,Nat.cast_add,Nat.cast_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right ht hp.le)
      (le_mul_of_one_le_left (Int.natCast_nonneg _) hq)
  exact mul_le_mul (by omega) hx (by positivity) (by positivity)

lemma Linear.lower_three (h : Linear c (i+m) i x w)
    (hc : 0 < c) (hi : 2 ≤ i) (hm : 2 ≤ m) (hl : -(U c i:ℤ) ≤ w) :
    -(3*w)*U c m ≤ 2*U c i*(x:ℤ) := by
  rcases le_or_gt 0 w with hz|hz
  · exact (mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)).trans (by positivity)
  have hv := mul_le_mul_of_nonneg_left (triple_left hc hm) (neg_nonneg.mpr hz.le)
  linarith only [hv,h.lower hc hi (by omega) hl]

end ShortGCD.Lucas
