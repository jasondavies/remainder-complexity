module

public import ShortGCD.Lucas.Density

@[expose] public section

/-! # One round doubles the shift, with a parity correction

The coefficient bounds apply to the simultaneous closure under
all remainders. To retain a previous value take quotient zero.
-/

namespace ShortGCD.Lucas

variable {c g i j k m n r s t x y z : ℕ}

def farther (i : ℕ) := if Even i then 2*i-1 else 2*i

lemma farther_range (hi : 0 < i) : i < farther i ∧ farther i ≤ 2*i := by
  unfold farther
  simp only [Nat.even_iff]
  split <;> omega

lemma farther_flip (hi : 0 < i) : Even (farther i) ↔ ¬Even i := by
  unfold farther
  simp only [Nat.even_iff]
  split <;> omega

lemma flip (hi : 0 < i) : (-1:ℤ)^(farther i+1) = -(-1:ℤ)^(i+1) := by
  rw [pow_succ,pow_succ]
  by_cases h : Even i
  · have hh : Odd (farther i) := Nat.not_even_iff_odd.mp (by rw [farther_flip hi]; simp [h])
    rw [h.neg_one_pow,hh.neg_one_pow]
    norm_num
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow,((farther_flip hi).mpr h).neg_one_pow]
    norm_num

variable {q : ℕ} {w v : ℤ}

lemma Linear.combine (hi : 0 < i) (hx : Linear c n i x w) (hy : Linear c n i y v)
    (he : x = z + q*y) : Linear c n (farther i) z (q*v-w) := by
  obtain ⟨a,b,hx,rfl⟩ := hx
  obtain ⟨r,s,hy,rfl⟩ := hy
  refine ⟨a-q*r,b-q*s,?_,?_⟩
  · have he' : (x:ℤ) = z+(q:ℤ)*y := by exact_mod_cast he
    rw [hx,hy] at he'
    linear_combination -he'
  · rw [flip hi]
    ring

lemma round_down (hc : 0 < c) (hi : 2 ≤ i) (hm : i < m) (ho : Odd i)
    (hw : w*U c m ≤ U c i*(U c (i+m):ℤ)) : w ≤ U c (2*i) := by
  have := lt_of_mul_lt_mul_right (hw.trans_lt (odd_round hc hi hm ho)) (Int.natCast_nonneg _)
  omega

/-- For each pair x,y, track the coefficient of x-qy, including
the case where q is the integer quotient of x by y. -/
theorem Band.step (hc : 0 < c) (hi : 2 ≤ i) (hm : i < m)
    (hx : Band c (i+m) i x) (hy : Band c (i+m) i y) (he : x = z + q*y) :
    Band c (i+m) (farther i) z := by
  obtain ⟨hA,w,hw,h₁,h₂,h₃⟩ := hx
  obtain ⟨_,v,hv,h₄,h₅,_⟩ := hy
  have hi' : 0 < i := by omega
  have hm' : 0 < m := by omega
  have hD := lt_next hc hi
  have hm0 : (0:ℤ) < U c m := by exact_mod_cast pos hc hm'
  have hp : (q:ℤ)*y ≤ x := by exact_mod_cast (show q*y ≤ x by omega)
  have hf := mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg (U c i))
  have hh := hw.complement hA
  have ht : (q*v-w)*U c m ≤ U c i*(U c (i+m):ℤ) := by
    have h := hh.upper hc hi' hm' (by omega)
    rw [Nat.cast_sub hA] at h
    linarith only [hf,h,mul_le_mul_of_nonneg_left (hv.upper hc hi' hm' h₅) (Int.natCast_nonneg q)]
  refine ⟨by omega,q*v-w,Linear.combine hi' hw hv he,?_⟩
  by_cases hs : Even i
  · obtain ⟨h,h'⟩ := even_round hc hi hm hs
    have hu := lt_of_mul_lt_mul_right (ht.trans_lt h) hm0.le
    have hl : -(q*v-w)*U c (m+1) ≤ U c i*(U c (i+m):ℤ) := by
      have h := hh.lower hc hi hm' (by have := h₃ hs; omega)
      rw [Nat.cast_sub hA] at h
      linarith only [hf,h,mul_le_mul_of_nonneg_left (hv.lower hc hi hm' h₄) (Int.natCast_nonneg q)]
    have hl' := le_of_mul_le_mul_right (hl.trans h')
      (show (0:ℤ) < U c (m+1) by exact_mod_cast pos hc (by omega : 0 < m+1))
    have hn : ¬Even (farther i) := fun h => (farther_flip hi').mp h hs
    refine ⟨?_,?_,fun h => (hn h).elim⟩
    · rw [farther,ite_eq_left hs]
      omega
    · rw [farther,ite_eq_left hs,Nat.sub_add_cancel (by omega)]
      exact hu
  · have ho := Nat.not_even_iff_odd.mp hs
    have hi₃ : 3 ≤ i := by rw [Nat.even_iff] at hs; omega
    have hu := round_down hc hi hm ho ht
    have hl : -(q*v-w)*U c m ≤ U c i*(U c (i+m):ℤ) := by
      have h := triple_bound hc hi₃ hm' h₂
      have h' := mul_le_mul_of_nonneg_left
        (hv.lower_three hc hi (by omega) h₄) (Int.natCast_nonneg q)
      have hg := mul_le_mul_of_nonneg_left (show (x:ℤ) ≤ U c (i+m) by exact_mod_cast hA)
        (Int.natCast_nonneg (U c i))
      linarith only [hf,h,h',hg]
    have hl' := round_down hc hi hm ho hl
    have ht' := lt_next hc (show 2 ≤ 2*i by omega)
    rw [farther,ite_eq_right hs]
    exact ⟨by omega,by omega,fun _ => hu⟩

end ShortGCD.Lucas
