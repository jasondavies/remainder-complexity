module

public import ShortGCD.Modulus.Capacity

@[expose] public section

/-! # Inverse cells and the slopes of the two cross moves

Explicit statements for the affine enlargement and the joint magnitude
and height estimates used in counting six-move words.
-/

namespace ShortGCD.Modulus.Capacity

theorem enlarge (u v : ℤ) (S : Set ℝ) (hne : S.Nonempty)
    (hs : ∀ z ∈ S, ∃ t : ℝ, 0 < z ∧ z < t ∧ t < 1 ∧ z = u + v*t) :
    v ≠ 0 ∧ ∃ C : ProperCell, C.L = sSup S ∧ C.β = 1 / (v:ℝ) ∧
      ∀ z ∈ S, ∀ t : ℝ, z = u + v*t → C.contains t z := by
  have hn : v ≠ 0 := by
    obtain ⟨z,hz⟩ := hne
    obtain ⟨t,hl,hlt,ht,he⟩ := hs z hz
    rintro rfl
    simp only [Int.cast_zero,zero_mul,add_zero] at he
    have hu : 0 < u := by exact_mod_cast (show (0:ℝ) < u by linarith)
    have hv : u < 1 := by exact_mod_cast (show (u:ℝ) < 1 by linarith)
    omega
  obtain ⟨e,he,hq⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e*v = v.natAbs := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨-1,Or.inr rfl,by rw [neg_one_mul]; omega⟩
    · exact ⟨1,Or.inl rfl,by rw [one_mul]; omega⟩
  let P := -(e*u)
  let Q := v.natAbs
  have hQ : 1 ≤ Q := by unfold Q; omega
  have hqr : 0 < (Q:ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hv : (e:ℝ)*v = Q := by
    rw [← Int.cast_mul,hq]
    simp [Q]
  have inv : ∀ z t : ℝ, z = u + v*t → t = (P:ℝ) / Q + (e:ℝ) / Q * z := by
    rintro z t rfl
    unfold P
    push_cast
    field_simp
    linear_combination -t*hv
  have hB : ∀ z ∈ S, z ≤ (1:ℝ) := by
    intro z hz
    obtain ⟨_,_,h,h',_⟩ := hs z hz
    exact (h.trans h').le
  have hS : ∀ z ∈ S, 0 < z ∧ z < (P:ℝ)/Q + (e:ℝ)/Q*z ∧ (P:ℝ)/Q + (e:ℝ)/Q*z < 1 := by
    intro z hz
    obtain ⟨t,hl,hm,hu,he⟩ := hs z hz
    rw [← inv z t he]
    exact ⟨hl,hm,hu⟩
  obtain ⟨C,_,hcq,hce,hL,_,hc⟩ := ProperCell.ofWitnessSet P Q hQ e he S hne 1 hB hS
  refine ⟨hn,C,hL,?_,fun z hz t ht => ?_⟩
  · rw [ProperCell.β,hce,hcq]
    exact (div_eq_div_iff hqr.ne' (by exact_mod_cast hn : (v:ℝ) ≠ 0)).mpr
      (by rw [one_mul]; exact hv)
  · rw [inv z t ht]
    exact hc z hz

variable {C : ProperCell} {t h z : ℝ} {p q r : ℕ}

private lemma scale (hs : SafeModulus t h) (hq : ⌊1/h⌋₊ = q) :
    0 < (q:ℝ) ∧ (q:ℝ)*h ≤ 1 := by
  have hh := hs.2.1
  have ho : 1 ≤ 1/h := (le_div_iff₀ hh).mpr (by linarith [safe_h_le_three_sevenths hs])
  rw [←hq]
  exact ⟨by exact_mod_cast (Nat.le_floor (by simpa using ho) : 1 ≤ ⌊1/h⌋₊),
    (le_div_iff₀ hh).mp (Nat.floor_le (by positivity))⟩

private lemma height {x y : ℝ} (hs : SafeModulus t h) (hq : ⌊1/h⌋₊ = q)
    (hp : 1 ≤ p) (hx : 0 ≤ x ∧ x < h) (hy : 0 < y) (hfl : ⌊x/y⌋₊ = p) :
    realRem x y < 1 / ((q:ℝ)*(p+1)) := by
  obtain ⟨hqp,hq'⟩ := scale hs hq
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hlt := (realRem_bounds hx.1 hy).2
  have hratio : ((p:ℝ)+1)*realRem x y < h := by
    have he : realRem x y = x - p*y := by rw [realRem_eq_sub_floor_mul,hfl]
    linarith [mul_lt_mul_of_pos_left hlt hp',hx.2]
  rw [lt_div_iff₀ (by positivity)]
  exact lt_of_eq_of_lt (by ring) ((mul_lt_mul_of_pos_left hratio hqp).trans_le hq')

/-- Affine expression, slope and height of the cross move `V % U`. -/
theorem cross_E (hs : SafeModulus t h) (hc : C.contains t h)
    (hp : 1 ≤ p) (hq : ⌊1/h⌋₊ = q) (hr : ⌊t/h⌋₊ = r)
    (hfl : ⌊realRem t h / realRem 1 h⌋₊ = p)
    (hev : evalMove .E t h = some z) :
    z = C.α - p + (C.β - r + (p:ℝ)*q)*h ∧
    (p:ℝ)*q/8 ≤ |C.β - r + (p:ℝ)*q| ∧ z < 1 / ((q:ℝ)*(p+1)) := by
  have ha := (safe_cell_alpha_bounds_of_EF hs hc (Or.inl hev)).2
  have ht := (mem_Jstar_Ioo hs.1).1.le
  have ⟨hqp,hql⟩ := scale hs hq
  have hpos := (evalMove_pos_and_lt ht hev).1
  simp only [evalMove,not_le.mpr hs.2.1,↓reduceIte] at hev
  split_ifs at hev with hu
  simp only [Option.some.injEq] at hev
  have hz : z = C.α - p + (C.β - r + (p:ℝ)*q)*h := by
    rw [←hev,realRem_eq_sub_floor_mul,hfl,realRem_eq_sub_floor_mul,hr,
      realRem_eq_sub_floor_mul,hq,hc.2.2]
    ring
  refine ⟨hz,?_,hev ▸ height hs hq hp (realRem_bounds ht hs.2.1) (lt_of_not_ge hu) hfl⟩
  refine le_trans ?_ (le_abs_self _)
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  apply le_of_mul_le_mul_right _ hs.2.1
  linarith [mul_le_mul_of_nonneg_left hql (Nat.cast_nonneg (α := ℝ) p)]

/-- Affine expression, slope and height of the cross move `U % V`. -/
theorem cross_F (hs : SafeModulus t h) (hc : C.contains t h)
    (hp : 1 ≤ p) (hq : ⌊1/h⌋₊ = q) (hr : ⌊t/h⌋₊ = r)
    (hfl : ⌊realRem 1 h / realRem t h⌋₊ = p)
    (hev : evalMove .F t h = some z) :
    z = 1 - p*C.α + ((p:ℝ)*r - q - p*C.β)*h ∧
    (p:ℝ)*q/336 ≤ |(p:ℝ)*r - q - p*C.β| ∧ z < 1 / ((q:ℝ)*(p+1)) := by
  have he := hev
  simp only [evalMove,not_le.mpr hs.2.1,↓reduceIte] at he
  split_ifs at he with hv
  simp only [Option.some.injEq] at he
  have hvp := lt_of_not_ge hv
  refine ⟨?_,?_,he ▸ height hs hq hp (realRem_bounds (by norm_num) hs.2.1) hvp hfl⟩
  · rw [←he,realRem_eq_sub_floor_mul,hfl,realRem_eq_sub_floor_mul,hq,
      realRem_eq_sub_floor_mul,hr,hc.2.2]
    ring
  · have hh := (F_inv_slope_ge hs hc hvp hp hq hr hfl hev).2
    push_cast at hh
    apply le_of_mul_le_mul_left _ C.Q_pos
    refine hh.trans_eq ?_
    rw [←abs_of_pos C.Q_pos,←abs_mul,abs_of_pos C.Q_pos]
    congr 1
    unfold ProperCell.β
    field_simp [C.Q_pos.ne']

end ShortGCD.Modulus.Capacity
