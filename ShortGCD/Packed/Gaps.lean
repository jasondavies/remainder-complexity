module

public import ShortGCD.Packed.Distinct

@[expose] public section

/-! # A uniform gcd bound for disjoint gaps -/

noncomputable section

namespace ShortGCD.Packed

open Finset

namespace Prefix

variable {u v p x y : Point} {a b H L M m r s X Y : ℕ} {i : Bool}
    {T : Finset Point}

theorem ratio_of_failure (hl : 0 < L) (hx : 0 < X) (hy : 0 < Y)
    (hx' : X ≤ m) (hy' : Y ≤ m) (hu : m ≤ M*X) (hv : m ≤ M*Y)
    (hg : m/L < X.gcd Y) :
    ∃ r s : ℕ, 0 < r ∧ r ≤ L ∧ s ≤ L ∧ r ≤ M*s ∧ s ≤ M*r ∧ r*X = s*Y := by
  let g := X.gcd Y
  have hp : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hi : m < L*g := by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hl).mp hg
  have h₁ : Y/g*g = Y := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have h₂ : X/g*g = X := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  refine ⟨Y/g,X/g,Nat.div_pos (Nat.gcd_le_right _ hy) hp,
    Nat.le_of_mul_le_mul_right (h₁.le.trans (hy'.trans hi.le)) hp,
    Nat.le_of_mul_le_mul_right (h₂.le.trans (hx'.trans hi.le)) hp,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hp
    rw [h₁,mul_assoc,h₂]
    exact hy'.trans hu
  · apply Nat.le_of_mul_le_mul_right _ hp
    rw [h₂,mul_assoc,h₁]
    exact hx'.trans hv
  · apply Nat.eq_of_mul_eq_mul_right hp
    rw [mul_right_comm,h₁,mul_right_comm (X/g),h₂,mul_comm]

def GapControl (U : Finset ℕ) (m M : ℕ) :=
  ∀ a ∈ U, ∀ b ∈ U, a < b → m ≤ M*(b-a)

theorem Group.disjoint (G : Group a b H M p i T) (C : Clear a b (cutoff H L) m p i)
    (hm : 0 < m) (hl : 0 < L) (hs : GapControl (T.image (val m)) m M)
    {A B X Y : ℕ}
    (ha : A ∈ T.image (val m)) (hb : B ∈ T.image (val m)) (hab : A < B)
    (hx : X ∈ T.image (val m)) (hy : Y ∈ T.image (val m)) (hxy : X < Y)
    (hxa : X ≠ A) (hxb : X ≠ B) (hya : Y ≠ A) (hyb : Y ≠ B) :
    Nat.gcd (B-A) (Y-X) ≤ m/L := by
  have h₁ := hs _ ha _ hb hab
  have h₂ := hs _ hx _ hy hxy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hy
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  by_contra! hg
  obtain ⟨r,s,hp,hr,hs',h₃,h₄,he⟩ := ratio_of_failure hl
    (Nat.sub_pos_of_lt hab) (Nat.sub_pos_of_lt hxy)
    ((Nat.sub_le ..).trans (val_lt hm _).le)
    ((Nat.sub_le ..).trans (val_lt hm _).le) h₁ h₂ hg
  have hrow := ((G.rows _ hu).sub (G.rows _ hv)).mix
    ((G.rows _ hx').sub (G.rows _ hy)) hr hs'
  have hsize := G.four hu hv hx' hy
    (ne_of_apply_ne (val m) hab.ne') (ne_of_apply_ne (val m) hyb.symm)
    (ne_of_apply_ne (val m) hxb.symm) (ne_of_apply_ne (val m) hya.symm)
    (ne_of_apply_ne (val m) hxa.symm) (ne_of_apply_ne (val m) hxy.ne')
    hp h₃ h₄
  exact C _ hrow hsize (val_mix hm hab.le hxy.le he)

end Prefix

end ShortGCD.Packed
