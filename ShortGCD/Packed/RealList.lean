module

public import ShortGCD.Packed.Multiplier

@[expose] public section

/-! # The same multiplier list works for every real slope

Take the midpoint of a fine rational mesh. The mesh contains the
boundaries of all relevant tests. Rounding a point in a half-open
cell to its midpoint preserves floor values. Any closed approximation
interval containing the midpoint contains the entire cell.
-/

namespace ShortGCD.Packed

open Finset

namespace Mesh

variable {β : ℝ} {z j W : ℕ}

noncomputable def v (W : ℕ) (β : ℝ) := 2 * ⌊W * β⌋₊ + 1

lemma lt (h0 : 0 ≤ β) (hw : 0 < W) (hb : β < 1) : v W β < 2 * W := by
  have ha : ⌊W * β⌋₊ < W := (Nat.floor_lt (by positivity : (0:ℝ) ≤ (W:ℝ) * β)).mpr
    (mul_lt_of_lt_one_right (by positivity) hb)
  unfold v
  omega

lemma lower (hw : 0 < W) (hb : 0 ≤ β) (hz : 0 < z) (hd : z ∣ W) :
    j * (2*W) ≤ z * v W β → (j:ℝ) ≤ z * β := by
  obtain ⟨u,rfl⟩ := hd
  intro h
  unfold v at h
  rw [show j * (2*(z*u)) = z * (2*(j*u)) by ring] at h
  have hh := Nat.le_of_mul_le_mul_left h hz
  have hl : j*u ≤ ⌊↑(z*u) * β⌋₊ := by omega
  have hr : (j:ℝ)*u ≤ ↑(z*u)*β := by exact_mod_cast (Nat.le_floor_iff (by positivity)).mp hl
  have hu : 0 < u := Nat.pos_of_mul_pos_left hw
  push_cast at hr
  exact le_of_mul_le_mul_right (hr.trans_eq (by ring)) (by positivity : (0:ℝ) < u)

lemma upper (hw : 0 < W) (hb : 0 ≤ β) (hz : 0 < z) (hd : z ∣ W) :
    z * v W β ≤ j * (2*W) → (z:ℝ) * β < j := by
  obtain ⟨u,rfl⟩ := hd
  intro h
  unfold v at h
  rw [show j * (2*(z*u)) = z * (2*(j*u)) by ring] at h
  have hh := Nat.le_of_mul_le_mul_left h hz
  have hl : ⌊↑(z*u) * β⌋₊ < j*u := by omega
  have hu : 0 < u := Nat.pos_of_mul_pos_left hw
  have hr := (Nat.floor_lt (by positivity)).mp hl
  push_cast at hr
  exact lt_of_mul_lt_mul_right ((show (z:ℝ)*β*u = z*u*β by ring).trans_lt hr) (by positivity)

lemma floor (hw : 0 < W) (hb : 0 ≤ β) (hz : 0 < z) (hd : z ∣ W) :
    ⌊(z:ℝ) * β⌋₊ = z * v W β / (2*W) := by
  apply (Nat.floor_eq_iff (by positivity)).mpr
  constructor
  · exact lower hw hb hz hd (Nat.div_mul_le_self ..)
  · have hp := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*W)).mp
      (Nat.lt_succ_self (z*v W β/(2*W)))
    simpa using (upper hw hb hz hd hp.le)

lemma close {p q L : ℕ} (hw : 0 < W) (hb : 0 ≤ β) (hl : 0 < L) (hd : L*q ∣ W)
    (h : Close L (v W β) (2*W) p q) :
    |q*β-p| ≤ 1/(L:ℝ) := by
  have hz := Nat.mul_pos hl h.pos
  have ha : L*q * v W β ≤ (L*p+1)*(2*W) := by
    simpa [mul_assoc,add_mul] using h.above
  have hh := upper hw hb hz hd ha
  push_cast at hh
  have h' : (L:ℝ)*p ≤ L*q*β + 1 := by
    by_cases he : L*p = 0
    · rw [← Nat.cast_mul,he,Nat.cast_zero]
      positivity
    have hh' : (L*p-1)*(2*W) ≤ L*q*v W β := by
      have hu := h.below
      rw [← mul_assoc L p, ← mul_assoc L q] at hu
      rw [Nat.sub_mul,one_mul]
      omega
    have ht := lower hw hb hz hd hh'
    rw [Nat.cast_sub (by omega : 1 ≤ L*p)] at ht
    push_cast at ht
    linarith
  rw [abs_le]
  have hr : (0:ℝ) < L := by exact_mod_cast hl
  constructor
  · rw [neg_le, le_div_iff₀ hr]
    linarith
  rw [le_div_iff₀ hr]
  linarith

end Mesh

/-- A single list works on the entire real unit interval, with
no loss in cardinality, threshold, or approximation constant. -/
theorem real_list {T D H : ℕ} {s : Finset ℕ} (ht : 0 < T)
    (hs : s ⊆ range T) (hd : T ≤ D * #s) :
    ∃ l : Finset ℕ, l ⊆ Ico 1 (2^H) ∧ #l ≤ 8*D*(2*H+3) ∧
     ∀ β : ℝ, 0 ≤ β → β < 1 →
      (∃ p q : ℕ, p ≤ q ∧ 0 < q ∧ q < 16*T ∧ q ≤ 2^H ∧
        |q*β-p| ≤ 1/((2:ℝ)^H)) ∨
      (∃ r ∈ l, ⌊T * (r:ℝ) * β⌋₊ % T ∈ s) := by
  obtain ⟨l,hl,hc,h⟩ := multiplier_list ht hs hd H
  refine ⟨l.erase 0,?_,(card_le_card (erase_subset ..)).trans hc,?_⟩
  · intro r hr
    exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero (mem_erase.mp hr).1,mem_range.mp (hl (mem_erase.mp hr).2)⟩
  intro β hb hu
  let L : ℕ := 2^H
  let W := (L*L + T*L).factorial
  have hw : 0 < W := Nat.factorial_pos _
  have hL : 0 < L := pow_pos (by decide) _
  rcases h _ _ (Mesh.lt hb hw hu) with ⟨p,q,hq,hh⟩|⟨r,hr,hp,he⟩
  · have hd' : L*q ∣ W := Nat.dvd_factorial (Nat.mul_pos hL hh.pos)
      ((Nat.mul_le_mul_left _ hh.bound).trans (Nat.le_add_right _ _))
    refine Or.inl ⟨p,q,hh.top,hh.pos,hq,hh.bound,?_⟩
    simpa [L] using Mesh.close hw hb hL hd' hh
  · have hd' : T*r ∣ W := Nat.dvd_factorial (Nat.mul_pos ht hp)
      ((Nat.mul_le_mul_left T (mem_range.mp (hl hr)).le).trans (Nat.le_add_left _ _))
    refine Or.inr ⟨r,mem_erase.mpr ⟨hp.ne',hr⟩,?_⟩
    rw [← Nat.cast_mul,Mesh.floor hw hb (Nat.mul_pos ht hp) hd']
    exact he

end ShortGCD.Packed
