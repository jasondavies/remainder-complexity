module

public import ShortGCD.Packed.Approximation
public import ShortGCD.Packed.Selection
public import ShortGCD.Packed.Rotation

@[expose] public section

/-! # A single list giving a gain on every slope

Either small coefficients give the full L-fold improvement, or one
member of a fixed list produces a quotient in the desired residue set.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset

variable {T D H L v w r p q : ℕ} {s : Finset ℕ}

def GoodList (T D H : ℕ) (s l : Finset ℕ) : Prop :=
  l ⊆ range (2^H) ∧ #l ≤ 8*D*(2*H+3) ∧
    ∀ v w : ℕ, v < w →
      (∃ p q : ℕ, q < 16*T ∧ Close (2^H) v w p q) ∨
      (∃ r ∈ l, 0 < r ∧ T*r*v/w%T ∈ s)

theorem multiplier_list (ht : 0 < T) (hs : s ⊆ range T) (hd : T ≤ D * #s)
    (H : ℕ) : ∃ l, GoodList T D H s l := by
  let L := 2^H
  have hl : 0 < L := by unfold L; positivity
  let tests := (range (L+1) ×ˢ range (L+1)).filter
    fun u => u.1.Coprime u.2 ∧ 16*T ≤ u.2
  have hc : tests.card < 2^(2*H+3) := by
    apply lt_of_le_of_lt (card_filter_le ..)
    rw [card_product,card_range]
    dsimp [L]
    rw [pow_add,pow_mul']
    nlinarith [show (0:ℕ) < 2^H by positivity]
  have hd' : 0 < D := Nat.pos_of_ne_zero (by intro he; rw [he,zero_mul] at hd; omega)
  obtain ⟨l,hl',hc',hh⟩ := select_list (s:=tests) (t:=range L) (f:=trials T L s)
    (by exact ⟨0,mem_range.mpr hl⟩) (by positivity : 0 < 8*D) (by
      rintro ⟨p,q⟩ h
      simp only [tests,mem_filter,mem_product,mem_range,Nat.lt_succ_iff] at h
      rw [card_range]
      exact ⟨filter_subset _ _, many_trials ht h.2.2 h.2.1 h.1.2 hs hd⟩) hc
  refine ⟨l, hl',hc',?_⟩
  intro v w hv
  obtain ⟨p,q,hpq,h⟩ := dirichlet hv hl
  rcases lt_or_ge q (16*T) with hq|hq
  · exact .inl ⟨p,q,hq,h⟩
  obtain ⟨r,hr,he⟩ := hh (p,q) (by
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h.top.trans h.bound)),
      mem_range.mpr (Nat.lt_succ_of_le h.bound)⟩,hpq,hq⟩)
  obtain ⟨hr',i,hi,hgood⟩ := mem_filter.mp he
  have hit := hgood.transfer ht (mem_range.mp (hs hi)) (mem_range.mp hr')
    (Nat.zero_lt_of_lt hv) h.above h.below
  right
  exact ⟨r,hr,hgood.pos ht,hit.symm ▸ hi⟩

/-- The new linear combination is nonzero because the true reduced
denominator is larger than every candidate multiplier. -/
theorem shrink_close (h : Close L v w p q)
    (ha : ¬ w ∣ q*v) :
    0 < Nat.dist (q*v) (p*w) ∧ L * Nat.dist (q*v) (p*w) ≤ w := by
  refine ⟨Nat.dist_pos_of_ne fun he => ha (he ▸ dvd_mul_left _ _),?_⟩
  rw [← Nat.dist_mul_left, Nat.dist]
  have := h.above
  have := h.below
  omega

def gain (T r v w : ℕ) := T.gcd (T*r*v/w)

def first (T r v w : ℕ) := T*r / gain T r v w

def second (T r v w : ℕ) := T*r*v/w / gain T r v w

theorem shrink_hit (ht : 0 < T) (ha : ¬ w ∣ T*r*v) (hw : 0 < w)
    (hv : v < w) (hr : 0 < r) {G : ℕ} (h : G ≤ gain T r v w) :
    let a := first T r v w
    let b := second T r v w
    a ≤ T*r ∧ b ≤ T*r ∧ b*w < a*v ∧ G*(a*v-b*w) < w := by
  let F := gain T r v w
  have hp : 0 < F := Nat.gcd_pos_of_pos_left _ ht
  have h₁ : F * first T r v w = T*r :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _)
  have h₂ : F * second T r v w = T*r*v/w :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have he : F*(first T r v w*v - second T r v w*w) = T*r*v % w := by
    rw [Nat.mul_sub, ← mul_assoc, ← mul_assoc, h₁,h₂, Nat.mod_eq_sub_div_mul]
  refine ⟨Nat.div_le_self ..,(Nat.div_le_self ..).trans ?_,?_,?_⟩
  · exact ((Nat.div_lt_iff_lt_mul hw).mpr (Nat.mul_lt_mul_of_pos_left hv
      (Nat.mul_pos ht hr))).le
  · have hh := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero ha)
    rw [← he] at hh
    exact tsub_pos_iff_lt.mp (Nat.pos_of_mul_pos_left hh)
  · exact (Nat.mul_le_mul_right _ h).trans_lt (he.trans_lt (Nat.mod_lt _ hw))

theorem gain_of_good {G : ℕ} (h : T*r*v/w%T ∈ s)
    (hs : ∀ i ∈ s, G ≤ T.gcd i) : G ≤ gain T r v w := by
  unfold gain
  rw [Nat.gcd_rec,Nat.gcd_comm]
  exact hs _ h

end ShortGCD.Packed
