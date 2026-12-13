module

public import ShortGCD.Pivot.Units

@[expose] public section

/-! # Multipliers that avoid the current denominator
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

variable {S : Finset ℕ} {T w v r L D : ℕ}

/-- The values to aim for in one complete block of residues. -/
def aims (S : Finset ℕ) (T w : ℕ) := S.biUnion (slots T w)

lemma mem_aims (ht : 0 < T) (hw : 0 < w) (hs : S ⊆ range T) {i : ℕ}
    (hi : i ∈ aims S T w) : i < w ∧ i.Coprime w ∧ T*i/w ∈ S := by
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp hi
  obtain ⟨hi,hc,hd⟩ := slot_bounds ht hw (mem_range.mp (hs hj)) he
  exact ⟨hi,hc,hd.symm ▸ hj⟩

lemma aims_count (ht : 0 < T) (hw : 0 < w) (hs : S ⊆ range T) (hd : T ≤ D*#S)
    (ha : 65536*(#w.primeFactors+1)^2*T^2 ≤ w) :
    w ≤ 8*D*(#w.primeFactors+1)*#(aims S T w) := by
  have hj : (S : Set ℕ).PairwiseDisjoint (slots T w) := by
    intro i hi j hj h
    apply disjoint_left.mpr
    intro u hu hv
    exact h ((slot_bounds ht hw (mem_range.mp (hs hi)) hu).2.2.symm.trans
      (slot_bounds ht hw (mem_range.mp (hs hj)) hv).2.2)
  have he := sum_le_sum (s:=S) fun i _ => slots_many ht hw ha i
  rw [sum_const, nsmul_eq_mul,← mul_sum,← card_biUnion hj] at he
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    _ ≤ D * #S * w := Nat.mul_le_mul_right _ hd
    _ = D * (#S*w) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left D he).trans_eq (by unfold aims; ring)

lemma cycle (ht : 0 < T) (hw : 0 < w) :
    T*r*v/w%T = T*(v*r%w)/w := by
  have hl : T*(v*r%w)/w < T :=
    (Nat.div_lt_iff_lt_mul hw).mpr (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hw) ht)
  have he : T*r*v = T*(v*r%w)+w*(T*(v*r/w)) := by
    calc
      _ = T*(v*r%w+w*(v*r/w)) := by rw [Nat.mod_add_div]; ring
      _ = _ := by ring
  rw [he,Nat.add_mul_div_left _ _ hw,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]

def tries (S : Finset ℕ) (T L : ℕ) (p : ℕ × ℕ) :=
  (range L).filter fun r => r.Coprime p.2 ∧ T*r*p.1/p.2%T ∈ S

/-- Count complete blocks whose reduced residues land in a prescribed
set of units. The target set need not be an interval. -/
theorem rotate (hw : 0 < w) (hc : v.Coprime w) (U V : Finset ℕ)
    (hu : ∀ i ∈ U, i < w ∧ i.Coprime w)
    (hgood : ∀ r < L, r.Coprime w → v*r%w ∈ U → r ∈ V) :
    #U * (L/w) ≤ #V := by
  choose g hg he using fun i : ℕ => Nat.exists_mul_mod_eq_of_coprime i hc hw.ne'
  let f (p : ℕ × ℕ) := g p.1 + p.2*w
  let V' := U ×ˢ range (L/w)
  have hi (p) (hp : p ∈ V') : v * f p % w = p.1 := by
    have ha := (hu _ (mem_product.mp hp).1).1
    rw [show f p = g p.1 + p.2*w from rfl,mul_add,← mul_assoc v,
      Nat.add_mul_mod_self_right,he,Nat.mod_eq_of_lt ha]
  rw [← card_range (L/w),← card_product]
  apply card_le_card_of_injOn f
  · rintro ⟨i,j⟩ h
    have hh := hi (i,j) h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    have hl : f (i,j) < L := by
      have hk := (Nat.le_div_iff_mul_le hw).mp (show j+1 ≤ L/w from mem_range.mp h₂)
      rw [add_mul,one_mul] at hk
      exact (show g i + j*w < L by have := hg i; omega)
    have ha := (hu _ h₁).2
    have hm : w.Coprime (v * f (i,j)) := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,hh]
      exact ha
    refine hgood _ hl (Nat.coprime_mul_iff_right.mp hm).2.symm ?_
    rw [hh]
    exact h₁
  · rintro ⟨i,j⟩ h ⟨u,k⟩ h' e
    have he : i = u := (hi _ h).symm.trans ((congrArg (fun t => v*t%w) e).trans (hi _ h'))
    subst u
    have h₁ : j = k := Nat.eq_of_mul_eq_mul_right hw (Nat.add_left_cancel e)
    rw [h₁]

lemma grid (ht : 0 < T) (hw : 0 < w) (hs : S ⊆ range T) (hc : v.Coprime w) :
    #(aims S T w) * (L/w) ≤ #(tries S T L (v,w)) := by
  refine rotate hw hc _ _ (fun i hi => ?_) ?_
  · obtain ⟨hl,hh,_⟩ := mem_aims ht hw hs hi
    exact ⟨hl,hh⟩
  intro r hr h₁ h₂
  refine mem_filter.mpr ⟨mem_range.mpr hr,h₁,?_⟩
  rw [cycle ht hw]
  exact (mem_aims ht hw hs h₂).2.2

theorem many_tries (ht : 0 < T) (hw : 0 < w) (hs : S ⊆ range T) (hc : v.Coprime w)
    (hd : T ≤ D*#S) (ha : 65536*(#w.primeFactors+1)^2*T^2 ≤ w) (hl : w ≤ L) :
    L ≤ 16*D*(#w.primeFactors+1)*#(tries S T L (v,w)) := by
  have h₂ : 1 ≤ L/w := Nat.div_pos hl hw
  calc
    _ ≤ 2*w*(L/w) := by nlinarith [Nat.lt_mul_div_succ L hw]
    _ ≤ 2*(8*D*(#w.primeFactors+1)*#(aims S T w))*(L/w) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (aims_count ht hw hs hd ha))
    _ = 16*D*(#w.primeFactors+1)*(#(aims S T w)*(L/w)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (grid ht hw hs hc)

end ShortGCD.Pivot
