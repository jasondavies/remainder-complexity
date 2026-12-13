module

public import ShortGCD.Pivot.Blocks
public import ShortGCD.Pivot.Shears

@[expose] public section

/-! # A common list that preserves coprimality
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

open Packed

variable {n D T d w v A r : ℕ} {s : Finset ℕ}

def lower (n T : ℕ) := 65536*(2*n+1)^2*T^2

def count (n D : ℕ) := 16*D*(2*n+1)*(4*n+1)

def top (n : ℕ) := 2^(2*n)

lemma covered (ht : 0 < T) (hd : T ≤ D*#s) (hs : s ⊆ range T) (n : ℕ) :
    ∃ l ⊆ range (top n), #l ≤ count n D ∧
      ∀ v w : ℕ, 1 < w → v < w → v.Coprime w → lower n T ≤ w → w < top n →
      ∃ r ∈ l, r.Coprime w ∧ T*r*v/w%T ∈ s := by
  let U := range (top n)
  let V := (U ×ˢ U).filter fun p => 1 < p.2 ∧ p.1 < p.2 ∧ p.1.Coprime p.2 ∧ lower n T ≤ p.2
  have hu : U.Nonempty := ⟨0,mem_range.mpr (by unfold top; positivity)⟩
  have hv : #V < 2^(4*n+1) := by
    apply lt_of_le_of_lt (card_filter_le ..)
    rw [card_product]
    unfold U top
    rw [card_range,← pow_add,show 2*n+2*n = 4*n by ring,pow_succ]
    have : 0 < 2^(4*n) := by positivity
    omega
  have hk : 0 < D := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at hd; omega)
  have trial (p) (hp : p ∈ V) :
      tries s T (top n) p ⊆ U ∧ #U ≤ 16*D*(2*n+1)*#(tries s T (top n) p) := by
    obtain ⟨hv,hw,_,hc,hl⟩ := mem_filter.mp hp
    have hh := mem_range.mp (mem_product.mp hv).2
    have h₀ : 0 < p.2 := by omega
    have he : #p.2.primeFactors ≤ 2*n := factors_card h₀ hh.le
    have ha : 65536*(#p.2.primeFactors+1)^2*T^2 ≤ p.2 := by
      apply le_trans _ hl
      unfold lower
      gcongr
    refine ⟨filter_subset _ _,?_⟩
    rw [show #U = top n from card_range _]
    exact (many_tries ht h₀ hs hc hd ha hh.le).trans (by gcongr)
  obtain ⟨l,hl,hc,h⟩ := select_list (s:=V) (f:=tries s T (top n)) hu
    (by positivity : 0 < 16*D*(2*n+1)) trial hv
  refine ⟨l,hl,hc,?_⟩
  intro v w hw hv h₁ h₂ h₃
  obtain ⟨r,hr,he⟩ := h (v,w) (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (hv.trans h₃),mem_range.mpr h₃⟩,hw,hv,h₁,h₂⟩)
  exact ⟨r,hr,(mem_filter.mp he).2⟩

def Offers (s : Finset ℕ) (n T d : ℕ) : Prop :=
  ∀ v w : ℕ, 1 < w → v < w → v.Coprime w → w.Coprime T →
    lower n T ≤ w → w < top n → ∃ A ∈ s,
      0 < A ∧ 0 < residue A v w ∧ w.Coprime (residue A v w) ∧
      2^d * residue A v w < w

lemma deliver (ht : 0 < T) (hw : 1 < w) (hc : v.Coprime w) (hw' : w.Coprime T)
    (hr : r.Coprime w) (hg : T*r*v/w%T ∈ goodResidues T (2^d)) :
    0 < T*r ∧ 0 < residue (T*r) v w ∧ w.Coprime (residue (T*r) v w) ∧
      2^d * residue (T*r) v w < w := by
  have hp : 0 < r := Nat.pos_of_ne_zero (by intro he; simp [he] at hr; omega)
  have ha := Nat.mul_pos ht hp
  obtain ⟨hz,hu⟩ := reduced_coprime ha (hw'.mul_right hr.symm) hw hc
  have h : 2^d ≤ T.gcd (T*r*v/w%T) := (mem_filter.mp hg).2
  rw [Nat.gcd_comm,← Nat.gcd_rec] at h
  have hd : T.gcd (T*r*v/w) ∣ (T*r).gcd (T*r*v/w) :=
    Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _) (Nat.gcd_dvd_right ..)
  have hl := h.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha) hd)
  exact ⟨ha,hz,hu,(Nat.mul_le_mul_right _ hl).trans_lt
    (reduced (v:=v) ha (by omega : 0 < w)).2.1⟩

theorem menu (ht : 0 < T) (hd : T ≤ D * #(goodResidues T (2^d))) (n : ℕ) :
    ∃ s : Finset ℕ, #s ≤ count n D ∧
      (∀ A ∈ s, 0 < A ∧ A ≤ T * top n) ∧ Offers s n T d := by
  obtain ⟨l,hl,hc,h⟩ := covered ht hd (filter_subset _ _) n
  let f := fun r => T*r
  refine ⟨(l.erase 0).image f,card_image_le.trans ((card_erase_le ..).trans hc),?_,?_⟩
  · intro A hA
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hA
    obtain ⟨hn,hr⟩ := mem_erase.mp hr
    exact ⟨Nat.mul_pos ht (Nat.pos_of_ne_zero hn),
      Nat.mul_le_mul_left _ (mem_range.mp (hl hr)).le⟩
  intro v w hw hv hc hg ha hb
  obtain ⟨r,hr,h₁,h₂⟩ := h v w hw hv hc ha hb
  have he : r ≠ 0 := by intro e; simp [e] at h₁; omega
  exact ⟨f r,mem_image_of_mem _ (mem_erase.mpr ⟨he,hr⟩),deliver ht hw hc hg h₁ h₂⟩

end ShortGCD.Pivot
