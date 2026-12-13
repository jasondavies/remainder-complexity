module

public import ShortGCD.Pivot.Cover
public import ShortGCD.Pivot.Path

@[expose] public section

/-! # Preparing a denominator coprime to the prime product
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

open Packed

variable {P : Finset ℕ} {T w v n : ℕ}

def window (w T : ℕ) := interval (w*T).primeFactors 0 (w-1)

lemma offers (hw : 0 < w) (ht : 0 < T) {u : ℕ} (hu : u ∈ window w T) :
    u < w ∧ u.Coprime w ∧ u.Coprime T := by
  obtain ⟨hl,hh,hc⟩ := mem_interval.mp hu
  have he : u.Coprime (w*T) := by
    apply Nat.coprime_of_dvd'
    intro p hp hd hf
    exact False.elim (hc p (Nat.mem_primeFactors.mpr ⟨hp,hf,(Nat.mul_pos hw ht).ne'⟩) hd)
  exact ⟨by omega, Nat.coprime_mul_iff_right.mp he⟩

lemma window_size (ht : 0 < T) (hw : 1 < w) (h : lower n T ≤ w)
    (hl : w*T ≤ top n) : w ≤ 4*(2*n+1)*#(window w T) := by
  have h₀ : 0 < w := by omega
  let r := #(w*T).primeFactors
  have hr : r ≤ 2*n := factors_card (Nat.mul_pos h₀ ht) hl
  have ha : 16*(r+1)*2^r ≤ w := by
    have hh := support_width (Nat.mul_pos h₀ ht)
    have he : (16*(r+1)*2^r)^2 ≤ w^2 := calc
      _ = 256*(r+1)^2*(2^r)^2 := by ring
      _ ≤ 256*(2*n+1)^2*(256*(w*T)) := by gcongr
      _ = 65536*(2*n+1)^2*T*w := by ring
      _ ≤ lower n T*w := by
        unfold lower
        gcongr
        simpa using Nat.pow_le_pow_right ht (show 1 ≤ 2 by decide)
      _ ≤ w^2 := (Nat.mul_le_mul_right w h).trans_eq (sq _).symm
    nlinarith
  have h₂ : 4*(r+1)*2^r ≤ w-1 := by
    have hh : 16*(r+1)*2^r = 4*(4*(r+1)*2^r) := by ring
    omega
  have hc := interval_count (P:=(w*T).primeFactors)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) h₂ 0
  change w-1 ≤ 2*(r+1)*#(window w T) at hc
  have h₁ : r+1 ≤ 2*n+1 := by omega
  have hh := Nat.mul_le_mul_right #(window w T) h₁
  linarith [show w-1+1=w by omega]

def prepare (T n : ℕ) (p : ℕ × ℕ) := (range (top n)).filter fun r =>
  r.Coprime p.2 ∧ (p.1*r%p.2).Coprime T

lemma prepare_many (ht : 0 < T) (hw : 1 < w) (hv : v.Coprime w) (h : lower n T ≤ w)
    (hl : w*T ≤ top n) :
    top n ≤ 16*(2*n+1)*#(prepare T n (v,w)) := by
  have h₀ : 0 < w := by omega
  have hh := (Nat.le_mul_of_pos_right w ht).trans hl
  have hc := window_size ht hw h hl
  have ha : #(window w T)*(top n/w) ≤ #(prepare T n (v,w)) := by
    refine rotate h₀ hv _ _ ?_ ?_
    · intro u hu
      obtain ⟨hl,hm,_⟩ := offers h₀ ht hu
      exact ⟨hl,hm⟩
    exact fun r hr he hu => mem_filter.mpr ⟨mem_range.mpr hr,he,(offers h₀ ht hu).2.2⟩
  have h₁ := Nat.div_pos hh h₀
  calc
    _ ≤ 2*w*(top n/w) := by nlinarith [Nat.lt_mul_div_succ (top n) h₀]
    _ ≤ 2*(4*(2*n+1)*#(window w T))*(top n/w) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
    _ = 8*(2*n+1)*(#(window w T)*(top n/w)) := by ring
    _ ≤ _ := by gcongr; decide

def Prepares (s : Finset ℕ) (n T : ℕ) : Prop :=
  ∀ v w, 1 < w → v < w → Nat.Coprime v w → lower n T ≤ w → w*T ≤ top n → w < top n →
    ∃ A ∈ s, 0 < residue A v w ∧ residue A v w < w ∧
      w.Coprime (residue A v w) ∧ (residue A v w).Coprime T

theorem preparation (ht : 0 < T) (n : ℕ) :
    ∃ S : Finset ℕ, #S ≤ count n 1 ∧ (∀ A ∈ S, 0 < A ∧ A ≤ top n) ∧ Prepares S n T := by
  let U := range (top n)
  let V := (U ×ˢ U).filter fun p =>
    1 < p.2 ∧ p.1 < p.2 ∧ p.1.Coprime p.2 ∧ lower n T ≤ p.2 ∧ p.2*T ≤ top n
  have hu : (range (top n)).Nonempty := ⟨0,mem_range.mpr (by unfold top; positivity)⟩
  have trial (p) (hp : p ∈ V) :
      prepare T n p ⊆ range (top n) ∧
        #(range (top n)) ≤ 16*(2*n+1)*#(prepare T n p) := by
    obtain ⟨_,hw,_,hc,hl,hh⟩ := mem_filter.mp hp
    rw [card_range]
    exact ⟨filter_subset _ _,prepare_many ht hw hc hl hh⟩

  have hV : #V < 2^(4*n+1) := by
    apply lt_of_le_of_lt (card_filter_le ..)
    rw [card_product]
    unfold U top
    rw [card_range,← pow_add,show 2*n+2*n = 4*n by ring,pow_succ]
    have : 0 < 2^(4*n) := by positivity
    omega
  obtain ⟨l,hl,hc,h⟩ := select_list (s:=V) (f:=prepare T n) hu
    (by positivity : 0 < 16*(2*n+1)) trial hV
  refine ⟨l.erase 0,(card_erase_le ..).trans (by simpa [count] using hc),?_,?_⟩
  · intro A hA
    obtain ⟨hn,ha⟩ := mem_erase.mp hA
    exact ⟨Nat.pos_of_ne_zero hn,(mem_range.mp (hl ha)).le⟩
  intro v w hw hv hc hg ha hb
  obtain ⟨r,hr,he⟩ := h (v,w) (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (hv.trans hb),mem_range.mpr hb⟩,hw,hv,hc,hg,ha⟩)
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp he
  change (v*r%w).Coprime T at h₂
  change r.Coprime w at h₁
  have hp : 0 < r := Nat.pos_of_ne_zero (by intro e; simp [e] at h₁; omega)
  obtain ⟨hf,hl,_,hm⟩ := reduced (v:=v) hp (by omega : 0 < w)
  obtain ⟨hz,hu⟩ := reduced_coprime hp h₁.symm hw hc
  refine ⟨r,mem_erase.mpr ⟨hp.ne',hr⟩,hz,
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_mem_divisors hf)).trans_lt hl,hu,
    h₂.of_dvd_left ?_⟩
  rw [mul_comm v r,← hm]
  exact dvd_mul_left ..

end ShortGCD.Pivot
