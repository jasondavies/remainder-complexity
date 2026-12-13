module

public import ShortGCD.Pivot.Avoid

@[expose] public section

/-! # Uniform counts of units on each part of a grid
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

variable {P : Finset ℕ} {n m w T i : ℕ}

def interval (P : Finset ℕ) (n m : ℕ) := free P (n+m) \ free P n

lemma mem_interval : i ∈ interval P n m ↔ n < i ∧ i ≤ n+m ∧ clear P i := by
  simp only [interval,mem_sdiff,mem_free]
  constructor
  · rintro ⟨⟨hi,hu,he⟩,hh⟩
    exact ⟨lt_of_not_ge (fun h => hh ⟨hi,h,he⟩),hu,he⟩
  · rintro ⟨hl,hu,he⟩
    exact ⟨⟨by omega,hu,he⟩,fun h => hl.not_ge h.2.1⟩

theorem interval_count (hP : ∀ p ∈ P, Nat.Prime p) (hm : 4*(#P+1)*2^#P ≤ m) (n) :
    m ≤ 2*(#P+1)*#(interval P n m) := by
  have hs : free P n ⊆ free P (n+m) := by
    intro i hi
    obtain ⟨h₁,h₂,h₃⟩ := mem_free.mp hi
    exact mem_free.mpr ⟨h₁,by omega,h₃⟩
  have he : (#(interval P n m):ℝ) + #(free P n) = #(free P (n+m)) := by
    exact_mod_cast card_sdiff_add_card_eq_card hs
  have hl := (abs_le.mp (free_bounds hP (n+m))).1
  have hu := (abs_le.mp (free_bounds hP n)).2
  rw [Nat.cast_add] at hl
  have hc : m*density P ≤ (#(interval P n m):ℝ) + 2*2^#P := by linarith
  have hh : 4*((#P:ℝ)+1)*2^#P ≤ m := by exact_mod_cast hm
  have ha := mul_le_mul_of_nonneg_left (density_lower hP) (Nat.cast_nonneg (α:=ℝ) m)
  have hb := mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ #P+1)
  exact_mod_cast (by linarith only [hh,ha,hb] :
    (m:ℝ) ≤ 2*((#P:ℝ)+1)*#(interval P n m))

lemma support_width (hw : 0 < w) :
    (2^#w.primeFactors)^2 ≤ 256*w := by
  let P := w.primeFactors \ range 4
  have h : #w.primeFactors ≤ #P + 4 := by
    have := le_card_sdiff (range 4) w.primeFactors
    rw [card_range] at this
    unfold P
    omega
  have h₁ : 4^#P ≤ w := by
    have hh : Packed.modulus P ∣ w :=
      (prod_dvd_prod_of_subset _ _ id (show P ⊆ w.primeFactors from sdiff_subset)).trans
        (Nat.prod_primeFactors_dvd _)
    apply le_trans _ (Nat.le_of_dvd hw hh)
    have hb (p) (hp : p ∈ P) : 4 ≤ p :=
      le_of_not_gt (fun e => (mem_sdiff.mp hp).2 (mem_range.mpr e))
    simpa [Packed.modulus] using prod_le_prod (s:=P) (f:=fun _ => 4) (g:=id) hb
  rw [← pow_mul,mul_comm, pow_mul]
  calc
    _ ≤ 4^(#P+4) := Nat.pow_le_pow_right (by decide) h
    _ = 256*4^#P := by rw [pow_add,mul_comm]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ h₁

def slots (T w i : ℕ) := interval w.primeFactors (w*i/T) (w/(2*T))

lemma slot_bounds {u : ℕ} (ht : 0 < T) (hw : 0 < w) (hi : i < T) (hu : u ∈ slots T w i) :
    u < w ∧ u.Coprime w ∧ T*u/w = i := by
  obtain ⟨hl,hh,hp⟩ := mem_interval.mp hu
  have ha : w*i < T*u := by
    exact (Nat.lt_mul_div_succ (w*i) ht).trans_le (Nat.mul_le_mul_left _ hl)
  have hb : T*u < w*(i+1) := by
    have h₀ := Nat.mul_le_mul_left T hh
    nlinarith [Nat.mul_div_le (w*i) T,Nat.mul_div_le w (2*T)]
  refine ⟨Nat.lt_of_mul_lt_mul_left (a:=T)
    (hb.trans_le ((Nat.mul_le_mul_left w hi).trans_eq (mul_comm ..))),?_,?_⟩
  · apply Nat.coprime_of_dvd'
    intro p h h₁ h₂
    exact False.elim (hp p (Nat.mem_primeFactors.mpr ⟨h,h₂,hw.ne'⟩) h₁)
  · exact Nat.div_eq_of_lt_le (by rw [mul_comm]; exact ha.le) (by rwa [mul_comm (i+1)])

theorem slots_many (ht : 0 < T) (hw : 0 < w)
    (ha : 65536*(#w.primeFactors+1)^2*T^2 ≤ w) (i : ℕ) :
    w ≤ 8*T*(#w.primeFactors+1)*#(slots T w i) := by
  let r := #w.primeFactors
  have hs : 16*(r+1)*2^r*T ≤ w := by
    have hm := support_width hw
    have h₁ : (16*(r+1)*2^r*T)^2 ≤ w^2 := calc
      _ = 256*(r+1)^2*T^2*(2^r)^2 := by ring
      _ ≤ 256*(r+1)^2*T^2*(256*w) := Nat.mul_le_mul_left _ hm
      _ = 65536*(r+1)^2*T^2*w := by ring
      _ ≤ w^2 := (Nat.mul_le_mul_right w ha).trans_eq (sq _).symm
    nlinarith
  have h₂ : 4*(r+1)*2^r ≤ w/(2*T) :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 2*T)).mpr (by linarith)
  have h₃ := interval_count (P:=w.primeFactors)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) h₂ (w*i/T)
  have hf : 1 ≤ w/(2*T) := le_trans (show 0 < 4*(r+1)*2^r by positivity) h₂
  have hg : w ≤ 4*T*(w/(2*T)) := by
    nlinarith [Nat.lt_mul_div_succ w (show 0 < 2*T by positivity)]
  exact (hg.trans (Nat.mul_le_mul_left (4*T) h₃)).trans_eq (by unfold slots; ring)

end ShortGCD.Pivot
