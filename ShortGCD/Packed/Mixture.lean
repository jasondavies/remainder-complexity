module

public import Mathlib

@[expose] public section

/-! # Keeping the gcd small at a change of scale

A different prime can be responsible for the largest valuation at each
position. For a fixed prime, use an index of maximal valuation as the
origin and charge every other index to its distance from the origin.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset

variable {w a b n : ℕ}

/-- Two common divisibilities in a primitive arithmetic progression
force a divisibility of the difference of indices. -/
theorem common_step (h : a.Coprime b) {i j u : ℕ}
    (hi : u ∣ a+i*b) (hj : u ∣ a+j*b) : u ∣ j-i := by
  have hc : (a+i*b).Coprime b := by simpa using h
  apply (Nat.Coprime.of_dvd_left hi hc).dvd_of_dvd_mul_right
  simpa [Nat.sub_mul,Nat.add_sub_add_left] using Nat.dvd_sub hj hi

theorem progression_divides (hw : 0 < w) (h : a.Coprime b) (n : ℕ) :
    (∏ i ∈ range (n+1), w.gcd (a+i*b)) ∣ w*n.factorial := by
  let d (i : ℕ) := w.gcd (a+i*b)
  have hd (i : ℕ) : d i ≠ 0 := (Nat.gcd_pos_of_pos_left _ hw).ne'
  have hprod : (∏ i ∈ range (n+1), d i) ≠ 0 :=
    (prod_pos fun i _ => Nat.pos_of_ne_zero (hd i)).ne'
  rw [← Nat.factorization_le_iff_dvd hprod (by positivity)]
  intro p
  by_cases hp : p.Prime
  · let v (i : ℕ) := (d i).factorization p
    obtain ⟨i,hi,hmax⟩ := exists_max_image (range (n+1)) v (by simp)
    have hii : i ≤ n := by simpa using hi
    have hm : v i ≤ w.factorization p :=
      (hp.pow_dvd_iff_le_factorization hw.ne').mp
        ((Nat.ordProj_dvd (d i) p).trans (Nat.gcd_dvd_left _ _))
    have dist (j : ℕ) (hj : j ≤ n) :
        p^v j ∣ i-j ∧ p^v j ∣ j-i := by
      have h₁ : p^v j ∣ a+i*b :=
        ((hp.pow_dvd_iff_le_factorization (hd i)).mpr
          (hmax j (mem_range.mpr (by omega)))).trans (Nat.gcd_dvd_right ..)
      have h₂ := (Nat.ordProj_dvd (d j) p).trans (Nat.gcd_dvd_right ..)
      exact ⟨common_step h h₂ h₁, common_step h h₁ h₂⟩
    have hfact (k : ℕ) : k.factorial.factorization p =
        ∑ j ∈ range k, (j+1).factorization p := by
      rw [Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod_apply (by simp)]
    have hl : ∑ j ∈ range i, v j ≤ i.factorial.factorization p := by
      rw [hfact, ← sum_range_reflect v i]
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      apply (hp.pow_dvd_iff_le_factorization (by omega : j+1 ≠ 0)).mp
      convert (dist (i-1-j) (by omega)).1 using 1
      omega
    have hr : ∑ j ∈ range (n-i), v (i+1+j) ≤ (n-i).factorial.factorization p := by
      rw [hfact]
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      apply (hp.pow_dvd_iff_le_factorization (by omega : j+1 ≠ 0)).mp
      convert (dist (i+1+j) (by omega)).2 using 1
      omega
    have hc := (Nat.factorization_le_iff_dvd (by positivity) (Nat.factorial_ne_zero n)).mpr
      (Nat.factorial_mul_factorial_dvd_factorial hii) p
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply] at hc
    rw [Nat.factorization_mul hw.ne' (Nat.factorial_ne_zero _), Finsupp.add_apply,
      Nat.factorization_prod_apply (g:=d) (fun j _ => hd j)]
    change ∑ j ∈ range (n+1), v j ≤ _
    rw [show n+1 = i+1+(n-i) by omega, sum_range_add, sum_range_succ]
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

theorem small_gcd (hw : 0 < w) (hw' : w ≤ 2^n) (hn : 0 < n)
    (h : a.Coprime b) : ∃ i < n, w.gcd (a+i*b) ≤ 2*n := by
  cases n with
  | zero => omega
  | succ n =>
    by_contra! he
    have h₁ : (2*(n+1)+1)^(n+1) ≤ ∏ i ∈ range (n+1), w.gcd (a+i*b) := by
      simpa using prod_le_prod (s:=range (n+1)) (f:=fun _ => 2*(n+1)+1)
        (g:=fun i => w.gcd (a+i*b)) fun i hi => he i (mem_range.mp hi)
    have h₂ : n.factorial ≤ (n+1)^(n+1) :=
      (Nat.factorial_le_pow n).trans
        ((Nat.pow_le_pow_left (by omega : n ≤ n+1) _).trans
          (Nat.pow_le_pow_right hn (by omega)))
    have h₃ := h₁.trans ((Nat.le_of_dvd (by positivity) (progression_divides hw h n)).trans
      (Nat.mul_le_mul hw' h₂))
    rw [← mul_pow] at h₃
    exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) hn.ne').not_ge h₃


/-- At most N choices of the companion suffice to keep the extraneous
factor at most 2N, for a modulus with at most N bits. -/
theorem mixture (hw : 0 < w) (hw' : w ≤ 2^n) (hn : 0 < n)
    (hg : 0 < a.gcd b) (hd : a.gcd b ∣ w) :
    ∃ i < n, w.gcd (a+i*b) ≤ a.gcd b * (2*n) := by
  let g := a.gcd b
  have hp : 0 < w/g := Nat.div_pos (Nat.le_of_dvd hw hd) hg
  obtain ⟨i,hi,h⟩ := small_gcd hp ((Nat.div_le_self _ _).trans hw') hn
    (Nat.coprime_div_gcd_div_gcd hg)
  refine ⟨i,hi,?_⟩
  have he : g*(a/g+i*(b/g)) = a+i*b := by
    rw [Nat.mul_add, mul_left_comm g i, Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  change (w/g).gcd (a/g+i*(b/g)) ≤ _ at h
  have hm := Nat.mul_le_mul_left g h
  rw [← Nat.gcd_mul_left, he, Nat.mul_div_cancel' hd] at hm
  exact hm

/-- One of the two original operands avoids every denominator up to Q.
This test does not need either operand to be a unit modulo w. -/
theorem long_denominator {Q : ℕ} (hg : 0 < a.gcd b) (h : Q^2 * a.gcd b < w) :
    ∃ c ∈ ({a,b} : Finset ℕ), ∀ s : ℕ, 0 < s → s ≤ Q → ¬ w ∣ s*(c%w) := by
  by_contra! he
  obtain ⟨s,hs,hs',ha⟩ := he a (by simp)
  obtain ⟨t,ht,ht',hb⟩ := he b (by simp)
  have h₁ : w ∣ s*a := by
    simpa only [Nat.mul_mod_mod, Nat.dvd_mod_iff (dvd_refl w)] using
      (Nat.dvd_mod_iff (dvd_refl w)).mpr ha
  have h₂ : w ∣ t*b := by
    simpa only [Nat.mul_mod_mod, Nat.dvd_mod_iff (dvd_refl w)] using
      (Nat.dvd_mod_iff (dvd_refl w)).mpr hb
  have hh : w ∣ s*t * a.gcd b := by
    rw [← Nat.gcd_mul_left]
    apply Nat.dvd_gcd
    · rw [mul_comm s t, mul_assoc]
      exact dvd_mul_of_dvd_right h₁ _
    · rw [mul_assoc]
      exact dvd_mul_of_dvd_right h₂ _
  have hm := Nat.le_of_dvd (by positivity) hh
  rw [sq] at h
  exact h.not_ge (hm.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs' ht')))

end ShortGCD.Packed
