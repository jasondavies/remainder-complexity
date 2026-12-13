module

public import ShortGCD.Pivot.Pull

@[expose] public section

/-! # A finite bound for the divisor weights
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

variable {D P : Finset ℕ} {b : ℝ} {p A : ℕ}

lemma small (hb : 1/2 ≤ b) (hp : p.Prime) : down b p ≤ 3/4 := by
  have h₁ : down (b+b) p ≤ down 1 p := by
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.pos : (1:ℝ) ≤ p)
      (by linarith)
  rw [down_add hp.pos] at h₁
  have h₂ := down_anti (by norm_num : (0:ℝ) ≤ 1) (by decide : 0 < 2) hp.two_le
  rw [down_one 2] at h₂
  norm_num at h₂
  nlinarith

lemma exp_weight {u : ℝ} (hu : 0 ≤ u) (hl : u ≤ 3/4) :
    1 ≤ (1-u)*exp (4*u) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4*u))
    (show 0 ≤ 1-u by linarith))
  nlinarith

lemma strip (p : ℕ)
    (h : ∀ d ∈ D, p ∣ d → d/p ∈ D) :
    (1-down b p) * (∑ d ∈ D, down b d) ≤ ∑ d ∈ D with ¬p ∣ d, down b d := by
  have hm : ∑ d ∈ D with p ∣ d, down b d ≤ down b p * ∑ d ∈ D, down b d := by
    rw [mul_sum]
    apply sum_le_sum_of_injOn (fun d => d/p)
    · intro d hd k hk he
      have h₁ := Nat.mul_div_cancel' (mem_filter.mp hd).2
      have h₂ := Nat.mul_div_cancel' (mem_filter.mp hk).2
      exact h₁.symm.trans ((congrArg (p*·) he).trans h₂)
    · intro y hy
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
      exact h d (mem_filter.mp hd).1 (mem_filter.mp hd).2
    · intro d hd
      rw [← down_mul,Nat.mul_div_cancel' (mem_filter.mp hd).2]
    · exact fun _ _ _ => mul_nonneg (down_nn ..) (down_nn ..)
  linarith [sum_filter_add_sum_filter_not D (fun d => p ∣ d) (down b)]

private theorem factor_bound (hb : 1/2 ≤ b)
    (hp : ∀ p ∈ P, Nat.Prime p) (hd : ∀ d ∈ D, 0 < d)
    (h : ∀ d ∈ D, ∀ t, t ∣ d → t ∈ D)
    (hc : ∀ d ∈ D, ∀ p : ℕ, p.Prime → p ∣ d → p ∈ P) :
    ∑ d ∈ D, down b d ≤ exp (4 * ∑ p ∈ P, down b p) := by
  induction P using Finset.induction_on generalizing D with
  | empty =>
    have h₁ : D ⊆ {1} := by
      intro d he
      by_contra hh
      have ht : d ≠ 1 := by simpa using hh
      obtain ⟨p,hp,hf⟩ := Nat.exists_prime_and_dvd ht
      exact (notMem_empty p (hc d he p hp hf))
    apply le_trans (sum_le_sum_of_subset_of_nonneg h₁ (fun _ _ _ => down_nn ..))
    simp [down]
  | @insert p P he ih =>
    let U := D.filter fun d => ¬p ∣ d
    have hu := strip (b:=b) (D:=D) p fun d ha hf => h d ha _ (Nat.div_dvd_of_dvd hf)
    have hh : ∑ d ∈ U, down b d ≤ exp (4 * ∑ r ∈ P, down b r) := by
      refine ih (fun r hr => hp r (mem_insert_of_mem hr))
        (fun d h₁ => hd d (mem_filter.mp h₁).1) ?_ ?_
      · intro d hi t ht
        obtain ⟨ha,hn⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨h d ha t ht, fun hh => hn (hh.trans ht)⟩
      · intro d hi t ht hm
        obtain ⟨ha,hn⟩ := mem_filter.mp hi
        exact (mem_insert.mp (hc d ha t ht hm)).resolve_left fun e => hn (e ▸ hm)
    have hz := exp_weight (down_nn ..) (small hb (hp p (mem_insert_self ..)))
    rw [sum_insert he,mul_add,exp_add]
    calc
      _ ≤ (1-down b p)*exp (4*down b p)*(∑ d ∈ D, down b d) :=
        le_mul_of_one_le_left (sum_nonneg fun _ _ => down_nn ..) hz
      _ = exp (4*down b p)*((1-down b p)*(∑ d ∈ D, down b d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hu.trans hh) (exp_pos _).le

/-- No uniform bound on the number of divisors is necessary. -/
theorem divisor_bound (hb : 1/2 ≤ b) (ha : 0 < A) :
    divisorSum b A ≤ exp (4 * ∑ p ∈ A.primeFactors, down b p) := by
  refine factor_bound hb (fun _ h => Nat.prime_of_mem_primeFactors h)
    (fun _ h => Nat.pos_of_mem_divisors h) ?_ ?_
  · intro d hd t ht
    exact Nat.mem_divisors.mpr ⟨ht.trans (Nat.mem_divisors.mp hd).1,ha.ne'⟩
  · intro d hd p hp h
    exact Nat.mem_primeFactors.mpr ⟨hp,h.trans (Nat.mem_divisors.mp hd).1,ha.ne'⟩

end ShortGCD.Pivot
