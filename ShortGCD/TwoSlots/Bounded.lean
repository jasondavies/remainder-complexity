module

public import ShortGCD.TwoSlots.Ternary
public import ShortGCD.TwoSlots.Congruence

@[expose] public section

/-! # The separation with all partial quotients bounded by three

The original alternating family has a linear no-reload cost. Its optimal
cost with a single reload is logarithmic in the input bit length, the same
order as unrestricted generation and even parallel depth.
-/

namespace ShortGCD.TwoSlots

open Finset

open Solo Hierarchy Continuants OptimalPaths

variable {m k : ℕ}

lemma digits (n : ℕ) :
    Digits 3 (O n) (E n) ∧ Digits 3 (E (n+1)) (O n) := by
  have second (n : ℕ) (h : Digits 3 (O n) (E n)) :
      Digits 3 (E (n+1)) (O n) := by
    have hp := hard_properties n
    apply Digits.step (by omega) (by rw [E_succ]; omega)
    · have hle := (Nat.div_lt_iff_lt_mul (by omega : 0 < O n)).mpr
        (by rw [E_succ]; omega : E (n+1) < 4 * O n)
      omega
    · rwa [E_mod_O]
  induction n with
  | zero =>
    have h : Digits 3 3 2 :=
      .step (by decide) (by decide) (by decide)
        (.step (by decide) (by decide) (by decide) (.stop 1))
    exact ⟨h,second 0 h⟩
  | succ n ih =>
    have hh := hard_properties (n+1)
    have hp := hard_properties n
    have h : Digits 3 (O (n+1)) (E (n+1)) := by
      apply Digits.step (by omega) hh.2.1.le
      · have hle := (Nat.div_lt_iff_lt_mul (by omega : 0 < E (n+1))).mpr
          (by rw [O_succ,E_succ]; omega : O (n+1) < 4 * E (n+1))
        omega
      · rw [O_mod_E]
        exact ih.2
    exact ⟨h,second (n+1) h⟩

lemma bits (m : ℕ) : 2^(m+1) ≤ E m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have ht := E_doubles (Nat.lt_succ_self m)
    exact (pow_succ' 2 (m+1)).le.trans ((Nat.mul_le_mul_left 2 ih).trans ht.le)

lemma cop (hm : 0 < m) : (E m).Coprime (O (m-1)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,E_succ,Nat.coprime_mul_right_add_left]
  exact (hard_properties m).2.2.2.2

lemma ordered (hm : 0 < m) : 0 < O (m-1) ∧ O (m-1) < E m := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,E_succ]
  have := hard_properties m
  omega

lemma from_row (hm : 0 < m) (h : Gets m 1 k) :
    Hierarchy.Reach remGate {E m,O (m-1)} ∅ 2 (k+1) 2 := by
  obtain ⟨i,hi,P,hp,he⟩ := h
  have h₀ : Trace remGate ∅ 2 {E m,O (m-1)} 0 {E m,O (m-1)} :=
    .start _ ((card_insert_le ..).trans (by simp))
  have hv : E m % O (m-1) = E (m-1) := by
    simpa [Nat.sub_add_cancel hm] using E_mod_O (m-1)
  have h₁ : Trace remGate ∅ 2 {E m,O (m-1)} 1 (row m 1) := by
    simp only [row,mul_one]
    exact h₀.step (by simp) (by simp)
      (show remGate (E m) (O (m-1)) (E (m-1)) from ⟨(ordered hm).1,hv⟩)
      (insert_subset (by simp) (singleton_subset_iff.mpr (by simp)))
      ((card_insert_le ..).trans (by simp))
  exact ⟨1+i,by omega,P,h₁.trans hp,he⟩

lemma through_two (hm : 0 < m) (h : Gets m 1 k) :
    FinalRead (E m) (O (m-1)) (k+2) ∧
    Can (E m) (O (m-1)) 2 (k+2) true ∧ Can (E m) (O (m-1)) 3 (k+2) false := by
  have hread : FinalRead (E m) (O (m-1)) (k+2) :=
    ⟨k+1,O (m-1),rfl,by simp,odd _,from_row hm h⟩
  exact ⟨hread,hread.both (cop hm)⟩

/-- One lossless branch is forced at every step until the last. -/
lemma exact_slow (hm : 0 < m) : Can (E m) (O (m-1)) 2 k false ↔ 2*m ≤ k := by
  rw [Can,(cop hm).gcd_eq_one,reload,ite_eq_right (by decide),no_reload (ordered hm).2]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.mul_succ]
  exact ⟨(hard_lower m).2 k,fun hk => (hard_upper m).2.mono k hk⟩

theorem bounded (hm : 0 < m) :
    let a := E m
    let b := O (m-1)
    0 < b ∧ b < a ∧ a.Coprime b ∧ 2^(m+1) ≤ a ∧ a ≤ 8^m ∧
      Digits 3 a b ∧
      (∀ k, Can a b 2 k false ↔ 2*m ≤ k) ∧
      (∀ k, 1 ∈ rounds k {a,b} → a ≤ 6^(2^k)) ∧
      FinalRead a b (6*Nat.log 3 m+4) ∧
      Can a b 2 (6*Nat.log 3 m+4) true ∧ Can a b 3 (6*Nat.log 3 m+4) false := by
  have hd : Digits 3 (E m) (O (m-1)) := by
    simpa [Nat.sub_add_cancel hm] using (digits (m-1)).2
  have hu : E m ≤ 8^m := by simpa [Nat.sub_add_cancel hm] using E_le_pow (m-1)
  refine ⟨(ordered hm).1,(ordered hm).2,cop hm,bits m,hu,hd,fun _ => exact_slow hm,?_,
    through_two hm (ternary Nat.one_pos hm _ (Nat.lt_pow_succ_log_self (by decide) _))⟩
  intro k h
  simpa using parallel_bound hd h Nat.one_pos

theorem power_three (p : ℕ) :
    FinalRead (E (3^p)) (O (3^p-1)) (2*p+2) ∧
    Can (E (3^p)) (O (3^p-1)) 2 (2*p+2) true ∧
    Can (E (3^p)) (O (3^p-1)) 3 (2*p+2) false :=
  through_two (by positivity) (powers p Nat.one_pos)

end ShortGCD.TwoSlots
