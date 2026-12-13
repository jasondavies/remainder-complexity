module

public import ShortGCD.Derivation

@[expose] public section

/-! # Restrictions on the last remainder for shifted primes

We work with the full store of a derivation. Any restrictions on access to
older values only reduce the possible choices.
-/

namespace ShortGCD.Shifted

variable {a b p q m x y n : ℕ} {T : Finset ℕ}

/-- All generated values other than the two inputs are bounded by their
first remainder. Copies and zeros are allowed. -/
theorem first_bound (hab : b < a) (hb : 0 < b)
    (h : Derives {a,b} n T) {z} (hz : z ∈ T) :
    z = a ∨ z = b ∨ z ≤ a % b := by
  induction h generalizing z with
  | refl => simp only [Finset.mem_insert, Finset.mem_singleton] at hz; tauto
  | @step U k u v _ hu hv hp ih =>
    rcases Finset.mem_insert.mp hz with rfl | hold
    · have h₁ := ih hu
      have h₂ := ih hv
      have h₃ := Nat.mod_lt u hp
      have h₄ := Nat.mod_le u v
      have h₅ := Nat.mod_lt a hb
      rcases h₁ with rfl | rfl | h₁
      · rcases h₂ with rfl | rfl | h₂
        · simp
        · exact Or.inr (Or.inr le_rfl)
        · omega
      · rcases h₂ with rfl | rfl | h₂
        · simp [Nat.mod_eq_of_lt hab]
        · simp
        · omega
      · omega
    · exact ih hold

/-- If the dividend is one above a multiple of a prime, divisors smaller
than that prime giving remainder one must divide the multiplier. -/
theorem small_divisor (hq : q.Prime) (hy : 0 < y) (hsmall : y < q)
    (he : (m*q+1) % y = 1) : y ∣ m := by
  have hd : y ∣ m*q := by
    have h : y ∣ m*q+1 - (m*q+1) % y := Nat.dvd_sub_mod _
    simpa [he] using h
  have hc : q.Coprime y :=
    hq.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hy h).not_gt hsmall)
  exact hc.symm.dvd_of_dvd_mul_right hd

theorem no_first_input (hp : p.Prime) (hb : 1 < b) (hbp : b < p)
    (h : Derives {p+1,b} n T) (hmem : y ∈ T) (hy : 0 < y) :
    (p+1) % y ≠ 1 := by
  intro he
  have hlt := Nat.mod_lt (p+1) hy
  have hd : y ∣ p := by
    have h' : y ∣ p+1 - (p+1) % y := Nat.dvd_sub_mod _
    simpa [he] using h'
  have hs := first_bound (by omega : b < p+1) (by omega) h hmem
  have hu := Nat.mod_lt (p+1) (show 0 < b by omega)
  rcases (Nat.dvd_prime hp).mp hd with h1 | h1 <;> omega

/-- On this family, ending with either input as dividend forces the
specific last operation b % 2. -/
theorem last_original (hp : p.Prime) (hq : q.Prime)
    (hlo : 2*q+1 < p) (hhi : p < 3*q)
    (h : Derives {p+1,2*q+1} n T) (hmem : y ∈ T) (hy : 0 < y)
    (hx : x = p+1 ∨ x = 2*q+1) (he : x % y = 1) :
    x = 2*q+1 ∧ y = 2 := by
  have hq2 := hq.two_le
  rcases hx with rfl | rfl
  · exact (no_first_input hp (by omega) hlo h hmem hy he).elim
  refine ⟨rfl, ?_⟩
  have hlt := Nat.mod_lt (2*q+1) hy
  have hr : (p+1) % (2*q+1) < q := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hs := first_bound (by omega : 2*q+1 < p+1) (by omega) h hmem
  have hsmall : y < q := by
    rcases hs with rfl | rfl | hs
    · rw [Nat.mod_eq_of_lt (by omega)] at he
      omega
    · simp at he
    · omega
  have hd := small_divisor hq hy hsmall he
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1 <;> omega

end ShortGCD.Shifted
