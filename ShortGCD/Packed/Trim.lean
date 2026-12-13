module

public import ShortGCD.Packed.Route

@[expose] public section

/-! # Recovering the gcd from a small multiple -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {S : Finset ℝ} {a b g n z : ℕ}

theorem mod_half (ha : 0 < a) (h : a ≤ b) : 2*(b%a) < b := by
  have h₁ := Nat.mod_lt b ha
  have h₂ := Nat.le_mul_of_pos_right a (Nat.div_pos h ha)
  have h₃ := Nat.mod_add_div b a
  omega

theorem binary_gcd (ha : (a:ℝ) ∈ S) (hb : (b:ℝ) ∈ S)
    (hga : g ∣ a) (hgb : g ∣ b) (hl : b ≤ 2^n*g) :
    Route S (2*n) {↑(a.gcd b)} := by
  induction n generalizing S a b with
  | zero =>
    rw [pow_zero,one_mul] at hl
    rcases Nat.eq_zero_or_pos b with rfl|hp
    · rw [Nat.gcd_zero_right]
      exact Route.drop (singleton_subset_iff.mpr ha)
    have he : b = g := le_antisymm hl (Nat.le_of_dvd hp hgb)
    subst b
    rw [Nat.gcd_eq_right hga]
    exact Route.drop (singleton_subset_iff.mpr hb)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos b with rfl|hp
    · rw [Nat.gcd_zero_right]
      exact (Route.drop (singleton_subset_iff.mpr ha)).cost (by omega)
    rcases Nat.eq_zero_or_pos (a%b) with he|hq
    · rw [Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero he)]
      exact (Route.drop (singleton_subset_iff.mpr hb)).cost (by omega)
    have hgd := (Nat.dvd_mod_iff hgb).mpr hga
    have hge := (Nat.dvd_mod_iff hgd).mpr hgb
    have hl' : b%(a%b) ≤ 2^n*g := by
      rw [pow_succ',mul_assoc] at hl
      have h := mod_half hq (Nat.mod_lt _ hp).le
      omega
    have h₁ := Route.cast_rem ha hb hp
    have h₂ := Route.cast_rem (mem_insert_of_mem hb)
      (mem_insert_self _ _) hq
    have h₃ := ih (mem_insert_of_mem (mem_insert_self _ S)) (mem_insert_self ..) hgd hge hl'
    rw [Nat.gcd_comm (a%b),←Nat.gcd_rec,←Nat.gcd_rec,
      Nat.gcd_comm b a] at h₃
    exact ((h₁.trans h₂).trans h₃).cost (by omega)

theorem recover_gcd (ha : (a:ℝ) ∈ S) (hb : (b:ℝ) ∈ S) (hz : (z:ℝ) ∈ S)
    (hp : 0 < z) (hd : a.gcd b ∣ z) (hl : z ≤ 2^n*a.gcd b) :
    Route S (4*n) {↑(a.gcd b)} := by
  have h₁ := (binary_gcd ha hz (Nat.gcd_dvd_left ..) hd hl).retain_all
  have hk := Nat.dvd_gcd (Nat.gcd_dvd_left a b) hd
  have h₂ := binary_gcd (mem_union_right ({↑(a.gcd z)} : Finset ℝ) hb)
    (mem_union_left _ (mem_singleton_self _)) (Nat.gcd_dvd_right ..) hk
    ((Nat.gcd_le_right a hp).trans hl)
  rw [←Nat.gcd_assoc,Nat.gcd_comm b a,Nat.gcd_eq_left hd] at h₂
  exact (h₁.trans h₂).cost (by omega)

end ShortGCD.Packed
