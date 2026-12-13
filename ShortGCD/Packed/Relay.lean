module

public import ShortGCD.WordRelay

@[expose] public section

/-! # Attaching the new remainder to the next main clock -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item FixedRegister.Pulses.Reader

variable {B c w : ℕ} {Z h : ℝ}

theorem relay_eq (hc : 0 < c) (hw : 0 < w) (hz : Z = (B:ℝ)^128*w)
    (hb : 2 ≤ B) (he : 2 ∣ B) :
    bar Z c = (c%w:ℕ) + (part B (c/Z) 128:ℝ)*w := by
  have hp : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hz' : 0 < Z := by rw [hz]; positivity
  let u := (c:ℝ)/Z
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨a,q,_,ha⟩ := choose_shift u
  have hd : 2 ∣ B^128 := he.trans (dvd_pow_self _ (by decide))
  have hm : (2:ℝ)*↑(B^128/2:ℕ) = (B:ℝ)^128 := by exact_mod_cast Nat.mul_div_cancel' hd
  have hu' : (B:ℝ)^128*u = (c:ℝ)/w := by unfold u; rw [hz]; field_simp
  have heq : place B (window u) 128 + ↑(B^128*q:ℕ) =
      (c:ℝ)/w + ↑(B^128/2*a:ℕ) := by
    unfold place
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    linear_combination -(B:ℝ)^128*ha - (a:ℝ)/2*hm + hu'
  have hv := congrArg (fun t => ⌊t⌋₊) heq
  simp only [Nat.floor_add_natCast (place_nonneg B (window_pos hu.le).le 128),
    Nat.floor_add_natCast (by positivity : 0 ≤ (c:ℝ)/w), Nat.floor_div_eq_div] at hv
  have hv' : (part B u 128:ℝ) + ↑(B^128*q:ℕ) =
      ↑(c/w:ℕ) + ↑(B^128/2*a:ℕ) := by
    unfold part
    exact_mod_cast hv
  have hh : (c:ℝ) = ↑(c%w:ℕ) + ↑(c/w:ℕ)*w := by
    exact_mod_cast (Nat.mod_add_div' c w).symm
  have hdiv := div_mul_cancel₀ (c:ℝ) hw'.ne'
  have hf : bar Z c = place B (window u) 128*w := by
    change window u*Z = _
    rw [hz,place]
    ring
  change bar Z c = (c%w:ℕ) + (part B u 128:ℝ)*w
  rw [hf]
  linarith [congrArg (· * (w:ℝ)) heq, congrArg (· * (w:ℝ)) hv']

theorem relay_rem (hc : 0 < c) (hw : 0 < w) (hz : Z = (B:ℝ)^128*w)
    (hb : 2 ≤ B) (he : 2 ∣ B) (hh : 0 < h) (hs : 64*h ≤ Z) :
    h+(c%w:ℕ) = bar Z c-net B Z c w h ∧ h+(c%w:ℕ) < net B Z c w h := by
  have hp : (2:ℝ) ≤ B := by exact_mod_cast hb
  have hw' : 64*(w:ℝ) ≤ Z := by
    have hl : (64:ℝ) ≤ (B:ℝ)^128 := by
      calc
        _ ≤ (B:ℝ)^6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp _)
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
    rw [hz]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  have hz' : 0 < Z := by linarith
  have hi : (↑(c%w:ℕ):ℝ) < w := by exact_mod_cast Nat.mod_lt c hw
  have hbar : Z/4 ≤ bar Z c := by
    unfold bar
    linarith [mul_le_mul_of_nonneg_right (inner (by positivity : 0 ≤ (c:ℝ)/Z)).1 hz'.le]
  have hn := relay_eq hc hw hz hb he
  unfold net
  constructor <;> linarith

end ShortGCD.Packed
