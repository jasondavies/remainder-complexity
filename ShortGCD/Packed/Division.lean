module

public import ShortGCD.Packed.Normalize

@[expose] public section

/-! # Exact division in bounded depth

We truncate twice by B. The first loss is damped by the second
division. Together with the reciprocal error it changes the integer
answer by at most one. A derivation may choose either correction.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {L : Menu} {S : Finset Item} {U d a b : ℕ} {x y : ℝ}

/-- Error bound for the two truncations. -/
lemma two_floors {t u z B : ℝ} (hb : 0 < B) (ht : 0 ≤ t) (ht' : 2*t ≤ B)
    (hu : 0 ≤ u) (hu' : u ≤ B) (hz : 0 ≤ z) :
    let q := ⌊z⌋₊
    let r := ⌊u*q/B⌋₊
    let n := ⌊t*r/B⌋₊
    n ≤ ⌊t*(u*z/B)/B⌋₊ ∧ ⌊t*(u*z/B)/B⌋₊ ≤ n+1 := by
  let q := ⌊z⌋₊
  let r := ⌊u*q/B⌋₊
  let n := ⌊t*r/B⌋₊
  have h₁ : (q:ℝ) ≤ z := Nat.floor_le hz
  have h₂ : z < (q:ℝ)+1 := Nat.lt_floor_add_one z
  have h₃ : (r:ℝ) ≤ u*z/B := (Nat.floor_le (by positivity : 0 ≤ u*q/B)).trans (by gcongr)
  have h₄ : u*z/B < (r:ℝ)+2 := by
    have hh : u*z/B ≤ u*q/B+1 := by
      rw [← div_self hb.ne', ← add_div, div_le_div_iff_of_pos_right hb]
      linarith [mul_le_mul_of_nonneg_left h₂.le hu]
    exact hh.trans_lt (by linarith [show u*q/B < (r:ℝ)+1 from Nat.lt_floor_add_one _])
  have h₅ : t*(u*z/B)/B < (n:ℝ)+1+1 := by
    have hh : t*(u*z/B)/B ≤ t*r/B+1 := by
      have hv := mul_le_mul_of_nonneg_left h₄.le ht
      rw [← div_self hb.ne' , ← add_div,div_le_div_iff_of_pos_right hb]
      linarith
    exact hh.trans_lt (by linarith [show t*r/B < (n:ℝ)+1 from Nat.lt_floor_add_one _])
  refine ⟨Nat.floor_mono (by gcongr),?_⟩
  exact Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr (by push_cast; exact h₅))

namespace Arithmetic

variable (H : Arithmetic M L U)
include H

lemma quotient (hx : 0 ≤ x) (ht : x ≤ (U:ℝ)^3)
    (hy : 1 ≤ y) (ha : 0 < a) (ha' : a ≤ U^12) :
    let z := (M.B:ℝ)^2 / (U^4*(a*y))
    let q := ⌊z⌋₊
    let r := ⌊(q:ℝ) * (a*x) / M.B⌋₊
    let n := ⌊(↑(U^4:ℕ):ℝ)*r/M.B⌋₊
    n ≤ ⌊x/y⌋₊ ∧ ⌊x/y⌋₊ ≤ n+1 := by
  let z := (M.B:ℝ)^2 / (U^4*(a*y))
  have hp : (0:ℝ) < M.B := by exact_mod_cast H.base_pos
  have hu : (0:ℝ) < U := by linarith [H.two]
  have hy' : 0 < y := by linarith
  have hz : 0 ≤ z := by unfold z; positivity
  have h₁ : 2*(U:ℝ)^4 ≤ M.B := by
    apply le_trans (mul_le_mul_of_nonneg_right H.two (by positivity))
    rw [←pow_succ']
    exact_mod_cast H.power_le (by decide : 5 ≤ 16)
  have h₂ : (a:ℝ)*x ≤ M.B := by
    apply (mul_le_mul (by exact_mod_cast ha' : (a:ℝ) ≤ U^12) ht hx (by positivity)).trans
    rw [←pow_add]
    exact_mod_cast H.power_le (by decide : 15 ≤ 16)
  have hh := two_floors hp (by positivity) h₁ (by positivity) h₂ hz
  have he : (U:ℝ)^4*(a*x*z/M.B)/M.B = x/y := by
    unfold z
    field_simp
  dsimp only at hh ⊢
  rw [he,mul_comm ((a:ℝ)*x)] at hh
  rw [Nat.cast_pow]
  exact hh

theorem divide (hx : Circuit M L S d (word x)) (hy : Circuit M L S d (word y))
    (hx₀ : 0 ≤ x) (hx' : x ≤ (U:ℝ)^3) (hy₀ : 1 ≤ y) (hy' : y ≤ (U:ℝ)^3) :
    Circuit M L S (d+11) (word ⌊x/y⌋₊) := by
  obtain ⟨a,ha,ha',hl,hu,h⟩ := H.normalize hy₀ hy' S
  have hb : (0:ℝ) < M.B := by exact_mod_cast H.base_pos
  have hb' : (M.B:ℝ) ≤ (M.B:ℝ)^2 := by exact_mod_cast H.squared
  have h₁ : (5:ℝ) ≤ M.B := by
    exact_mod_cast (le_trans ((by decide : 5 ≤ 256).trans H.large)
      (by simpa using H.power_le (by decide : 1 ≤ 16)))
  have h₂ : 0 ≤ y := by linarith
  have small (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ (U:ℝ)^3) : (a:ℝ)*t ≤ M.B := by
    apply (mul_le_mul (by exact_mod_cast ha' : (a:ℝ) ≤ U^12) ht' ht (by positivity)).trans
    rw [←pow_add]
    exact_mod_cast H.power_le (by decide : 15 ≤ 16)
  have hxa := small x hx₀ hx'
  have hya := small y h₂ hy'
  have h₃ := h.depth (Nat.le_add_left 2 d)
  have h₄ := h₃.mulW (hy.depth (by omega)) (by rw [abs_of_nonneg (by positivity)]; exact hya.trans hb')
  have h₅ := (Circuit.const H.shift).mulW h₄ (by
    rw [abs_of_nonneg (by positivity),Nat.cast_pow]
    exact hu.trans (by nlinarith))
  rw [Nat.cast_pow] at h₅
  have h₆ := h₅.reciprocal_floor H.base_pos H.one hl hu
  let q := ⌊(M.B:ℝ)^2 / (U^4*(a*y))⌋₊
  have hq : (q:ℝ) ≤ M.B := by
    apply le_trans (Nat.floor_le (by positivity))
    rw [div_le_iff₀ (by linarith),sq]
    exact mul_le_mul_of_nonneg_left hl hb.le
  have hv : (q:ℝ)*(a*x) ≤ (M.B:ℝ)^2 :=
    (mul_le_mul hq hxa (by positivity) hb.le).trans_eq (sq _).symm
  have hw := h₃.mulW (hx.depth (by omega)) (by
    rw [abs_of_nonneg (by positivity)]; exact hxa.trans hb')
  have hp := h₆.mulW (hw.depth (by omega)) (by rw [abs_of_nonneg (by positivity)]; exact hv)
  have hr := hp.floorB (by positivity) hv H.base_pos
  let r := ⌊(q:ℝ)*(a*x)/M.B⌋₊
  have hr' : (r:ℝ) ≤ M.B := by
    apply le_trans (Nat.floor_le (by positivity))
    rwa [div_le_iff₀ hb,← sq]
  have hv' : (↑(U^4:ℕ):ℝ)*r ≤ (M.B:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast H.power_le (by decide : 4 ≤ 16)) hr'
      (by positivity) hb.le
  have ha'' := (Circuit.const H.shift).mulW hr
    (by rw [abs_of_nonneg (by positivity)]; exact hv')
  have ans := ha''.floorB (by positivity) hv' H.base_pos
  obtain ⟨hlo,hhi⟩ := H.quotient hx₀ hx' hy₀ ha ha'
  rcases Nat.eq_or_lt_of_le hlo with he|he
  · rw [← he]; exact ans.depth (by omega)
  · have he' := Nat.le_antisymm hhi he
    have ht : ⌊x/y⌋₊ ≤ M.B^2 := by
      apply Nat.floor_le_of_le
      apply (div_le_self hx₀ hy₀).trans
      exact hx'.trans (by exact_mod_cast (H.power_le (by decide : 3 ≤ 16)).trans H.squared)
    rw [he'] at ht ⊢
    exact ans.add (.const H.one) ht

theorem nat_divide (ha : Circuit M L S d (word a)) (hb : Circuit M L S d (word b))
    (ha' : a ≤ U^3) (hb₀ : 0 < b) (hb' : b ≤ U^3) :
    Circuit M L S (d+11) (word ↑(a/b:ℕ)) := by
  have h := H.divide ha hb (by positivity) (by exact_mod_cast ha')
    (by exact_mod_cast hb₀) (by exact_mod_cast hb')
  simpa only [Nat.floor_div_eq_div] using h

theorem nat_mod (ha : Circuit M L S d (word a)) (hb : Circuit M L S d (word b))
    (ha' : a ≤ U^3) (hb₀ : 0 < b) (hb' : b ≤ U^3) :
    Circuit M L S (d+13) (word ↑(a%b:ℕ)) := by
  have h := H.nat_divide ha hb ha' hb₀ hb'
  have hl : a ≤ M.B^2 := ha'.trans ((H.power_le (by decide : 3 ≤ 16)).trans H.squared)
  have hu : a/b*b ≤ a := Nat.div_mul_le_self _ _
  rw [Nat.mod_eq_sub_div_mul]
  exact (ha.depth (by omega)).sub (h.mul (hb.depth (by omega)) (hu.trans hl)) hu hl

end Arithmetic

end ShortGCD.Packed
