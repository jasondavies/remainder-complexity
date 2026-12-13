module

public import ShortGCD.Packed.Dual
public import ShortGCD.Packed.Extract

@[expose] public section

/-! # Remainders with a normalized divider

The quotient itself can be too large to fit a word. Its product
with the divisor is accumulated as a raw displacement.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {L : Menu} {U x c w i d n q : ℕ} {S : Finset Item} {t : ℝ}

structure Column (M : Device) (L : Menu) (S : Finset Item)
    (d U x c w i n q : ℕ) (t : ℝ) : Prop where
  total : ratio U x n * c = q*(ratio U x i*w) + t
  pos : 0 ≤ t
  rawValue : Circuit M L S d (raw ((q:ℝ)*w))
  wordValue : Circuit M L S d (word t)

theorem Column.bound (h : Column M L S d U x c w i n q t) (hu : 0 < U) (hx : 0 < x)
    (hn : n ≤ i) : (q:ℝ)*w ≤ c := by
  apply le_of_mul_le_mul_left _ (ratio_pos hu hx i)
  linarith [h.total,h.pos,mul_le_mul_of_nonneg_right (ratio_mono hu hn x)
    (Nat.cast_nonneg (α:=ℝ) c)]

structure Division (M : Device) (L : Menu) (S : Finset Item) (d U x c w i : ℕ) : Prop where
  ops : Arithmetic M L U
  room : Room M U x
  input : Dual M L S d (ratio U x 0) c
  divisor : Dual M L S d (ratio U x i) w
  scale : Normal U x w i
  floor : c ≤ x
  size : w ≤ x

namespace Division

variable (H : Division M L S d U x c w i)
include H

lemma room2 : (U:ℝ)^2 ≤ (M.B:ℝ)^2 := by
  exact_mod_cast (H.ops.power_le (by decide : 2 ≤ 16)).trans H.ops.squared

lemma room3 : (U:ℝ)^2 ≤ (U:ℝ)^3 := pow_le_pow_right₀ H.ops.le (by decide)

lemma digit {e : ℕ} (hn : n ≤ i) (hd : d ≤ e)
    (h : Column M L S e U x c w i n q t) (ht : t ≤ (U:ℝ)^2) :
    ∃ a r, Column M L S (e+13) U x c w i n a r ∧ r < ratio U x i*w := by
  let z := ratio U x i*w
  have hz : 1 ≤ z := H.scale.low
  have hz' : 0 < z := by linarith
  have hu : z ≤ U := H.scale.high
  let b := ⌊t/z⌋₊
  let r := t-b*z
  have hb : (b:ℝ)*z ≤ t := (le_div_iff₀ hz').mp (Nat.floor_le (div_nonneg h.pos hz'.le))
  have hr : 0 ≤ r := sub_nonneg.mpr hb
  have hr' : r < z := by
    have he : t < ((b:ℝ)+1)*z := (div_lt_iff₀ hz').mp (Nat.lt_floor_add_one _)
    unfold r
    linarith
  have he : ratio U x n*c = ((q+b:ℕ):ℝ)*z + r := by
    rw [h.total, Nat.cast_add, add_mul]
    unfold r z
    ring
  have ha : ((q+b:ℕ):ℝ)*w ≤ c := by
    apply le_of_mul_le_mul_left _ (ratio_pos H.ops.pos H.room.pos i)
    unfold z at he
    linarith [mul_le_mul_of_nonneg_right (ratio_mono H.ops.pos hn x)
      (Nat.cast_nonneg (α:=ℝ) c)]
  have ha' := ha.trans (H.room.fits H.ops.pos H.floor)
  have hm : (b:ℝ)*w ≤ M.Z := by
    rw [Nat.cast_add,add_mul] at ha'
    linarith [show (0:ℝ) ≤ q*w by positivity]
  have hc := H.divisor.depth hd
  have hb' := H.ops.divide h.wordValue hc.scaled h.pos (ht.trans H.room3) hz
    (hu.trans (by exact_mod_cast H.ops.cube))
  have h₁ := hb'.mulR (hc.bare.depth (by omega)) (H.room.tiny H.size)
    (by rw [abs_of_nonneg (by positivity)]; exact hm)
  have h₂ := hb'.mulW (hc.scaled.depth (by omega))
    (by rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg b) hz'.le)]
        exact hb.trans (ht.trans H.room2))
  refine ⟨q+b,r,⟨he,hr,?_,?_⟩,hr'⟩
  · rw [Nat.cast_add,add_mul] at ha' ⊢
    exact (h.rawValue.depth (by omega)).addR h₁ (by
      rw [abs_of_nonneg (by positivity)]; exact ha')
  · exact (h.wordValue.depth (by omega)).subW h₂ (by
      rw [abs_of_nonneg hr]
      exact hr'.le.trans (hu.trans (by exact_mod_cast H.ops.word_bound)))

theorem iterate (hn : n ≤ i) :
    ∃ q t, Column M L S (d+14*(n+1)) U x c w i n q t ∧ t < ratio U x i*w := by
  induction n with
  | zero =>
    have hc : ratio U x 0 * c ≤ 1 := by
      rw [ratio,pow_zero,div_mul_eq_mul_div,one_mul]
      exact (div_le_one (by exact_mod_cast H.room.pos)).mpr (by exact_mod_cast H.floor)
    have he : Column M L S (d+1) U x c w i 0 0 (ratio U x 0*c) := by
      refine ⟨by simp, mul_nonneg (ratio_pos H.ops.pos H.room.pos 0).le (by positivity),?_,
        H.input.scaled.depth (by omega)⟩
      have hz := (Nat.cast_nonneg (α:=ℝ) c).trans (H.room.fits H.ops.pos H.floor)
      simpa using H.input.bare.subR H.input.bare (by simpa)
    rw [show d+14*(0+1) = d+1+13 by omega]
    exact H.digit hn (by omega) he (hc.trans (one_le_pow₀ H.ops.le))
  | succ n ih =>
    obtain ⟨q,t,h,ht⟩ := ih (by omega)
    have hc := h.bound H.ops.pos H.room.pos (by omega)
    have h₁ : 2*(M.B:ℝ)^16*|(q:ℝ)*w| ≤ M.Z := by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hc.trans (by exact_mod_cast H.floor : (c:ℝ) ≤ x))
        (by positivity)).trans H.room.small
    have h₂ : |(U:ℝ)*(q*w)| ≤ M.Z := by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hc.trans (by exact_mod_cast H.floor : (c:ℝ) ≤ x))
        (by positivity)).trans H.room.large
    have h₃ : (U:ℝ)*t ≤ (U:ℝ)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (ht.le.trans H.scale.high) (by positivity)
    have h₄ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) U) h.pos
    have he : Column M L S (d+14*(n+1)+1) U x c w i (n+1) (U*q) (U*t) := by
      refine ⟨?_,h₄,?_,?_⟩
      · rw [ratio_succ,mul_assoc, h.total,Nat.cast_mul]
        ring
      · rw [Nat.cast_mul,mul_assoc]
        exact (Circuit.const H.ops.digit).mulR h.rawValue h₁ h₂
      · exact (Circuit.const H.ops.digit).mulW h.wordValue
          (by rw [abs_of_nonneg h₄]; exact h₃.trans H.room2)
    rw [show d+14*(n+1+1) = d+14*(n+1)+1+13 by omega]
    exact H.digit hn (by omega) he h₃

theorem remainder : Dual M L S (d+15000) (ratio U x i) (c%w) := by
  obtain ⟨q,t,h,ht⟩ := H.iterate (le_refl i)
  let r := ratio U x i
  have hr : 0 < r := ratio_pos H.ops.pos H.room.pos _
  have he : r*c = q*(r*w)+t := h.total
  have hl : q*w ≤ c := by exact_mod_cast h.bound H.ops.pos H.room.pos le_rfl
  have hu : c < (q+1)*w := by
    have hlt : (c:ℝ) < ((q:ℝ)+1)*w := by
      apply lt_of_mul_lt_mul_left _ hr.le
      change t < r*w at ht
      linarith
    exact_mod_cast hlt
  have hq := Nat.div_eq_of_lt_le hl hu
  have hd : d+14*(i+1)+1 ≤ d+15000 := by have := H.scale.steps; omega
  apply Dual.depth (e:=d+15000) _ hd
  rw [Nat.mod_eq_sub_div_mul,hq]
  constructor
  · rw [Nat.cast_sub hl,Nat.cast_mul]
    apply (H.input.bare.depth (by omega)).subR h.rawValue
    have hv : (q:ℝ)*w ≤ c := by exact_mod_cast hl
    rw [abs_of_nonneg (by linarith : 0 ≤ (c:ℝ)-q*w)]
    exact (sub_le_self _ (by positivity)).trans (H.room.fits H.ops.pos H.floor)
  · have hv : ratio U x i*↑(c-q*w:ℕ) = t := by
      rw [Nat.cast_sub hl, Nat.cast_mul]
      change r*_ = t
      linarith
    rw [hv]
    exact h.wordValue.depth (by omega)

end Division

end ShortGCD.Packed
