module

public import ShortGCD.Packed.Division
public import ShortGCD.Packed.Layers

@[expose] public section

/-! # Keeping the physical and normalized versions together -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {L : Menu} {S T : Finset Item} {x y w U i d e a : ℕ} {r : ℝ}

def signals (r : ℝ) (w : ℕ) : Finset Item := {raw w,word (r*w)}

structure Dual (M : Device) (L : Menu) (S : Finset Item) (d : ℕ) (r : ℝ) (w : ℕ) : Prop where
  bare : Circuit M L S d (raw w)
  scaled : Circuit M L S d (word (r*w))

def ratio (U x i : ℕ) := (U:ℝ)^i/x

structure Normal (U x w i : ℕ) : Prop where
  steps : i ≤ 1024
  low : 1 ≤ ratio U x i * w
  high : ratio U x i * w ≤ U

structure Room (M : Device) (U x : ℕ) : Prop where
  pos : 0 < x
  small : 2*(M.B:ℝ)^16*x ≤ M.Z
  large : (U:ℝ)*x ≤ M.Z

theorem ratio_pos (hu : 0 < U) (hx : 0 < x) (i : ℕ) : 0 < ratio U x i := by
  unfold ratio
  positivity

theorem Room.fits (h : Room M U x) (hu : 0 < U) (hy : y ≤ x) : (y:ℝ) ≤ M.Z :=
  (show (y:ℝ) ≤ x by exact_mod_cast hy).trans
    ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast hu : (1:ℝ) ≤ U)).trans h.large)

theorem Room.tiny (h : Room M U x) (hy : y ≤ x) : 2*(M.B:ℝ)^16*|(y:ℝ)| ≤ M.Z := by
  rw [Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hy) (by positivity)).trans h.small

theorem Room.times (h : Room M U x) (ha : a ≤ U) (hy : y ≤ x) :
    |(a:ℝ)*y| ≤ M.Z := by
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul (by exact_mod_cast ha) (by exact_mod_cast hy)
    (by positivity) (by positivity)).trans h.large

lemma signals_card (r : ℝ) (w : ℕ) : #(signals r w) ≤ 2 := cons_card (card_singleton _).le

namespace Dual

theorem depth (h : Dual M L S d r w) (he : d ≤ e) : Dual M L S e r w :=
  ⟨h.bare.depth he,h.scaled.depth he⟩

theorem mono (h : Dual M L S d r w) (hs : S ⊆ T) : Dual M L T d r w :=
  ⟨h.bare.mono hs,h.scaled.mono hs⟩

theorem get (h : signals r w ⊆ S) : Dual M L S d r w :=
  ⟨.mem (h (mem_insert_self ..)),.mem (h (mem_insert_of_mem (mem_singleton_self _)))⟩

theorem out (h : Dual M L S d r w) : ∀ z ∈ signals r w, Circuit M L S d z := by
  intro z hz
  simp only [signals,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact h.bare
  · exact h.scaled

theorem mul (h : Dual M L S d r y) (H : Arithmetic M L U)
    (g : Circuit M L S d (word a)) (hr : 0 ≤ r) (ha : a ≤ U)
    (hroom : Room M U x) (hy : y ≤ x) (hy' : r*y ≤ U) : Dual M L S (d+1) r (a*y) := by
  constructor
  · rw [Nat.cast_mul]
    exact g.mulR h.bare (hroom.tiny hy) (hroom.times ha hy)
  · rw [Nat.cast_mul,mul_left_comm]
    apply g.mulW h.scaled
    rw [abs_of_nonneg (by positivity)]
    have hu : (U:ℝ) ≤ M.B := by exact_mod_cast
      (by simpa using H.power_le (by decide : 1 ≤ 16) : U ≤ M.B)
    rw [sq]
    exact mul_le_mul ((show (a:ℝ) ≤ U by exact_mod_cast ha).trans hu) (hy'.trans hu)
      (by positivity) (by positivity)

theorem sub (h : Dual M L S d r x) (g : Dual M L S d r y)
    (hr : 0 ≤ r) (hy : y ≤ x) (hx : (x:ℝ) ≤ M.Z) (hx' : r*x ≤ (M.B:ℝ)^2) :
    Dual M L S (d+1) r (x-y) := by
  have hle : (y:ℝ) ≤ x := by exact_mod_cast hy
  constructor
  · rw [Nat.cast_sub hy]
    apply h.bare.subR g.bare
    rw [abs_of_nonneg (by linarith : 0 ≤ (x:ℝ)-y)]
    linarith
  · rw [Nat.cast_sub hy,mul_sub]
    apply h.scaled.subW g.scaled
    rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hle hr))]
    exact (sub_le_self _ (by positivity)).trans hx'


theorem diff_mul {v a b : ℕ} (H : Arithmetic M L U) (R : Room M U x)
    (hr : 0 ≤ r) (hv : Dual M L S d r v) (hw : Dual M L S d r w)
    (hv' : v ≤ w) (hw' : w ≤ x) (hs : r*w ≤ U)
    (ha : Circuit M L S d (word a)) (hb : Circuit M L S d (word b))
    (ha' : a ≤ U) (hb' : b ≤ U) :
    Dual M L S (d+2) r (Nat.dist (a*v) (b*w)) := by
  have he : r*v ≤ (U:ℝ) := (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hv' : (v:ℝ) ≤ w) hr).trans hs
  have h₁ := hv.mul H ha hr ha' R (hv'.trans hw') he
  have h₂ := hw.mul H hb hr hb' R hw' hs
  have top (i t : ℕ) (hi : i ≤ U) (ht : t ≤ x) (ht' : r*t ≤ U) :
      (↑(i*t:ℕ):ℝ) ≤ M.Z ∧ r*↑(i*t:ℕ) ≤ (M.B:ℝ)^2 := by
    rw [Nat.cast_mul,mul_left_comm r]
    have hu : (U:ℝ) ≤ M.B := by
      exact_mod_cast (by simpa using H.power_le (by decide : 1 ≤ 16) : U ≤ M.B)
    rw [sq]
    exact ⟨(le_abs_self _).trans (R.times hi ht),
      mul_le_mul ((show (i:ℝ) ≤ U by exact_mod_cast hi).trans hu) (ht'.trans hu)
        (by positivity) (by positivity)⟩
  rcases le_total (a*v) (b*w) with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    obtain ⟨hl,hu⟩ := top b w hb' hw' hs
    exact h₂.sub h₁ hr h hl hu
  · rw [Nat.dist_eq_sub_of_le_right h]
    obtain ⟨hl,hu⟩ := top a v ha' (hv'.trans hw') he
    exact h₁.sub h₂ hr h hl hu

end Dual

lemma ratio_succ (U x i : ℕ) : ratio U x (i+1) = U*ratio U x i := by
  rw [ratio,ratio,pow_succ',mul_div_assoc]

lemma ratio_mono (hu : 0 < U) (h : d ≤ e) (x : ℕ) : ratio U x d ≤ ratio U x e :=
  div_le_div_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hu) h) (by positivity)

theorem rescale (H : Arithmetic M L U) (hw : Dual M L S d (ratio U x i) w)
    (he : i ≤ e) (hs : ratio U x e * w ≤ U) :
    Dual M L S (d+(e-i)) (ratio U x e) w := by
  induction e, he using Nat.le_induction with
  | base => simpa using hw
  | succ e h ih =>
    have hle := mul_le_mul_of_nonneg_right (ratio_mono H.pos (Nat.le_succ e) x)
      (Nat.cast_nonneg (α:=ℝ) w)
    have hi := ih (hle.trans hs)
    rw [show d+(e+1-i) = d+(e-i)+1 by omega]
    refine ⟨hw.bare.depth (by omega),?_⟩
    rw [ratio_succ,mul_assoc] at hs ⊢
    have hn : 0 ≤ ratio U x e := by unfold ratio; positivity
    exact (Circuit.const H.digit).mulW hi.scaled (by
      rw [abs_of_nonneg (by positivity)]
      exact hs.trans (by exact_mod_cast ((by simpa using H.power_le (by decide : 1 ≤ 16) : U ≤ M.B).trans H.squared)))

set_option exponentiation.threshold 1024 in
theorem new_index (H : Arithmetic M L U) (hx : 0 < x)
    (hw : x ≤ M.B^64*w) (hi : i ≤ 1024) (hs : ratio U x i * w ≤ U) :
    ∃ e, i ≤ e ∧ Normal U x w e := by
  have h₀ : 1 ≤ ratio U x 1024 * w := by
    rw [ratio,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    rw [H.base,←pow_mul] at hw
    exact_mod_cast hw
  have hh : ∃ e : ℕ, i ≤ e ∧ 1 ≤ ratio U x e*w := ⟨1024,hi,h₀⟩
  obtain ⟨hl,hu⟩ := Nat.find_spec hh
  refine ⟨Nat.find hh,hl,Nat.find_min' hh ⟨hi,h₀⟩,hu,?_⟩
  rcases Nat.eq_or_lt_of_le hl with he|he
  · rwa [←he]
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find hh ≠ 0)
  have lt : ratio U x j*w < 1 := lt_of_not_ge fun hv =>
    Nat.find_min hh (by omega : j < Nat.find hh) ⟨by omega,hv⟩
  rw [hj,ratio_succ,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) lt.le

end ShortGCD.Packed
