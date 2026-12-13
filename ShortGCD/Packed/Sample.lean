module

public import ShortGCD.Packed.Gates
public import ShortGCD.Packed.Layers
public import ShortGCD.WordRenew

@[expose] public section

/-! # Reading a base-B digit from the sample words

A reciprocal and two local corrections suffice even if y/w
is rational. The cost is independent of the word size.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item FixedRegister.Pulses.Reader

namespace Reading

variable {M : Device} {A : Archive} {L : Menu} {S : Finset Item} {t w h : ℝ}
    {j : ℕ}

structure Ready (M : Device) : Prop where
  large : 2^128 ≤ M.B
  even : 2 ∣ M.B
  half : M.B/2 ∈ M.consts
  one : 1 ∈ M.consts

variable (G : Ready M)
include G

lemma Ready.pos : 0 < M.B := lt_of_lt_of_le (by decide) G.large
lemma Ready.size : 5 ≤ M.B := le_trans (by decide) G.large

lemma Ready.room : 5*M.B ≤ M.B^2 := by
  rw [sq]
  exact Nat.mul_le_mul_right _ G.size

lemma Ready.sq : M.B ≤ M.B^2 := by linarith [G.room]

theorem recover_digit (ht : 0 ≤ t)
    (hx : word (sample M.B t j) ∈ S) :
    Circuit M L S 4 (word (digit M.B t j)) := by
  obtain ⟨hl,hu⟩ := sample_bounds M.B ht j
  have hw : Circuit M L S 0 (word (sample M.B t j)) := .mem hx
  have hp := hw.reciprocal_floor G.pos G.one (by exact_mod_cast hl) (by exact_mod_cast hu)
  obtain ⟨h₁,h₂,h₃⟩ := reciprocal_bounds G.pos ht j
  let a := ⌊(M.B:ℝ)*window (place M.B t j)⌋₊
  let b := ⌊(M.B:ℝ)^2/sample M.B t j⌋₊
  have ha : Circuit M L S 3 (word a) := by
    rcases (show a ≤ b from h₁).eq_or_lt with hab|hab
    · rw [hab]
      exact hp.depth (by decide)
    have hle : b ≤ a+1 := h₂
    have hb : b ≤ M.B^2 := by
      have hh : a ≤ M.B := h₃
      linarith [G.room,G.size]
    rw [show a = b-1 by omega]
    exact hp.sub (.const G.one) (by omega) hb
  have hd := (digit_le M.B ht j).trans G.sq
  have hh : Circuit M L S 3 (word (M.B/2:ℕ)) := .const G.half
  rcases half_shift G.even ht j with heq|heq|heq
  · rw [← heq]
    exact ha.depth (by decide)
  · have eq : a-M.B/2 = digit M.B t j ∧ M.B/2 ≤ a := by
      change a = _ at heq
      omega
    exact eq.1 ▸ ha.sub hh eq.2 (h₃.trans G.sq)
  · rw [heq] at hd ⊢
    exact ha.add hh hd

variable (D : Tape M t w h)
include D

theorem valid : M.Valid (Reader.input M.B t w h) := by
  have hp := D.pos
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact fitting ((sample_bounds M.B D.frac j).2.trans G.room)
  · simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · simp only [Device.Fits,abs_of_pos hp,D.scale]
      exact le_mul_of_one_le_left hp.le (one_le_pow₀ (by exact_mod_cast G.pos))
    · simp only [Device.Fits,abs_of_nonneg D.center,D.room]

theorem capacity (hj : j ≤ 128) :
    (part M.B t j:ℝ)*w ≤ M.Z := by
  rw [D.scale]
  apply mul_le_mul_of_nonneg_right _ D.pos.le
  exact_mod_cast (part_le M.B D.frac j).trans (Nat.pow_le_pow_right G.pos hj)

theorem tiny : 2*(M.B:ℝ)^16*|w| ≤ M.Z := by
  rw [abs_of_pos D.pos,D.scale]
  have h₁ : (2:ℝ) ≤ M.B := by exact_mod_cast (le_trans (by decide : 2 ≤ 5) G.size)
  apply mul_le_mul_of_nonneg_right _ D.pos.le
  calc
    _ ≤ (M.B:ℝ)*M.B^16 := by gcongr
    _ = (M.B:ℝ)^17 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

theorem accumulate (hj : j ≤ 128) :
    Circuit M L (Reader.input M.B t w h) (5+2*j) (raw (part M.B t j*w)) := by
  have hw : Circuit M L (Reader.input M.B t w h) 4 (raw w) :=
    .mem (mem_union_right _ (mem_insert_self ..))
  have hp := D.pos
  have hz : 0 ≤ M.Z := D.center.trans D.room
  induction j with
  | zero =>
    rw [part_zero _ D.frac,Nat.cast_zero,zero_mul]
    simpa using hw.subR hw (by simpa using hz)
  | succ j ih =>
    have hc := capacity G D hj
    rw [recurrence _ D.frac,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc] at hc ⊢
    have h₁ : 0 ≤ (M.B:ℝ)*(part M.B t j*w) := by positivity
    have h₂ : 0 ≤ (digit M.B t j:ℝ)*w := by positivity
    have h₃ := ih (by omega)
    have h₄ := h₃.op h₃ (.timesB _) (show |(M.B:ℝ)*(part M.B t j*w)| ≤ M.Z by
      rw [abs_of_nonneg h₁]; linarith)
    have h₅ : Circuit M L (Reader.input M.B t w h) 4 (word (digit M.B t j)) :=
      recover_digit G D.frac (mem_union_left _ (mem_image_of_mem
        (fun i => word (sample M.B t i)) (mem_range.mpr (by omega))))
    have h₆ := h₅.mulR hw (tiny G D) (by rw [abs_of_nonneg h₂]; linarith)
    rw [show 5+2*(j+1) = 5+2*j+1+1 by omega]
    exact h₄.addR (h₆.depth (by omega)) (by rwa [abs_of_nonneg (by positivity)])

theorem decode :
    Circuit M L (Reader.input M.B t w h) 262 (raw (part M.B t 128*w-h)) := by
  have h₁ := capacity G D (le_refl 128)
  have hh := D.center
  have hw := D.pos
  apply (accumulate G D (le_refl 128)).subR (.mem (mem_union_right _
    (mem_insert_of_mem (mem_singleton_self _))))
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hh).trans h₁,
    (sub_le_self _ (by positivity)).trans D.room⟩

end Reading

end ShortGCD.Packed
