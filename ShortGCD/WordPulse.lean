module

public import ShortGCD.WordCalc

@[expose] public section

/-! # Physical representation and ordinary word operations

At a single time we have a grid with spacing E and the following grid
with spacing J. One raw value occupies one register. A word occupies
at most two, using the same center but two different scales.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item

def code (B : ℕ) (E J : ℝ) : Item → Finset ℝ
  | raw z => {base E+z}
  | word u => {base E+u*unit B E,base E+u*unit B J}

def regular (B : ℕ) : Finset ℕ :=
  {0,B,B^8,B^15,B^15+1,B^16,B^16+1,Nat.fib 63,Nat.fib 64,Nat.fib 65}

structure Frame (M : Device) (S : Finset ℝ) (E J : ℝ) (F : Finset ℕ) : Prop where
  clean : Clean S E F
  reg : regular M.B ⊆ F
  large : (2:ℝ)^128 ≤ M.B
  posZ : 0 < M.Z
  room : 2^100*M.Z ≤ E
  posJ : 0 < J
  step : J ≤ E
  one : code M.B E J (word 1) ⊆ S

variable {M : Device} {S : Finset ℝ} {E J K u x z : ℝ} {F : Finset ℕ} {B n j : ℕ}

theorem code_raw : code B E J (raw x) ⊆ S ↔ base E+x ∈ S := by simp [code]

theorem code_word : code B E J (word u) ⊆ S ↔
    ∀ K, K = E ∨ K = J → base E+u*unit B K ∈ S := by
  constructor
  · rintro h K (rfl|rfl) <;> apply h <;> simp [code]
  · intro h a ha
    simp only [code,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> apply h <;> simp

theorem code_size (z : Item) : #(code B E J z) ≤ 2 := by
  cases z with
  | raw x => simp [code]
  | word u => exact (card_insert_le ..).trans (by simp)

theorem unit_pos (hb : 0 < B) (he : 0 < E) : 0 < unit B E := by
  unfold unit mark
  positivity

namespace Frame

variable (H : Frame M S E J F)
include H

theorem two : (2:ℝ) ≤ M.B := le_trans (by norm_num) H.large

theorem one_le : (1:ℝ) ≤ M.B := by linarith [H.two]

theorem pos : (0:ℝ) < M.B := by linarith [H.two]

theorem nat_pos : 0 < M.B := by exact_mod_cast H.pos

theorem raw_size (hx : |x| ≤ M.Z) : |x| ≤ E := by
  linarith [H.posZ,H.room]

theorem lane (hK : K = E ∨ K = J) : 0 < K ∧ K ≤ E := by
  rcases hK with rfl|rfl
  · exact ⟨H.clean.pos,le_rfl⟩
  · exact ⟨H.posJ,H.step⟩

theorem unit_mem (hK : K = E ∨ K = J) : base E+unit M.B K ∈ S := by
  simpa using code_word.mp H.one K hK

theorem tiny (hK : K = E ∨ K = J) (hu : |u| ≤ (M.B:ℝ)^2) :
    (M.B:ℝ)^20 * |u*unit M.B K| ≤ E := by
  obtain ⟨hp,he⟩ := H.lane hK
  rw [abs_mul,abs_of_pos (unit_pos H.nat_pos hp)]
  have hb := H.pos
  apply le_of_mul_le_mul_right _ (show 0 < (M.B:ℝ)^24 by positivity)
  rw [mul_assoc,mul_assoc,show unit M.B K*(M.B:ℝ)^24 = 65536*K by
    unfold unit mark
    rw [div_mul_cancel₀ _ (by positivity)]
    norm_num]
  have h₂ : (65536:ℝ) ≤ (M.B:ℝ)^2 := by nlinarith [H.large]
  calc
    _ ≤ (M.B:ℝ)^20*((M.B:ℝ)^2*((M.B:ℝ)^2*E)) := by gcongr
    _ = _ := by ring


theorem amp_size {a : ℝ} (hK : K = E ∨ K = J) (hu : |u| ≤ (M.B:ℝ)^2)
    (ha : a ≤ (M.B:ℝ)^20) : a * |u*unit M.B K| ≤ E :=
  (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (H.tiny hK hu)

theorem word_size (hK : K = E ∨ K = J) (hu : |u| ≤ (M.B:ℝ)^2) :
    |u*unit M.B K| ≤ E := by
  simpa using H.amp_size hK hu (one_le_pow₀ H.one_le)

theorem probe_size (hK : K = E ∨ K = J) (hu : |u| ≤ (M.B:ℝ)^2) :
    2*(M.B:ℝ)^16 * |u*unit M.B K| ≤ E := by
  apply H.amp_size hK hu
  calc
    _ ≤ (M.B:ℝ)*(M.B:ℝ)^16 := by gcongr; exact H.two
    _ = (M.B:ℝ)^17 := by ring
    _ ≤ _ := pow_le_pow_right₀ H.one_le (by decide)

theorem unit_size (hK : K = E ∨ K = J) :
    |unit M.B K| ≤ E ∧ 2*(M.B:ℝ)^16 * |unit M.B K| ≤ E := by
  have h : |(1:ℝ)| ≤ (M.B:ℝ)^2 := by simpa using one_le_pow₀ (n:=2) H.one_le
  simpa using And.intro (H.word_size hK h) (H.probe_size hK h)

theorem scale_down (n : ℕ) (hn : n ≤ 16) : (M.B:ℝ)^n ≤ (M.B:ℝ)^16 :=
  pow_le_pow_right₀ H.one_le hn

theorem div_small (hu : u ≤ (M.B:ℝ)^2) (hu' : 0 ≤ u) :
    16*(u+2)^2 ≤ (M.B:ℝ)^16 := by
  have hh : u+2 ≤ (M.B:ℝ)^3 := by
    rw [pow_succ]
    nlinarith [H.two,mul_le_mul_of_nonneg_left H.two (sq_nonneg (M.B:ℝ))]
  calc
    _ ≤ (M.B:ℝ)*((M.B:ℝ)^3)^2 := by gcongr; linarith [H.large]
    _ = (M.B:ℝ)^7 := by ring
    _ ≤ _ := H.scale_down _ (by decide)

theorem divisor (hu : |u| ≤ (M.B:ℝ)^2) (hx : code M.B E J (word u) ⊆ S)
    (hz : base E+z ∈ S) (hz' : |z| ≤ E) :
    let δ := ((M.B^8:ℕ):ℝ)*(u*unit M.B E)
    Calc S 2 (mark E 65536-δ) ∧ Calc S 4 (mark E 65536-δ+z) := by
  let δ := ((M.B^8:ℕ):ℝ)*(u*unit M.B E)
  have hm : M.B^8 ∈ F := H.reg (by simp [regular])
  have hu' := H.word_size (.inl rfl) hu
  have hi := code_word.mp hx E (.inl rfl)
  have hδ : |δ| ≤ E := by
    unfold δ
    rw [abs_mul,Nat.abs_cast,Nat.cast_pow]
    exact H.amp_size (.inl rfl) hu (pow_le_pow_right₀ H.one_le (by decide))
  have hA (a : ℕ) (ha : 3 ≤ a) (ha' : a ≤ 1048576) :
      Calc S 2 (mark E a - δ) := by
    exact H.clean.amplify hm ha ha'
      (H.clean.move (.get hi) hu' le_rfl (by omega) (by omega)) hu' hδ
  refine ⟨hA _ (by decide) (by decide),?_⟩
  have h₁ := hA 196608 (by decide) (by decide)
  have h₂ := H.clean.flip (b:=131072) (.get hz) hz' le_rfl (by decide) (by decide)
  have he := H.clean.pos
  have hl := abs_le.mp hδ
  have ht := abs_le.mp hz'
  change Calc S 4 (mark E 65536-δ+z)
  refine h₁.diff h₂ ?_ ?_ ?_ <;> norm_num [mark] <;> linarith


theorem probe_bound {L : ℕ} (hl : (L:ℝ) ≤ (M.B:ℝ)^16) (hu : u ≤ (M.B:ℝ)^2)
    (ht : 2*(M.B:ℝ)^16 * |z| ≤ E) : ((L:ℝ)+u+2)*|z| ≤ E := by
  have hb := H.two
  have hu' : u+2 ≤ (M.B:ℝ)^16 := by
    have h₃ := H.scale_down 3 (by decide)
    rw [pow_succ] at h₃
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (M.B:ℝ))]
  exact (mul_le_mul_of_nonneg_right (by linarith : (L:ℝ)+u+2 ≤ 2*(M.B:ℝ)^16)
    (abs_nonneg z)).trans ht

/-- Read the floor, possibly after dividing by B, as a multiple of any
sufficiently small displacement. -/
theorem read {s : ℕ} (hx : code M.B E J (word u) ⊆ S)
    (hu : |u| ≤ (M.B:ℝ)^2) (hu' : 0 ≤ u) (hs : s = 1 ∨ s = M.B)
    (hz : base E+z ∈ S) (hz' : |z| ≤ E) (ht : 2*(M.B:ℝ)^16 * |z| ≤ E) :
    Calc S 12 (mark E 32 + ↑⌊u/s⌋₊*z) := by
  obtain ⟨L,hL,hL',hLs⟩ : ∃ L : ℕ, L ∈ F ∧ L+1 ∈ F ∧ L*s = M.B^16 := by
    rcases hs with rfl|rfl
    · exact ⟨M.B^16,H.reg (by simp [regular]),H.reg (by simp [regular]),by simp⟩
    · exact ⟨M.B^15,H.reg (by simp [regular]),H.reg (by simp [regular]),(pow_succ _ _).symm⟩
  have hs' : 0 < s := hs.elim (by rintro rfl; decide) (by rintro rfl; exact H.nat_pos)
  have hl : (L:ℝ) ≤ (M.B:ℝ)^16 := by
    exact_mod_cast (Nat.le_mul_of_pos_right L hs').trans hLs.le
  have hLs' : (L:ℝ)*s = (M.B:ℝ)^16 := by exact_mod_cast hLs
  have hd : (L:ℝ)*s*(((M.B^8:ℕ):ℝ)*(u*unit M.B E)) = u*mark E 65536 := by
    rw [hLs',Nat.cast_pow]
    have hb := H.pos
    unfold unit
    field_simp
  have hu'' := (abs_le.mp hu).2
  have hdiv := H.divisor hu hx hz hz'
  exact measured H.clean (j:=16384) (by decide) (by decide) hL hL' hs' hu'
    (hLs' ▸ H.div_small hu'' hu') hd hdiv.1 hdiv.2 hz hz' (H.probe_bound hl hu'' ht)

theorem mult (hx : code M.B E J (word n) ⊆ S) (hu : |(n:ℝ)| ≤ (M.B:ℝ)^2)
    (hz : base E+z ∈ S) (hz' : |z| ≤ E) (ht : 2*(M.B:ℝ)^16 * |z| ≤ E) :
    Calc S 12 (mark E 32 + n*z) := by
  simpa using H.read hx hu (by positivity) (s:=1) (.inl rfl) hz hz' ht

end Frame

end ShortGCD.FixedRegister.Pulses
