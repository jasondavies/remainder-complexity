module

public import ShortGCD.WordLookup

@[expose] public section

/-! # Every elementary operation and copy advances the representation

The displacement of a raw value stays fixed. For a word, the two new
displacements are linear combinations of the old ones with fixed
Fibonacci coefficients. Neither transport requires inspecting values in
the registers.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item

variable {M : Device} {A : Archive} {S T : Finset ℝ} {E J E' J' K x : ℝ}
  {F : Finset ℕ} {a b c : Item}

theorem fib_bound (n : ℕ) : Nat.fib n ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_two]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.fib_add_two]
      exact Nat.add_le_add (Nat.fib_le_fib_succ.trans ih) ih

/-- At the intermediate center, produced separately for each scale. -/
def Prepared (S : Finset ℝ) (B : ℕ) (E J : ℝ) : Item → Prop
  | raw z => Calc S 16 (mark E 32+z)
  | word u => ∀ K, K = E ∨ K = J → Calc S 16 (mark E 32+u*unit B K)

namespace Deck
variable (H : Deck M A S E J F)
include H

theorem copy (ha : code M.B E J a ⊆ S) (hs : M.Fits a) : Prepared S M.B E J a := by
  cases a with
  | raw x =>
    exact (H.clean.move (b:=32) (.get (code_raw.mp ha)) (H.raw_size hs) le_rfl
      (by decide) (by decide)).cost (by decide)
  | word u =>
    intro K hK
    exact (H.clean.move (b:=32) (.get (code_word.mp ha K hK))
      (H.word_size hK hs) le_rfl (by decide) (by decide)).cost (by decide)

theorem gate (op : M.Op a b c) (ha : code M.B E J a ⊆ S) (hb : code M.B E J b ⊆ S)
    (h₁ : M.Fits a) (h₂ : M.Fits b) (h₃ : M.Fits c) : Prepared S M.B E J c := by
  cases op with
  | addR x y =>
    exact (H.clean.add (code_raw.mp ha) (code_raw.mp hb) (H.raw_size h₁)
      (H.raw_size h₂)).cost (by decide)
  | subR x y =>
    exact (H.clean.sub (code_raw.mp ha) (code_raw.mp hb) (H.raw_size h₁)
      (H.raw_size h₂)).cost (by decide)
  | addW x y =>
    intro K hK
    rw [add_mul]
    exact (H.clean.add (code_word.mp ha K hK) (code_word.mp hb K hK) (H.word_size hK h₁)
      (H.word_size hK h₂)).cost (by decide)
  | subW x y =>
    intro K hK
    rw [sub_mul]
    exact (H.clean.sub (code_word.mp ha K hK) (code_word.mp hb K hK) (H.word_size hK h₁)
      (H.word_size hK h₂)).cost (by decide)
  | mulW n x =>
    intro K hK
    rw [mul_assoc]
    exact (H.mult ha h₁ (code_word.mp hb K hK) (H.word_size hK h₂)
      (H.probe_size hK h₂)).cost (by decide)
  | mulR n x hs =>
    have he : M.Z ≤ E := by linarith [H.posZ,H.room]
    exact (H.mult ha h₁ (code_raw.mp hb) (H.raw_size h₂) (hs.trans he)).cost (by decide)
  | timesB x =>
    exact (H.clean.times (H.reg (by simp [regular] : M.B ∈ regular M.B))
      (code_raw.mp ha) (H.raw_size h₁) (H.raw_size h₃)).cost (by decide)
  | extract x hx s hs =>
    intro K hK
    have ⟨hz,ht⟩ := H.unit_size hK
    exact (H.read ha h₁ hx hs (H.unit_mem hK) hz ht).cost (by decide)
  | lookup j hj => exact fun _ hk => H.lookup hj h₁ h₃ ha hk

end Deck


theorem Frame.fib_size {u : ℝ} (H : Frame M S E J F) (hK : K = E ∨ K = J)
    (hu : |u| ≤ (M.B:ℝ)^2) {n : ℕ} (hn : n ≤ 65) :
    8*|(Nat.fib n:ℝ)*(u*unit M.B K)| ≤ E := by
  rw [abs_mul,Nat.abs_cast,← mul_assoc]
  apply H.amp_size hK hu
  have hh : (Nat.fib n:ℝ) ≤ 2^65 := by
    exact_mod_cast (fib_bound n).trans (Nat.pow_le_pow_right (by decide) hn)
  have hb : 8*(Nat.fib n:ℝ) ≤ M.B := by linarith [H.large]
  exact hb.trans (by simpa using pow_le_pow_right₀ H.one_le (show 1 ≤ 20 by decide))

structure Jump (M : Device) (A : Archive) (S T : Finset ℝ) (E J E' J' : ℝ)
    (F : Finset ℕ) : Prop where
  source : Deck M A S E J F
  target : Frame M T E' J' F
  shrink : 256*base E' ≤ E
  mixed : mark E 2-base E' ∈ S
  first : E' = (Nat.fib 63:ℝ)*E-(Nat.fib 64:ℝ)*J
  second : J' = (Nat.fib 65:ℝ)*J-(Nat.fib 64:ℝ)*E

namespace Jump
variable (H : Jump M A S T E J E' J' F)

private theorem linear (B i j : ℕ) (E J u : ℝ) :
    u*unit B (i*E-j*J) = i*(u*unit B E)-j*(u*unit B J) := by
  unfold unit mark
  ring

include H

theorem shift {n : ℕ} (hx : Calc S n (mark E 2+x)) (hs : |x| ≤ E') :
    Calc S (n+1) (base E'+x) := by
  have h₁ := abs_le.mp hs
  have h₂ := H.target.clean.pos
  have h₃ := H.shrink
  refine hx.diff (.get H.mixed) (by ring) ?_ ?_ <;>
    norm_num [base,mark] at h₃ ⊢ <;> linarith

theorem send (ha : Prepared S M.B E J a) (hs : M.Fits a) :
    ∀ v ∈ code M.B E' J' a, Calc S 38 v := by
  have h := H.source
  have g := H.target
  cases a with
  | raw x =>
    intro v hv
    rw [code,mem_singleton] at hv
    subst v
    have ht := h.clean.move (b:=2) ha (h.raw_size hs) (by decide) (by decide) (by decide)
    exact (H.shift ht (g.raw_size hs)).cost (by decide)
  | word u =>
    have hf : Nat.fib 63 ∈ F := h.reg (by simp [regular])
    have hg : Nat.fib 64 ∈ F := h.reg (by simp [regular])
    have hh : Nat.fib 65 ∈ F := h.reg (by simp [regular])
    intro v hv
    simp only [code,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · apply H.shift _ (g.word_size (.inl rfl) hs)
      rw [H.first,linear]
      exact compare_amps h.clean hg hf (ha J (.inr rfl)) (ha E (.inl rfl))
        (h.word_size (.inr rfl) hs) (h.word_size (.inl rfl) hs)
        (h.fib_size (.inr rfl) hs (by decide)) (h.fib_size (.inl rfl) hs (by decide))
    · apply H.shift _ (g.word_size (.inr rfl) hs)
      rw [H.second,linear]
      exact compare_amps h.clean hg hh (ha E (.inl rfl)) (ha J (.inr rfl))
        (h.word_size (.inl rfl) hs) (h.word_size (.inr rfl) hs)
        (h.fib_size (.inl rfl) hs (by decide)) (h.fib_size (.inr rfl) hs (by decide))


/-- The cost is per requested real register, with no sharing assumptions. -/
theorem tick {U : Finset Item}
    (valid : M.Valid U) (consts : ∀ i ∈ M.consts, M.Fits (word i))
    (avail : ∀ z, M.Has U z → code M.B E J z ⊆ S)
    (ha : M.Reach U 1 a) :
    ∀ v ∈ code M.B E' J' a, Calc S 38 v := by
  have hf := ha.fits valid consts
  apply H.send _ hf
  rcases ha.one with ha|⟨x,y,hx,hy,op,_⟩
  · exact H.source.copy (avail _ ha) hf
  · exact H.source.gate op (avail _ hx) (avail _ hy)
      ((Device.Reach.base (d:=0) hx).fits valid consts)
      ((Device.Reach.base (d:=0) hy).fits valid consts) hf

end Jump

end ShortGCD.FixedRegister.Pulses
