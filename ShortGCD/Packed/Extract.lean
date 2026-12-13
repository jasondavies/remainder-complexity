module

public import ShortGCD.Packed.Division
public import ShortGCD.Packed.Factor

@[expose] public section

/-! # Implementing the factor calculation in the word machine -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {L : Menu} {S : Finset Item} {U T R d m : ℕ} {q : Constants}

theorem Constants.Valid.relax {V : ℕ} (h : q.Valid T R V) (hle : V ≤ U) :
    q.Valid T R U := ⟨h.pos,h.denom,fun a ha => (h.fit a ha).trans hle,h.large,h.multiple,h.exact⟩

namespace Arithmetic

variable (H : Arithmetic M L U)
include H

theorem word_bound : U ≤ M.B^2 :=
  (by simpa using H.power_le (by decide : 1 ≤ 16) : U ≤ M.B).trans H.squared

theorem triple : 3*U ≤ U^3 := by
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (by nlinarith [H.large])

theorem cube : U ≤ U^3 := by linarith [H.triple]

theorem literal (h : m ∈ L.items) (hu : m ≤ U) : Circuit M L S (d+1) (word m) :=
  Circuit.select H.one h (hu.trans H.word_bound)

theorem factor (hc : q.Valid T R U) (hl : q.entries ⊆ L.items)
    (hx : Circuit M L S d (word m)) (hm : m ≤ T*R) :
    Circuit M L S (d+55) (word (T.gcd m)) := by
  have range (i : ℕ) (hi : i ∈ q.entries) := hc.fit _ hi
  have get (i : ℕ) (hi : i ∈ q.entries) : Circuit M L S (d+1) (word i) :=
    H.literal (hl hi) (range _ hi)
  have hD := range q.D (by simp [Constants.entries])
  have hA := range q.A (by simp [Constants.entries])
  have hB := range q.B (by simp [Constants.entries])
  have hS := range q.S (by simp [Constants.entries])
  have hE := range q.E (by simp [Constants.entries])
  have h₁ := get q.D (by simp [Constants.entries])
  have h₂ := get q.A (by simp [Constants.entries])
  have h₃ := get q.B (by simp [Constants.entries])
  have h₄ := get q.S (by simp [Constants.entries])
  have h₅ := get q.E (by simp [Constants.entries])
  have h₆ := h₁.sub (hx.depth (by omega)) (hm.trans hc.large.le) (hD.trans H.word_bound)
  have h₇ := H.nat_mod (h₂.depth (by omega)) h₆ (hA.trans H.cube)
    (Nat.sub_pos_of_lt (hm.trans_lt hc.large)) ((Nat.sub_le ..).trans (hD.trans H.cube))
  have h₈ : Circuit M L S (d+28) (word (q.frac m)) :=
    H.nat_mod h₇ (h₄.depth (by omega)) ((Nat.mod_le ..).trans (hA.trans H.cube))
      hc.pos (hS.trans H.cube)
  have hf : q.frac m < q.D := (Nat.mod_lt _ hc.pos).trans_le hc.multiple
  have h₉ := (h₁.depth (by omega)).sub h₈ hf.le (hD.trans H.word_bound)
  have h₁₀ : Circuit M L S (d+42) (word (q.numerator m)) :=
    H.nat_mod (h₃.depth (by omega)) h₉ (hB.trans H.cube) (Nat.sub_pos_of_lt hf)
      ((Nat.sub_le ..).trans (hD.trans H.cube))
  have hn : q.numerator m ≤ U := (Nat.mod_le ..).trans hB
  have hu : 3*U ≤ M.B^2 := H.triple.trans ((H.power_le (by decide : 3 ≤ 16)).trans H.squared)
  rw [← hc.exact m hm,Constants.recover,two_mul,two_mul]
  have h₁₁ := h₁₀.add h₁₀ (by omega)
  have h₁₂ := h₁₁.add (h₅.depth (by omega)) (by omega)
  have h₁₃ := h₅.add h₅ (by omega)
  have htr := H.triple
  exact H.nat_divide h₁₂ (h₁₃.depth (by omega)) (by omega) (by have := hc.denom; omega)
    (by omega)

end Arithmetic

end ShortGCD.Packed
