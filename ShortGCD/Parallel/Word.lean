module

public import ShortGCD.Parallel.Channels
public import ShortGCD.Packed.Extract
public import ShortGCD.Packed.Layers

@[expose] public section

/-! # A complete parallel update in forty clock ticks
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

open FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {L : Menu} {S : Finset Item} {A : Network}
  {s : Finset ℕ} {P U x y H d e i m z v a b c : ℕ} {w : Table} {u : State}

theorem lookup_circuit (O : Arithmetic M L U) (hp : 1024 ≤ P) (h : Pool P s)
    (hu : space P ≤ U) (hw : Fits P s w) (hl : advice P s w ⊆ L.items)
    (g : Circuit M L S d (word x)) (hx : x ≤ span P) :
    Circuit M L S (d+40) (word (total s w x)) := by
  have fit (i : ℕ) (hi : i ∈ advice P s w) := (advice_fit hp h hi).trans hu
  have get (i : ℕ) (hi : i ∈ advice P s w) : Circuit M L S (d+1) (word i) :=
    O.literal (hl hi) (fit _ hi)
  have hD := fit (Packed.base P) (by simp [advice])
  have hK := fit (dataWord P s w) (by simp [advice])
  have hS := fit (ringSize P s) (by simp [advice])
  have h₁ := get (Packed.base P) (by simp [advice])
  have h₂ := get (dataWord P s w) (by simp [advice])
  have h₃ := get (ringSize P s) (by simp [advice])
  have h₄ := get (span P) (by simp [advice])
  have hlt := hx.trans_lt (base_large (show 0 < P by omega))
  have h₅ := h₁.sub (g.depth (by omega)) hlt.le (hD.trans O.word_bound)
  have h₆ := O.nat_mod (h₂.depth (by omega)) h₅ (hK.trans O.cube) (Nat.sub_pos_of_lt hlt)
    ((Nat.sub_le ..).trans (hD.trans O.cube))
  have h₇ := O.nat_mod h₆ (h₃.depth (by omega)) ((Nat.mod_le ..).trans (hK.trans O.cube))
    h.ring_pos (hS.trans O.cube)
  have hb : span P * (dataWord P s w % (Packed.base P - x) % ringSize P s) ≤ U :=
    (Nat.mul_le_mul_left _ (Nat.mod_lt _ h.ring_pos).le).trans ((product_room hp h).trans hu)
  have h₈ := (h₄.depth (by omega)).mul h₇ (hb.trans O.word_bound)
  rw [← table_eval (by omega : 0 < P) h hw hx]
  exact O.nat_divide h₈ (h₃.depth (by omega)) (hb.trans O.cube) h.ring_pos (hS.trans O.cube)

end ShortGCD.Parallel
