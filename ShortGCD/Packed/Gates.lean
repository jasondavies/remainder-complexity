module

public import ShortGCD.Packed.Circuit

@[expose] public section

/-! # Arithmetic rules and exact division by a large normalized word -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {A : Archive} {L : Menu} {S : Finset Item}
    {d e n m q a b : ℕ} {x y : ℝ} {z : Item}

namespace Circuit

theorem op {u v : Item} (h : Circuit M L S d u) (k : Circuit M L S d v)
    (g : M.Op u v z) (hz : M.Fits z) : Circuit M L S (d+1) z :=
  .gate h k (.ordinary g) hz

theorem select (h1 : 1 ∈ M.consts) (ha : a ∈ L.items) (hb : a ≤ M.B^2) :
    Circuit M L S (d+1) (word a) := by
  have hi : Circuit M L S d (word 1) := by simpa using (const (S:=S) (L:=L) (d:=d) h1)
  exact .gate hi hi (.select ha) (fitting hb)

theorem addR (h : Circuit M L S d (raw x)) (g : Circuit M L S d (raw y))
    (hz : |x+y| ≤ M.Z) : Circuit M L S (d+1) (raw (x+y)) :=
  h.op g (.addR ..) hz

theorem subR (h : Circuit M L S d (raw x)) (g : Circuit M L S d (raw y))
    (hz : |x-y| ≤ M.Z) : Circuit M L S (d+1) (raw (x-y)) :=
  h.op g (.subR ..) hz

theorem addW (h : Circuit M L S d (word x)) (g : Circuit M L S d (word y))
    (hz : |x+y| ≤ (M.B:ℝ)^2) : Circuit M L S (d+1) (word (x+y)) :=
  h.op g (.addW ..) hz

theorem subW (h : Circuit M L S d (word x)) (g : Circuit M L S d (word y))
    (hz : |x-y| ≤ (M.B:ℝ)^2) : Circuit M L S (d+1) (word (x-y)) :=
  h.op g (.subW ..) hz

theorem mulW (h : Circuit M L S d (word a)) (g : Circuit M L S d (word y))
    (hz : |(a:ℝ)*y| ≤ (M.B:ℝ)^2) : Circuit M L S (d+1) (word (a*y)) :=
  h.op g (.mulW ..) hz

theorem mulR (h : Circuit M L S d (word a)) (g : Circuit M L S d (raw y))
    (hs : 2*(M.B:ℝ)^16*|y| ≤ M.Z) (hz : |(a:ℝ)*y| ≤ M.Z) :
    Circuit M L S (d+1) (raw (a*y)) :=
  h.op g (.mulR _ _ hs) hz

theorem add (h : Circuit M L S d (word a)) (g : Circuit M L S d (word b))
    (hz : a+b ≤ M.B^2) : Circuit M L S (d+1) (word ↑(a+b:ℕ)) := by
  rw [Nat.cast_add]
  exact h.addW g (by simpa only [Device.Fits,Nat.cast_add] using fitting hz)

theorem sub (h : Circuit M L S d (word a)) (g : Circuit M L S d (word b))
    (hb : b ≤ a) (hz : a ≤ M.B^2) : Circuit M L S (d+1) (word ↑(a-b:ℕ)) := by
  rw [Nat.cast_sub hb]
  have ht : a-b ≤ M.B^2 := (Nat.sub_le ..).trans hz
  exact h.subW g (by simpa only [Device.Fits,Nat.cast_sub hb] using fitting ht)

theorem mul (h : Circuit M L S d (word a)) (g : Circuit M L S d (word b))
    (hz : a*b ≤ M.B^2) : Circuit M L S (d+1) (word ↑(a*b:ℕ)) := by
  rw [Nat.cast_mul]
  exact h.mulW g (by simpa only [Device.Fits,Nat.cast_mul] using fitting hz)

theorem floorB (h : Circuit M L S d (word x)) (hx : 0 ≤ x)
    (hz : x ≤ (M.B:ℝ)^2) (hb : 0 < M.B) :
    Circuit M L S (d+1) (word ⌊x/M.B⌋₊) := by
  have hq : ⌊x/M.B⌋₊ ≤ M.B^2 := Nat.floor_le_of_le
    ((div_le_self hx (by exact_mod_cast hb)).trans (by simpa using hz))
  exact h.op h (.extract x hx M.B (.inr rfl)) (fitting hq)

theorem reciprocal_floor (h : Circuit M L S d (word y)) (hb : 0 < M.B)
    (h1 : 1 ∈ M.consts) (hl : (M.B:ℝ) ≤ y) (hu : y ≤ 5*M.B) :
    Circuit M L S (d+2) (word ⌊(M.B:ℝ)^2/y⌋₊) := by
  obtain ⟨q,hq⟩ := reciprocal hb hl hu
  obtain ⟨ha,he,hf⟩ := hq.round hb
  have ha' : q ≤ M.B^2 := ha.trans (by simpa using Nat.pow_le_pow_right hb (by decide : 1 ≤ 2))
  have hi := Circuit.gate h h (Rule.invert hq) (fitting ha')
  rcases Nat.eq_or_lt_of_le he with h|h
  · rw [h]; exact hi.depth (by omega)
  · rw [show ⌊(M.B:ℝ)^2/y⌋₊ = q-1 by omega]
    exact hi.sub (.const h1) (by omega) ha'

end Circuit

end ShortGCD.Packed
