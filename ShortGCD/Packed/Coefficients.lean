module

public import ShortGCD.Packed.Column

@[expose] public section

/-! # Constructing the two coefficients of a short combination

Only the listed multiplier is selected. The floor, common factor,
and both divisions by it are computed by bounded circuits.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

structure Scheme (M : Device) (L : Menu) (U T H J d : ℕ) : Prop where
  ops : Arithmetic M L U
  zero : 0 ∈ M.consts
  pos : 0 < T
  member : T ∈ L.items
  fit : T*2^H ≤ U
  short : 16*T ≤ 2^J
  price : J*d ≤ H
  rate : 0 < d
  span : d ≤ H
  recover : ∃ q : Constants, q.Valid T (2^H) U ∧ q.entries ⊆ L.items
  cover : ∀ v w : ℕ, v < w →
    (∃ p q : ℕ, q < 16*T ∧ Close (2^H) v w p q) ∨
    (∃ r ∈ L.items, 0 < r ∧ r < 2^H ∧ 2^d ≤ gain T r v w)

variable {M : Device} {L : Menu} {S : Finset Item}
    {U T H J d e a b v w r : ℕ} {u : ℝ}

lemma floor_scale (h : 0 < u) (hw : 0 < w) (a v : ℕ) :
    ⌊(a:ℝ)*(u*v)/(u*w)⌋₊ = a*v/w := by
  rw [show (a:ℝ)*(u*v)/(u*w) = (↑(a*v:ℕ):ℝ)/w by
    rw [Nat.cast_mul]; field_simp, Nat.floor_div_eq_div]

namespace Scheme

variable (P : Scheme M L U T H J d)
include P

theorem height : 2^H ≤ U :=
  (Nat.le_mul_of_pos_left _ P.pos).trans P.fit

theorem modulus_bound : T ≤ U := (Nat.le_mul_of_pos_right _ (by positivity)).trans P.fit

theorem input {r : ℕ} (hr : r < 2^H) : T*r ≤ U :=
  (Nat.mul_le_mul_left T hr.le).trans P.fit

theorem quotient (hr : r ∈ L.items) (ht : r < 2^H) (h : 0 < u) (hw : 0 < w)
    (hv : v < w) (hl : 1 ≤ u*w) (hu : u*w ≤ U)
    (hv' : Dual M L S e u v) (hw' : Dual M L S e u w) :
    Circuit M L S (e+2) (word ↑(T*r:ℕ)) ∧
      Circuit M L S (e+14) (word ↑(T*r*v/w:ℕ)) := by
  have A := P.ops
  have h₁ : Circuit M L S (e+1) (word T) := A.literal P.member P.modulus_bound
  have h₂ : Circuit M L S (e+1) (word r) := A.literal hr (ht.le.trans P.height)
  have h₃ := h₁.mul h₂ ((P.input ht).trans A.word_bound)
  refine ⟨h₃,?_⟩
  have hz : (↑(T*r:ℕ):ℝ)*(u*v) ≤ (U:ℝ)^3 := by
    have hvu := (mul_le_mul_of_nonneg_left (show (v:ℝ) ≤ w by exact_mod_cast hv.le) h.le).trans hu
    apply le_trans _ (pow_le_pow_right₀ A.le (by decide : 2 ≤ 3))
    rw [sq]
    exact mul_le_mul (by exact_mod_cast P.input ht) hvu (by positivity) (by positivity)
  have h₄ := h₃.mulW (hv'.scaled.depth (by omega))
    (by rw [abs_of_nonneg (by positivity)]
        exact hz.trans (by exact_mod_cast (A.power_le (by decide : 3 ≤ 16)).trans A.squared))
  rw [← floor_scale h hw]
  exact A.divide h₄ (hw'.scaled.depth (by omega)) (by positivity) hz hl
    (hu.trans (by exact_mod_cast A.cube))

theorem coefficients (hr : r ∈ L.items) (ht : r < 2^H) (h : 0 < u) (hw : 0 < w)
    (hv : v < w) (hl : 1 ≤ u*w) (hu : u*w ≤ U)
    (hv' : Dual M L S e u v) (hw' : Dual M L S e u w) :
    Circuit M L S (e+80) (word (first T r v w)) ∧
      Circuit M L S (e+80) (word (second T r v w)) := by
  have A := P.ops
  obtain ⟨h₁,h₂⟩ := P.quotient hr ht h hw hv hl hu hv' hw'
  have hq : T*r*v/w ≤ T*r := Nat.div_le_of_le_mul
    (by simpa [mul_comm] using Nat.mul_le_mul_left (T*r) hv.le)
  obtain ⟨q,hq',he⟩ := P.recover
  have hg : Circuit M L S (e+69) (word (gain T r v w)) :=
    A.factor hq' he h₂ (hq.trans (Nat.mul_le_mul_left _ ht.le))
  have hp : 0 < gain T r v w := Nat.gcd_pos_of_pos_left _ P.pos
  have hb : gain T r v w ≤ U^3 :=
    (Nat.gcd_le_left _ P.pos).trans (P.modulus_bound.trans A.cube)
  have hb' := (P.input ht).trans A.cube
  exact ⟨A.nat_divide (h₁.depth (by omega)) hg hb' hp hb,
    A.nat_divide (h₂.depth (by omega)) hg (hq.trans hb') hp hb⟩

end Scheme

end ShortGCD.Packed
