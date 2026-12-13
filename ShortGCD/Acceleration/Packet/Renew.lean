module

public import ShortGCD.Acceleration.Packet.Frame
public import ShortGCD.Acceleration.Packet.Cases

@[expose] public section

/-! # Regenerating scaled copies of the reduced pair

The first component w is small enough that all fixed multiples
needed by the next step can be extracted. One extra layer and a
finite case distinction regenerate the displaced component.
-/

noncomputable section

namespace ShortGCD.Acceleration.Packet

open Deterministic
open scoped Classical

variable {L t t' m n j : ℕ} {X Y : Type} {A : Encoding X} {x y : X → ℕ} {u v : X → ℝ}

structure Reduction (L : ℕ) (A : Encoding X) (x w z : X → ℕ) : Prop where
  src : Source L A x
  first : Encoded L A x 7 w
  second : Encoded L A x 7 z
  short : ∀ a, cut L*w a ≤ x a
  bound : ∀ a, z a ≤ (cut L+1)*x a

theorem Input.reduce (h : Input L A x y) (c : Choice L) (hc : ∀ a, c.good (x a) (y a)) :
    Reduction L A x (fun a => c.first (x a) (y a)) (fun a => c.second (x a) (y a)) :=
  ⟨h.1,h.row c.hp c.hq,h.row c.hr c.hs,hc,fun a => row_bound c.hr c.hs (h.2.1 a).le⟩

namespace Reduction

variable {w z : X → ℕ} (h : Reduction L A x w z)
include h

theorem first_raw : Natural A w := h.first.raw h.src (by decide)
theorem second_raw : Natural A z := h.second.raw h.src (by decide)

theorem mult (hj : j ≤ L*size L) : Encoded L A x 21 (fun a => j*w a) := by
  refine h.first.times h.src (n:=7) (by decide) (hj.trans_lt (range_lt _)) fun a => ?_
  exact ((Nat.mul_le_mul_right _ hj).trans (spread (h.short _))).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..)))

theorem scaled_second (hm : m ≤ L) : Encoded L A x 21 (fun a => m*z a) := by
  have ht : m < radix L^3 := by
    have h₁ : m < radix L := by have := room L; omega
    exact h₁.trans_le (by simpa only [pow_one] using
      (Nat.pow_le_pow_right (positive L) (show 1 ≤ 3 by decide)))
  have hb (a : X) : m*z a ≤ width L*x a := by
    apply (Nat.mul_le_mul hm (h.bound a)).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((scaled L).trans (Nat.le_mul_of_pos_left _ (by omega)))
  exact (h.second.times h.src (n:=3) (by decide) ht hb).lift h.src (by decide) (by decide)

theorem raw (hj : j ≤ L*size L) : Natural A (fun a => j*w a) :=
  (h.mult hj).raw h.src (by decide)

theorem offset (hm : m ≤ L) (hj : j ≤ L*size L) :
    Natural A (fun a => m*z a + j*w a) := by
  have hb (a : X) : m*z a+j*w a ≤ width L*x a := by
    have hz := Nat.mul_le_mul hm (h.bound a)
    rw [← mul_assoc] at hz
    have h₁ := hz.trans (Nat.mul_le_mul_right _ (scaled _))
    have h₂ := (Nat.mul_le_mul_right _ hj).trans (spread (h.short a))
    unfold width
    rw [add_mul,add_mul,mul_assoc 4]
    omega
  exact ((h.scaled_second hm).plus_num (h.mult hj) h.src (by decide) hb).raw h.src (by decide)

omit h in
theorem tag_mod {r w z i m : ℕ} (hw : 0 < w)
    (hl : i*w ≤ z%((r+1)*w)) (hu : z%((r+1)*w) < (i+1)*w) (hi : i ≤ r) :
    (m*z+m*(r-i)*w)%(m*(r+1)*w) = m*(r*w+z%w) := by
  have ha : z%((r+1)*w) = i*w+z%w := by
    let u := z%((r+1)*w)
    have he : u/w = i := Nat.div_eq_of_lt_le hl hu
    have hh := Nat.mod_add_div u w
    have hh' : u%w = z%w := Nat.mod_mod_of_dvd _ (dvd_mul_left ..)
    rw [hh',he,mul_comm w i] at hh
    rw [add_comm (z%w)] at hh
    exact hh.symm
  have ht : i*w+z%w+(r-i)*w = r*w+z%w := by
    rw [add_right_comm,← add_mul,Nat.add_sub_of_le hi]
  rw [mul_assoc m,← mul_add,mul_assoc m,Nat.mul_mod_mul_left,
    ← Nat.mod_add_mod,ha,ht,Nat.mod_eq_of_lt]
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left (Nat.mod_lt z hw) _

theorem tag_raw (hm : m ≤ L) (hp : 0 < L) (hw : ∀ a, 0 < w a) :
    Natural A (fun a => m*(tag L*w a+z a%w a)) := by
  let r := tag L
  let u (a : X) := z a%((r+1)*w a)
  let p (i : Fin (r+1)) (a : X) := i.val*w a ≤ u a ∧ u a < (i.val+1)*w a
  have ht : r+1 ≤ size L := tag_lt L
  have ht' := ht.trans (Nat.le_mul_of_pos_left _ hp)
  have hu : Natural A u := Natural.mod h.second_raw (h.raw ht')
  have tests (i : Fin (r+1)) : Test A (p i) :=
    (Natural.le (h.raw (i.isLt.le.trans ht')) hu).and
      (Natural.lt hu (h.raw (i.isLt.trans_le ht')))
  have all (a : X) : ∃ i, p i a := by
    have hl : u a/w a < r+1 :=
      (Nat.div_lt_iff_lt_mul (hw a)).mpr (Nat.mod_lt _ (Nat.mul_pos (by omega) (hw _)))
    exact ⟨⟨_,hl⟩,Nat.div_mul_le_self ..,(Nat.div_lt_iff_lt_mul (hw _)).mp (Nat.lt_succ_self _)⟩
  apply natural_cover tests all
  intro i
  have hj := Nat.mul_le_mul hm (show r-i.val ≤ size L by omega)
  have hk := Nat.mul_le_mul hm ht
  refine (Natural.mod ((h.offset hm hj).restrict _) ((h.raw hk).restrict _)).congr ?_
  intro a
  exact congrArg Nat.cast (tag_mod (hw a) a.property.1 a.property.2 (Nat.le_of_lt_succ i.isLt))

end Reduction

end ShortGCD.Acceleration.Packet
