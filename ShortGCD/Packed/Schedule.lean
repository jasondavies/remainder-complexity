module

public import ShortGCD.Packed.Prelude
public import ShortGCD.Packed.Refill

@[expose] public section

/-! # Parameters for a run with repeated changes of scale

The constants, menu, and number of available ticks do not depend on
which input pair is being processed. Only the physical unit changes.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

structure Schedule where
  N : ℕ
  W : ℕ
  U : ℕ
  T : ℕ
  H : ℕ
  J : ℕ
  d : ℕ
  k : ℕ
  n : ℕ

def Schedule.total (p : Schedule) := p.n+330

structure Setup (M : Device) (A : Archive) (L : Menu) (p : Schedule) : Prop where
  ops : Scheme M L p.U p.T p.H p.J p.d
  kit : Kit M A p.k (index p.total) (index p.n)
  read : Reading.Ready M
  equip : Equipped M A L p.total
  timed : Timed M p.total
  refill : Refill M L p.k
  base : M.B = 2^p.W
  size : 0 < p.N
  input : p.N ≤ 2^p.H
  modulus : p.T ≤ 2^p.H
  space : M.B^127 ≤ p.k
  spare : 2*Forms.limit M.B (index p.total)*p.N ≤ p.k
  center : 64*Seed.center p.k (index p.total) ≤ M.B^128
  ticks : 18000*(64*p.W+p.H)+(2*p.H+2+330)*p.d ≤ p.n*p.d
  length : p.total*p.d ≤ 4000000*p.W
  count : #L.items*p.d ≤ p.W
  budget : p.H*p.d ≤ p.W

variable {M : Device} {A : Archive} {L : Menu} {p : Schedule} {x y w c : ℕ}

namespace Setup

variable (P : Setup M A L p)
include P

theorem atScale {z : ℝ} (hz : 0 < z) : Setup (M.atScale z) A L p := by
  have O := P.ops.ops
  have C := P.kit.cfg.atScale hz
  have K := P.kit
  have E := P.equip
  have R := P.read
  have S := P.ops
  exact ⟨⟨⟨O.base,O.large,O.one,O.digit,O.shift,O.powers⟩,S.zero,S.pos,S.member,S.fit,
      S.short,S.price,S.rate,S.span,S.recover,S.cover⟩,
    ⟨C,K.bound,K.main,K.later,K.read,K.loaded⟩,⟨R.large,R.even,R.half,R.one⟩,
    ⟨C,E.size,E.clock,E.words,E.phase⟩,P.timed,
    ⟨P.refill.limit,P.refill.offset,P.refill.step⟩,P.base,P.size,P.input,P.modulus,P.space,
    P.spare,P.center,P.ticks,P.length,P.count,P.budget⟩

theorem word : p.U ≤ M.B := by simpa using P.ops.ops.power_le (by decide : 1 ≤ 16)

theorem bound : p.N ≤ p.U := P.input.trans P.ops.height

theorem height : 0 < p.H := P.ops.rate.trans_le P.ops.span

theorem width : p.d ≤ p.W := (Nat.le_mul_of_pos_left _ P.height).trans P.budget

theorem capacity : 2*M.B^16*p.N ≤ p.k := by
  have hb := P.read.pos
  calc
    _ ≤ M.B*M.B^16*M.B :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (le_trans (by decide) P.read.large))
        (P.bound.trans P.word)
    _ = M.B^18 := by ring
    _ ≤ M.B^127 := Nat.pow_le_pow_right hb (by decide)
    _ ≤ _ := P.space

theorem room (hx : 0 < x) (hz : M.Z = p.k*(x:ℝ)) : Room M p.U x := by
  have h : Pulses.Small M x := small_scale P.read.large P.space hz (by positivity)
  rw [Pulses.Small,Nat.abs_cast] at h
  have hp := P.read.pos
  have hu : p.U ≤ p.k := P.word.trans
    ((by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 127 by decide) : M.B ≤ M.B^127).trans
      P.space)
  refine ⟨hx,h,?_⟩
  rw [hz]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity)

theorem renew (hx : 0 < x) (hw : 0 < w) (hc : 0 < c)
    (hz : M.Z = p.k*(x:ℝ)) (hl : M.B^64*w < x) (hc' : c ≤ p.N*x) :
    Renew M A p.k (index p.total) (index p.n) x w c := by
  have hsp := (Nat.le_mul_of_pos_right _ P.size).trans P.spare
  have aux (a : ℕ) (ha : a*p.N ≤ p.k) : a*c ≤ p.k*x := by
    calc
      _ ≤ a*(p.N*x) := Nat.mul_le_mul_left _ hc'
      _ = a*p.N*x := (mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ ha
  refine ⟨⟨P.kit,hz,by positivity,by positivity,by exact_mod_cast hl,P.space,hsp⟩,
    by positivity,?_,?_⟩
  · rw [Pulses.Small,Nat.abs_cast,hz]
    exact_mod_cast aux _ P.capacity
  · rw [hz]
    exact_mod_cast aux _ P.spare

end Setup

end ShortGCD.Packed
