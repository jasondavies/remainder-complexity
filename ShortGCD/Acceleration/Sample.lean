module

public import ShortGCD.Acceleration.Tiny
public import ShortGCD.Acceleration.Sparse

@[expose] public section

/-! # What suffices inside a segment

The reserve at its right end distinguishes unequal coefficients.
The common numerical bounds on coefficients and gcds are inherited
by every subsegment.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {S : ℕ → Prop} {H h i j a b c k l w g t N x y z d : ℕ}


def cost (w g : ℕ) := (2^(w+w)+2^(w+w))*g
def Success (S : ℕ → Prop) (H w g : ℕ) := Ready S (depth H) H (cost w g)

structure Sample (S : ℕ → Prop) (e : ℕ → ℕ) (N w g : ℕ) : Prop where
  seg : Segment e N
  source : ∀ j ≤ N, S (e j)
  upper : e 0 ≤ 2^w*e N
  gcd : ∀ j < N, Nat.gcd (e j) (e (j+1)) = g
  reserve : (2^w+2^w)*g < e N

namespace Sample

variable (s : Sample S e N w g)
include s

theorem take (i j : ℕ) (h : i+j ≤ N) :
    Sample S (fun n => e (i+n)) j w g := by
  refine ⟨⟨?_,?_,?_⟩,fun n hn => s.source _ (by omega),?_,?_,?_⟩
  · exact fun n hn => s.seg.pos _ (by omega)
  · intro n hn
    exact s.seg.desc (i+n) (by omega)
  · intro n hn
    exact s.seg.step (i+n) (by omega)
  · exact (s.seg.mono (Nat.zero_le _) (by omega)).trans
      (s.upper.trans (Nat.mul_le_mul_left _ (s.seg.mono h le_rfl)))
  · exact fun n hn => s.gcd _ (by omega)
  · exact s.reserve.trans_le (s.seg.mono h le_rfl)

theorem ratio (hi : i ≤ N) (hj : j ≤ N) : e i ≤ 2^w*e j :=
  (s.seg.mono (Nat.zero_le i) hi).trans
    (s.upper.trans (Nat.mul_le_mul_left _ (s.seg.mono hj le_rfl)))

theorem width (hi : i ≤ N) (hj : j ≤ N) : lg (e i) ≤ lg (e j) + w := by
  have := lg_mono (s.ratio hi hj)
  rwa [lg_shift _ (s.seg.pos _ hj)] at this

theorem here (hh : 0 < h) (hn : h ≤ N) : Nat.gcd (prev e h) (e h) = g := by
  rw [gcd_at s.seg hh hn]
  exact s.gcd 0 (by omega)

theorem nonzero {p : ℤ} (hh : 0 < h) (hn : h ≤ N)
    (hr : Row (e h) (prev e h) x p) (hp : 0 < p.natAbs) (hb : p.natAbs ≤ 2^w) :
    0 < x := by
  by_contra! hf
  have he : Row (e h) (prev e h) (e h) 0 := ⟨1,by simp⟩
  have hu := s.seg.pos _ hn
  have h₁ := hr.small he hu (by omega) le_rfl hb (by simp) (by
    have := Nat.mul_pos hp hu
    simpa using this.ne)
  rw [s.here hh hn,show x = 0 by omega,Nat.gcd_zero_left] at h₁
  exact (s.reserve.trans_le (s.seg.mono hn le_rfl)).not_ge h₁

theorem distinct (hh : 0 < h) (hn : h ≤ N)
    (ha : Row (e h) (prev e h) x a) (hb : Row (e h) (prev e h) y b)
    (ha' : a ≤ 2^w) (hb' : b ≤ 2^w) (hne : a ≠ b) : x ≠ y := by
  intro he
  exact (s.nonzero hh hn (ha.sub hb he.ge) (by omega) (by omega)).not_ge (by omega)

theorem res_pos (hi : i < h) (hh : h ≤ N) : 0 < e i % e h := by
  obtain ⟨b,hb⟩ := coefficient s.seg hi hh
  have hs := hb.bound s.seg hh (s.ratio (by omega) hh)
  exact s.nonzero (by omega) hh hb.residue (by have := hb.pos; omega) (by omega)

theorem res_get (hi : i ≤ N) (hh : h ≤ N) : Get S 1 (e i%e h) :=
  (Get.leaf (d:=0) (s.source _ hi)).reduce (.leaf (s.source _ hh)) (s.seg.pos _ hh)


theorem small_gap (f : Pivot e N h k l) (ha : k ≤ a) (hH : H+2 ≤ k)
    (hl : a*l^strength H ≤ left e h 0) (hr : a*l^strength H ≤ right e h N)
    (hh : 0 < h) (hxy : x < y) (hu : y ≤ e h) (hx : e h ≤ 2^a*x)
    (hc : Row (e h) (prev e h) x c) (hd : Row (e h) (prev e h) y d)
    (hc' : c ≤ 2^w) (hd' : d ≤ 2^w) (he : c ≠ d) (hcd : 2*c ≤ d ∨ 2*d ≤ c)
    (ht : Get S 1 x) (ht' : Get S 1 y)
    (hg : mag a l (strength H)*(y-x) ≤ e h) : Success S H w g := by
  have hp : 0 < ((d:ℤ)-c).natAbs := by omega
  have hq : a*l^strength H ≤ w := by
    have := s.width (Nat.zero_le _) f.loc
    unfold left at hl
    omega
  have hw : mag a l (strength H)*((d:ℤ)-c).natAbs ≤ 2^(w+w) := by
    rw [pow_add]
    exact Nat.mul_le_mul (exp_le hq) (by omega)
  have h := f.tiny hH s.source hp ha (hxy.le.trans hu) hx
    (Nat.sub_pos_of_lt hxy) (hd.sub hc hxy.le) ⟨_,hc,by omega⟩ ht
    (by rwa [Nat.add_sub_of_le hxy.le]) hl hr hg hw
  rw [s.here hh f.loc] at h
  exact h

theorem margin (f : Pivot e N h k l) (hH : H+2 ≤ k)
    (hl : k*l^strength H ≤ left e h 0) (hr : k*l^strength H ≤ right e h N)
    (hno : ¬ Success S H w g) (hi : i < h) :
    e h ≤ mag k l (strength H)*(e h - e i%e h) := by
  have hy := Nat.mod_lt (e i) (s.seg.pos _ f.loc)
  have hp := f.kpos
  by_contra! hh
  have h₁ := mag_big hp f.lpos (strength H)
  have h₂ := Nat.mul_le_mul_right (e h-e i%e h) h₁
  have h₃ := Nat.mul_le_mul_right (e i%e h) (exp_le (a:=1) hp)
  obtain ⟨b,hb⟩ := coefficient s.seg hi f.loc
  have hb' := hb.bound s.seg f.loc (s.ratio (hi.le.trans f.loc) f.loc)
  apply hno
  apply s.small_gap f le_rfl hH hl hr (by omega) hy le_rfl (by omega) hb.residue
    (show Row (e h) (prev e h) (e h) (↑(0:ℕ)) from ⟨1,by simp⟩) hb'
    (Nat.zero_le _) hb.pos.ne' (.inr (by omega)) (s.res_get (hi.le.trans f.loc) f.loc)
    (.leaf (s.source _ f.loc)) hh.le

end Sample

end ShortGCD.Acceleration
