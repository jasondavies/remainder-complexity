module

public import ShortGCD.Acceleration.Choose
public import ShortGCD.Acceleration.Rows

@[expose] public section

/-! # Keeping the shifts available over successive divisions

The coefficient of a center needs only a bound relative to the
coefficient of the small gap. Both signed coefficients are measured
in the basis at the original cut.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {S P : ℕ → Prop} {p q : ℤ} {k l i h N a b C A D R M X H d x u W : ℕ}


structure Center (e : ℕ → ℕ) (h : ℕ) (p : ℤ) (a b C : ℕ) : Prop where
  width : b ≤ 2^a
  upper : C ≤ e h
  lower : e h ≤ 2^a*C
  row : ∃ q, Row (e h) (prev e h) C q ∧ q.natAbs ≤ 2^a*p.natAbs

structure Shifts (S : ℕ → Prop) (d C x b : ℕ) (P : ℕ → Prop) : Prop where
  zero : P 0
  one : P x
  bound : ∀ u, P u → u ≤ b*x
  get : ∀ u, P u → Get S d (C+u)

theorem Shifts.step (g : Shifts S d C x b P) (f : Move C A R M D)
    (hr : 2 ≤ R) (hb : b ≤ R) (hc : R^55*x < C) (ha : S A) :
    Shifts S (d+2) D x (b+M) (translated P (M*x)) := by
  have hd : 0 < D := Nat.pos_of_mul_pos_left (lt_of_lt_of_le
    (lt_of_le_of_lt (Nat.zero_le _) hc) f.margin)
  have hh : ∀ v, v ≤ x → P v → ∀ u, P u → Get S (d+2) (D+(u+M*v)) := by
    intro v hv hp u hu
    have ho : u ≤ R^13*x :=
      (g.bound _ hu).trans (Nat.mul_le_mul_right x (hb.trans (Nat.le_self_pow (by decide) _)))
    obtain ⟨hl,he⟩ := f.transport hr ho hv hc
    rw [← he]
    have h₁ := (Get.leaf ha).reduce (g.get _ hp) (by omega)
    exact ((g.get _ hu).mono (Nat.le_succ _)).reduce h₁ (hd.trans_le hl)
  refine ⟨.inl g.zero,.inl g.one,?_,?_⟩
  · intro u hu
    rw [add_mul]
    rcases hu with hu|⟨i,hi,rfl⟩
    · have := g.bound _ hu
      omega
    · exact Nat.add_le_add_right (g.bound _ hi) _
  · intro u hu
    rcases hu with hu|⟨i,hi,rfl⟩
    · simpa using hh 0 (Nat.zero_le _) g.zero _ hu
    · exact hh _ le_rfl g.one _ hi

theorem signed_bound (hp : 0 < p.natAbs) (hq : q.natAbs ≤ R*p.natAbs)
    (hr : 2 ≤ R) (hm : M ≤ R^12) (hb : b ≤ M) (hw : W ≤ R) :
    ((↑(M+1:ℕ):ℤ)*q-b*W).natAbs ≤ R^15*p.natAbs := by
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_natCast]
  have h₁ : (M+1)*q.natAbs ≤ R^14*p.natAbs := by
    rw [pow_succ _ 13,mul_assoc]
    exact Nat.mul_le_mul (succ_power hr hm) hq
  have h₂ : b*W ≤ R^14*p.natAbs := by
    refine (Nat.mul_le_mul (hb.trans hm) hw).trans ?_
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right (by omega : 0 < R) (by decide : 13 ≤ 14)).trans
      (Nat.le_mul_of_pos_right _ hp)
  rw [pow_succ' _ 14,mul_assoc]
  have := Nat.mul_le_mul_right (R^14*p.natAbs) hr
  omega


theorem Center.step (g : Center e h p a b C) (hp : 0 < p.natAbs)
    (f : Move C A R M D) (hr : 2 ≤ R) (ha : 2^a ≤ R)
    (hz : ∀ n ≤ 1024, R^n ≤ 2^X) (hw : W ≤ R) (hA : Row (e h) (prev e h) A W) :
    Center e h p X (b+M) D := by
  have h₁ := g.width.trans ha
  refine ⟨?_,by have := g.upper; have := f.drops; omega,?_,?_⟩
  · have h₂ := Nat.le_self_pow (by decide : 12 ≠ 0) R
    have h₃ := f.bound
    apply le_trans _ (hz 13 (by decide))
    rw [pow_succ' R 12]
    have := Nat.mul_le_mul_right (R^12) hr
    omega
  · apply g.lower.trans
    refine (Nat.mul_le_mul ha f.margin).trans ?_
    rw [← mul_assoc,← pow_succ']
    exact Nat.mul_le_mul_right _ (hz 42 (by decide))
  · obtain ⟨q,hq,hq'⟩ := g.row
    obtain ⟨v,u,z,hv,_,hm,_,hh,_,he,_⟩ := f.data
    have hh' : D+u*A = (M+1)*C := by
      rw [hh,hm,mul_add,add_mul,one_mul,mul_comm v u,mul_assoc u v C]
      omega
    refine ⟨_,hq.adjust hA hh',?_⟩
    have hu : u ≤ M := hm.symm ▸ Nat.le_mul_of_pos_left u hv
    exact (signed_bound hp (hq'.trans (Nat.mul_le_mul_right _ ha)) hr f.bound hu hw).trans
      (Nat.mul_le_mul_right _ (hz 15 (by decide)))

theorem Center.small (g : Center e h p a b C) (hx : Row (e h) (prev e h) x p)
    (hp : 0 < p.natAbs) (hu : 0 < e h) (hr : 2^(a+a)*x < e h)
    (hw : 2^a*p.natAbs ≤ W) : b*x < C ∧
    Nat.gcd x C ≤ (W+W)*Nat.gcd (prev e h) (e h) := by
  rw [pow_add,mul_assoc] at hr
  have hc := Nat.lt_of_mul_lt_mul_left (hr.trans_le g.lower)
  obtain ⟨q,hq,hq'⟩ := g.row
  have hl := Nat.le_mul_of_pos_left x (show 0 < 2^a by positivity)
  refine ⟨(Nat.mul_le_mul_right _ g.width).trans_lt hc,
    hx.small hq hu (by have := g.upper; omega) g.upper
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hw) (hq'.trans hw) ?_⟩
  have hh := Nat.mul_lt_mul_of_pos_left hc hp
  rw [mul_left_comm,← mul_assoc] at hh
  exact ((Nat.mul_le_mul_right x hq').trans_lt hh).ne


theorem Pivot.extend (f : Pivot e N h k l) (ha : k ≤ a) (hH : H+2 ≤ k)
    (hL : a*l^26 ≤ left e h 0) (hR : a*l^26 ≤ right e h N)
    (hs : ∀ j ≤ N, S (e j)) (hx : 2^(a*l^26)*x < e h)
    (hp : 0 < p.natAbs) (g : Center e h p a b C) (t : Shifts S d C x b P) :
    ∃ M D, 4*((H+2)*b) < M ∧ Center e h p (a*l^26) (b+M) D ∧
      Shifts S (d+2) D x (b+M) (translated P (M*x)) := by
  have hl := f.large
  have h₁ := f.lpos
  have h₂ := f.apos ha
  obtain ⟨j,M,D,hj,hm,hf,hv⟩ := f.choose ha g.upper g.lower hL hR
  obtain ⟨w,hW⟩ := coefficient f.seg hj f.loc
  have hr := mag_big h₂ h₁ 24
  have hm₁ : 2^a ≤ mag a l 24 := exp_le (budget_le h₁ a 24)
  have hw := (hW.bound f.seg f.loc hv).trans (mag_mono a h₁ (show 8 ≤ 24 by decide))
  have hq : ∀ n ≤ 1024, mag a l 24 ^ n ≤ 2^(a*l^26) :=
    fun n hn => mag_power a hl (show 24 < 26 by decide) hn
  refine ⟨M,D,?_,g.step hp hf hr hm₁ hq hw hW.row,
    t.step hf hr (g.width.trans hm₁) ?_ (hs j (hj.le.trans f.loc))⟩
  · have h₃ : 4 ≤ 2^a := exp_le (a:=2) (by have := f.size; omega)
    have h₄ : H+2 ≤ 2^a := (hH.trans ha).trans (Nat.lt_two_pow_self).le
    have h₅ := Nat.mul_le_mul h₃ (Nat.mul_le_mul h₄ g.width)
    have h₆ := increase (a:=a) hl (show 0 < 1 by decide)
    rw [pow_zero,mul_one] at h₆
    exact h₅.trans_lt (lt_of_lt_of_le (by
      rw [← pow_add,← pow_add]
      exact exp_lt (by omega)) hm)
  · apply Nat.lt_of_mul_lt_mul_left (a:=2^a)
    rw [← mul_assoc]
    have h₃ := Nat.mul_le_mul_right (mag a l 24 ^ 55) hm₁
    rw [← pow_succ'] at h₃
    exact (Nat.mul_le_mul_right x (h₃.trans (hq 56 (by decide)))).trans_lt
      (hx.trans_le g.lower)

end ShortGCD.Acceleration
