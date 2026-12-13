module

public import ShortGCD.Acceleration.Fold
public import ShortGCD.Acceleration.Shifts

@[expose] public section

/-! # Opening from a very small gap

We use a linear number of rounds in H. This affects only absolute
constants since H is a fixed parameter of the program.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {S P : ℕ → Prop} {p : ℤ} {k l h N n r a b C H d x W : ℕ}


def rounds (r : ℕ) := 26*r+1
def strength (H : ℕ) := rounds (H+2) + 1
def depth (H : ℕ) := 1+2*(H+2)+H+5

theorem rounds_succ (r : ℕ) : rounds (r+1) = 26+rounds r := by unfold rounds; omega

structure Room (e : ℕ → ℕ) (N h a l r x W : ℕ) (p : ℤ) : Prop where
  back : a*l^rounds r ≤ left e h 0
  front : a*l^rounds r ≤ right e h N
  gap : mag a l (rounds r)*x < e h
  coeff : mag a l (rounds r)*p.natAbs ≤ W

theorem Room.next (g : Room e N h a l (r+1) x W p) :
    Room e N h (a*l^26) l r x W p := by
  have he : a*l^26*l^rounds r = a*l^rounds (r+1) := by
    rw [rounds_succ,mul_assoc,pow_add]
  constructor
  · rw [he]; exact g.back
  · rw [he]; exact g.front
  · rw [mag,he]; exact g.gap
  · rw [mag,he]; exact g.coeff


namespace Pivot

variable (f : Pivot e N h k l) (hH : H+2 ≤ k)
    (hs : ∀ j ≤ N, S (e j)) (hp : 0 < p.natAbs)
include f hH hs hp

theorem next (ha : k ≤ a) (g : Center e h p a b C) (t : Shifts S d C x b P)
    (hR : Room e N h a l (r+1) x W p) :
    ∃ M D, 4*((H+2)*b) < M ∧ Center e h p (a*l^26) (b+M) D ∧
      Shifts S (d+2) D x (b+M) (translated P (M*x)) := by
  have hl : 26 ≤ rounds (r+1) := by unfold rounds; omega
  have h₁ := budget_mono (a:=a) f.lpos hl
  exact f.extend ha hH (h₁.trans hR.back) (h₁.trans hR.front) hs
    ((Nat.mul_le_mul_right x (mag_mono a f.lpos hl)).trans_lt hR.gap) hp g t

theorem iterate (hx : 0 < x) (hx' : Row (e h) (prev e h) x p)
    (ha : k ≤ a) (g : Center e h p a b C) (t : Shifts S d C x b P)
    (hR : Room e N h a l r x W p) (hf : Layers H x b n P) (hn : n+r = H+1) :
    Ready S (d+2*r+H+5) H ((W+W)*Nat.gcd (prev e h) (e h)) := by
  induction r generalizing n a b C d P with
  | zero =>
    have ht : a+a ≤ a*l^rounds 0 := by
      rw [show rounds 0 = 1 by rfl,pow_one,← mul_two]
      exact Nat.mul_le_mul_left a (by have := f.large; omega)
    have hl : 2^(a+a)*x < e h := (Nat.mul_le_mul_right _ (exp_le ht)).trans_lt hR.gap
    have hw : 2^a*p.natAbs ≤ W := (Nat.mul_le_mul_right _
      (exp_le (budget_le f.lpos a _))).trans hR.coeff
    obtain ⟨h₁,h₂⟩ := g.small hx' hp (f.seg.pos _ f.loc) hl hw
    rw [show n = H+1 by omega] at hf
    exact (hf.close t.get h₁ h₂).mono (by omega) le_rfl
  | succ r ih =>
    obtain ⟨M,D,hm,hg,ht⟩ := f.next hH hs hp ha g t hR
    have hl := hf.extend (by omega) hx hm
    exact (ih (ha.trans (budget_le f.lpos _ _)) hg ht hR.next hl (by omega)).mono
      (by omega) le_rfl


theorem tiny (ha : k ≤ a) (hC : C ≤ e h) (hC' : e h ≤ 2^a*C)
    (hx : 0 < x) (hx' : Row (e h) (prev e h) x p)
    (hq : ∃ q, Row (e h) (prev e h) C q ∧ q.natAbs ≤ 2*p.natAbs)
    (hc : Get S 1 C) (hd : Get S 1 (C+x))
    (hl : a*l^strength H ≤ left e h 0) (hr : a*l^strength H ≤ right e h N)
    (ht : mag a l (strength H)*x ≤ e h)
    (hw : mag a l (strength H)*p.natAbs ≤ W) :
    Ready S (depth H) H ((W+W)*Nat.gcd (prev e h) (e h)) := by
  have h₁ := f.apos ha
  have h₂ : 2 ≤ 2^a := exp_le (a:=1) h₁
  obtain ⟨q,hq,hq'⟩ := hq
  have g : Center e h p a 1 C :=
    ⟨by omega,hC,hC',q,hq,hq'.trans (Nat.mul_le_mul_right _ h₂)⟩
  let P := fun u => u = 0 ∨ u = x
  have t : Shifts S 1 C x 1 P := by
    refine ⟨.inl rfl,.inr rfl,?_,?_⟩
    · intro u hu
      unfold P at hu
      rw [one_mul]
      omega
    · intro u hu
      rcases hu with rfl|rfl
      · exact hc
      · exact hd
  have hpow : a*l^rounds (H+2) < a*l^strength H := by
    have hl' := increase (a:=a) f.large (show rounds (H+2) < strength H by unfold strength; omega)
    have := budget_le f.lpos a (rounds (H+2))
    omega
  have hh : Room e N h a l (H+1+1) x W p :=
    ⟨hpow.le.trans hl,hpow.le.trans hr,
      (Nat.mul_lt_mul_of_pos_right (exp_lt hpow) hx).trans_le ht,
      (Nat.mul_le_mul_right _ (exp_le hpow.le)).trans hw⟩
  obtain ⟨M,D,hm,hg,ht'⟩ := f.next hH hs hp ha g t hh
  rw [mul_one] at hm
  have ht'' : Shifts S (1+2) D x (1+M) (initial x M) := by
    have he : translated P (M*x) = initial x M := by
      funext i
      simp only [translated,P,initial]
      apply propext
      constructor
      · rintro (h|⟨j,h,rfl⟩) <;> omega
      · rintro (rfl|rfl|rfl|rfl)
        · exact .inl (.inl rfl)
        · exact .inl (.inr rfl)
        · exact .inr ⟨0,.inl rfl,by omega⟩
        · exact .inr ⟨x,.inr rfl,rfl⟩
    rwa [he] at ht'
  exact (f.iterate hH hs hp hx hx' (ha.trans (budget_le f.lpos _ _)) hg ht''
    hh.next (Layers.start hx hm) (by omega)).mono (by unfold depth; omega) le_rfl

end Pivot

end ShortGCD.Acceleration
