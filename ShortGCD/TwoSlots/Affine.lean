module

public import Mathlib

@[expose] public section

/-! # Affine data for a two-register path

A form has value `c*a + d*b`. With the first input held fixed, its second
coefficient is the slope. The smaller register has nonzero slope. A reload
of the smaller input needs a separate check when its quotient is one.
-/

namespace ShortGCD.TwoSlots

open Finset

structure Form where
  c : ℤ
  d : ℤ

def left : Form := ⟨1,0⟩
def right : Form := ⟨0,1⟩
def next (X Y : Form) (q : ℕ) : Form :=
  ⟨X.c-q*Y.c,X.d-q*Y.d⟩

def Form.val (X : Form) (a b : ℕ) : ℤ := X.c*a + X.d*b

structure Fits (a b x y : ℕ) (X Y : Form) : Prop where
  ordered : b < a
  pos : 0 < y
  bound : y ≤ b
  sep : y < x
  top : x ≤ a
  first : X.val a b = x
  second : Y.val a b = y
  slope : Y.d ≠ 0
  ratio : |X.d| ≤ 2*|Y.d|
  sign : 0 < X.d*Y.d → |X.d| ≤ |Y.d| ∧ (2*y ≤ x ∨ 2*|X.d| ≤ |Y.d|)

variable {a b x y q : ℕ} {X Y : Form}

lemma start (ha : b < a) (hb : 0 < b) : Fits a b a b left right :=
  ⟨ha,hb,le_rfl,ha,le_rfl,by simp [Form.val,left],by simp [Form.val,right],
    by simp [right],by simp [left,right],by simp [left]⟩

namespace Fits

lemma quot (h : Fits a b x y X Y) (hq : x/y = q) : 1 ≤ q := by
  subst q
  exact Nat.div_pos h.sep.le h.pos

lemma reduced (h : Fits a b x y X Y) (hq : x/y = q) :
    (next X Y q).val a b = (x%y : ℕ) := by
  have e : (x : ℤ) = ↑(x%y) + y*(q:ℤ) := by
    subst q
    exact_mod_cast (Nat.mod_add_div x y).symm
  rw [show (next X Y q).val a b = X.val a b - q*Y.val a b by
    simp only [Form.val,next]; ring,h.first,h.second,e]
  ring

lemma upper (h : Fits a b x y X Y) (hq : x/y = q) :
    |(next X Y q).d| ≤ 3*(q:ℤ)*|Y.d| := by
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast h.quot hq
  apply (abs_sub ..).trans
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
  nlinarith only [h.ratio,mul_le_mul_of_nonneg_right hq' (abs_nonneg Y.d)]

lemma control (h : Fits a b x y X Y) (hq : x/y = q) :
    (q:ℤ)*|Y.d| ≤ 2*|(next X Y q).d| ∧
    Y.d*(next X Y q).d < 0 ∧
    (0 < X.d*(next X Y q).d → |X.d| ≤ |(next X Y q).d|) := by
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast h.quot hq
  have hY := h.slope
  have hr : 0 < X.d*Y.d → 2*|X.d| ≤ (q:ℤ)*|Y.d| := by
    intro hs
    obtain ⟨hu,hv|hv⟩ := h.sign hs
    · have hq2 : (2 : ℤ) ≤ q := by
        exact_mod_cast ((Nat.le_div_iff_mul_le h.pos).mpr hv).trans_eq hq
      exact (mul_le_mul_of_nonneg_left hu (by decide : (0:ℤ) ≤ 2)).trans
        (mul_le_mul_of_nonneg_right hq2 (abs_nonneg _))
    · exact hv.trans (le_mul_of_one_le_left (abs_nonneg _) hq')
  simp only [next]
  rcases lt_or_gt_of_ne hY with hy | hy
  · have hneg : (q:ℤ)*Y.d < 0 := mul_neg_of_pos_of_neg (by omega) hy
    have le : 2*X.d ≥ (q:ℤ)*Y.d := by
      by_cases hX : X.d < 0
      · have hl := hr (mul_pos_of_neg_of_neg hX hy)
        rw [abs_of_neg hX,abs_of_neg hy,mul_neg,mul_neg] at hl
        omega
      omega
    have hp : 0 < X.d - (q:ℤ)*Y.d := by omega
    rw [abs_of_neg hy,abs_of_pos hp,mul_neg]
    refine ⟨by omega,mul_neg_of_neg_of_pos hy hp,fun hs => ?_⟩
    rw [abs_of_pos (pos_of_mul_pos_left hs hp.le)]
    omega
  · have hpos : 0 < (q:ℤ)*Y.d := mul_pos (by omega) hy
    have le : 2*X.d ≤ (q:ℤ)*Y.d := by
      by_cases hX : 0 < X.d
      · have hl := hr (mul_pos hX hy)
        rwa [abs_of_pos hX,abs_of_pos hy] at hl
      omega
    have hn : X.d - (q:ℤ)*Y.d < 0 := by omega
    rw [abs_of_pos hy,abs_of_neg hn]
    refine ⟨by omega,mul_neg_of_pos_of_neg hy hn,fun hs => ?_⟩
    have hX : X.d < 0 := lt_of_not_ge fun hn' => hs.not_ge (mul_nonpos_of_nonneg_of_nonpos hn' hn.le)
    rw [abs_of_neg hX]
    omega

lemma lower (h : Fits a b x y X Y) (hq : x/y = q) :
    |Y.d| ≤ 2*|(next X Y q).d| :=
  (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast h.quot hq)).trans
    (h.control hq).1

lemma live (h : Fits a b x y X Y) (hq : x/y = q) :
    (next X Y q).d ≠ 0 := by
  have hl := (h.control hq).2.1
  intro e
  rw [e,mul_zero] at hl
  omega

lemma euclid (h : Fits a b x y X Y) (hq : x/y = q) (hp : 0 < x%y) :
    Fits a b y (x%y) Y (next X Y q) :=
  ⟨h.ordered,hp,(Nat.mod_lt x h.pos).le.trans h.bound,Nat.mod_lt x h.pos,
    h.sep.le.trans h.top,h.second,h.reduced hq,h.live hq,h.lower hq,
    fun h' => False.elim (lt_asymm h' (h.control hq).2.1)⟩

lemma pierce (h : Fits a b x y X Y) (hq : x/y = q) (hp : 0 < x%y) :
    Fits a b x (x%y) X (next X Y q) := by
  have hl : 2*(x%y) ≤ x := by
    have he := Nat.mod_add_div x y
    have hv := (Nat.le_mul_of_pos_right y (Nat.div_pos h.sep.le h.pos))
    have hs := Nat.mod_lt x h.pos
    omega
  refine ⟨h.ordered,hp,(Nat.mod_lt x h.pos).le.trans h.bound,(Nat.mod_lt x h.pos).trans h.sep,
    h.top,h.first,h.reduced hq,h.live hq,?_,fun e => ⟨(h.control hq).2.2 e,.inl hl⟩⟩
  by_cases e : 0 < X.d*(next X Y q).d
  · linarith [(h.control hq).2.2 e,abs_nonneg X.d]
  have hsign : 0 < X.d*Y.d ∨ X.d = 0 := by
    have hh := (h.control hq).2.1
    rcases mul_neg_iff.mp hh with ⟨p,r⟩|⟨r,p⟩
    · have hx : 0 ≤ X.d := le_of_not_gt fun g => e (mul_pos_of_neg_of_neg g r)
      exact (eq_or_lt_of_le hx).elim (fun he => .inr he.symm) (fun hi => .inl (mul_pos hi p))
    · have hx : X.d ≤ 0 := le_of_not_gt fun g => e (mul_pos g p)
      exact (eq_or_lt_of_le hx).elim .inr (fun hi => .inl (mul_pos_of_neg_of_neg hi r))
  rcases hsign with hx|hx
  · exact (h.sign hx).1.trans (h.lower hq)
  · simp only [hx,abs_zero]
    positivity

lemma originalA (h : Fits a b x y X Y) (hq : x/y = q) (hp : 0 < x%y) :
    Fits a b a (x%y) left (next X Y q) := by
  have hs := (Nat.mod_lt x h.pos).trans_le h.bound
  refine ⟨h.ordered,hp,hs.le,hs.trans h.ordered,le_rfl,by simp [left,Form.val],
    h.reduced hq,h.live hq,?_,by simp [left]⟩
  simp only [left,abs_zero]
  positivity

/-- The unit slope would make the new value congruent to `b` modulo `a`.
No integer strictly between zero and `b` has that property. -/
lemma not_one (h : Fits a b x y X Y) (hq : x/y = q) :
    (next X Y q).d ≠ 1 := by
  intro he
  have hr := h.reduced hq
  rw [Form.val,he,one_mul] at hr
  have hs := (Nat.mod_lt x h.pos).trans_le h.bound
  have ha := h.ordered
  by_cases hc : 0 ≤ (next X Y q).c
  · have := mul_nonneg hc (Int.natCast_nonneg a)
    omega
  · have := mul_le_mul_of_nonneg_right (by omega : (next X Y q).c ≤ -1) (Int.natCast_nonneg a)
    omega

lemma originalB (h : Fits a b x y X Y) (hq : x/y = q) (hp : 0 < x%y) :
    Fits a b b (x%y) right (next X Y q) := by
  have hs := (Nat.mod_lt x h.pos).trans_le h.bound
  refine ⟨h.ordered,hp,hs.le,hs,h.ordered.le,by simp [right,Form.val],
    h.reduced hq,h.live hq,?_,?_⟩
  · have hp' := abs_pos.mpr (h.live hq)
    simp only [right,abs_one]
    omega
  · simp only [right,one_mul,abs_one]
    intro h'
    rw [abs_of_pos h']
    have hne := h.not_one hq
    exact ⟨by omega, .inr (by omega)⟩

end Fits
end ShortGCD.TwoSlots
