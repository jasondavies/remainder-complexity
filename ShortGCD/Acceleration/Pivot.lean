module

public import ShortGCD.Deterministic.Segment

@[expose] public section

/-! # Geometry of a cut in a Euclidean segment

The coordinate of an entry is the integer part of its base-two
logarithm. The difference of coordinates measures the length of
an interval and is additive even at edges of length zero.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {k l i j n h N x y z a b t : ℕ}


def lg (x : ℕ) := Nat.log 2 x

lemma lg_pow (ht : 2^t ≤ x) : t ≤ lg x :=
  Nat.le_log_of_pow_le (by decide) ht

lemma lg_mono (h : x ≤ y) : lg x ≤ lg y := Nat.log_mono_right h

lemma pow_lg (h : 0 < x) : 2^lg x ≤ x := Nat.pow_log_le_self _ h.ne'

lemma pow_lg_succ (x : ℕ) : x < 2^(lg x+1) := Nat.lt_pow_succ_log_self (by decide) _

lemma lg_lt (h : x < 2^t) (ht : 0 < t) : lg x < t := by
  by_cases hx : x = 0
  · simpa [lg,hx]
  exact lt_exponent ((pow_lg (Nat.pos_of_ne_zero hx)).trans_lt h)

lemma lg_shift (t : ℕ) (hx : 0 < x) : lg (2^t*x) = lg x+t := by
  have h₁ : 2^(lg x+t) ≤ 2^t*x := by
    rw [add_comm,pow_add]
    exact Nat.mul_le_mul_left _ (pow_lg hx)
  have h₂ : 2^t*x < 2^(lg x+t+1) := by
    rw [add_comm (lg x),add_assoc,pow_add]
    exact Nat.mul_lt_mul_of_pos_left (pow_lg_succ _) (by positivity)
  have := lg_pow h₁
  have := lg_lt h₂ (by omega)
  omega

lemma lg_upper (hy : 0 < y) (h : lg x < lg y + t) : x < 2^t*y :=
  lt_of_not_ge fun hf => by have := lg_mono hf; rw [lg_shift _ hy] at this; omega

lemma lg_lower (hy : 0 < y) (h : lg y + t < lg x) : 2^t*y < x :=
  lt_of_not_ge fun hf => by have := lg_mono hf; rw [lg_shift _ hy] at this; omega

def edge (e : ℕ → ℕ) (i : ℕ) := lg (e i) - lg (e (i+1))
def left (e : ℕ → ℕ) (h i : ℕ) := lg (e i) - lg (e h)
def right (e : ℕ → ℕ) (h i : ℕ) := lg (e h) - lg (e i)

lemma shrink_lg (s : Segment e N) (hi : i ≤ j) (hj : j ≤ N) :
    lg (e j) ≤ lg (e i) := lg_mono (s.mono hi hj)

lemma pair_lg (s : Segment e N) (hi : i+2 ≤ N) :
    lg (e (i+2)) + 1 ≤ lg (e i) := by
  rw [← lg_shift 1 (s.pos _ hi),pow_one]
  exact lg_mono (s.half i hi)

lemma pair_edge (s : Segment e N) (hi : i+2 ≤ N) : 1 ≤ edge e i + edge e (i+1) := by
  have := pair_lg s hi
  unfold edge
  rw [show i+1+1 = i+2 by omega]
  omega

structure Pivot (e : ℕ → ℕ) (N h k l : ℕ) : Prop where
  seg : Segment e N
  loc : h ≤ N
  large : 1024 ≤ l
  size : l ≤ k
  back : ∀ i < h, edge e i ≤ k + l*(k+left e h (i+1))
  front : ∀ i, h ≤ i → i < N → edge e i ≤ k + l*(k+right e h i)


theorem budget_mono (hl : 0 < l) (h : i ≤ j) : a*l^i ≤ a*l^j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl h)

lemma increase (hl : 1024 ≤ l) (h : i < j) : 1024*(a*l^i) ≤ a*l^j := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ hl).trans (by
    rw [mul_assoc,← pow_succ]
    exact budget_mono (by omega) h)

lemma budget_le (hl : 0 < l) (a j : ℕ) : a ≤ a*l^j :=
  Nat.le_mul_of_pos_right _ (by positivity)

lemma basic_step (hl : 1024 ≤ l) (ha : k ≤ a) (hx : x ≤ a)
    (hy : y ≤ x + (k+l*(k+x))) : y ≤ a*l^2 := by
  have h₁ := Nat.mul_le_mul_left l (show k+x ≤ 2*a by omega)
  have h₂ := Nat.mul_le_mul_left a hl
  have h₃ := Nat.mul_le_mul_left (a*l) hl
  rw [mul_left_comm l 2,mul_comm l a] at h₁
  rw [sq,← mul_assoc]
  omega

namespace Pivot

variable (p : Pivot e N h k l)
include p

lemma kpos : 0 < k := by have := p.size; have := p.large; omega
lemma lpos : 0 < l := by have := p.large; omega
lemma apos (ha : k ≤ a) : 0 < a := p.kpos.trans_le ha

lemma back_step (ha : k ≤ a) (hi : i < h) (hc : left e h (i+1) ≤ a) :
    left e h i ≤ a*l^2 := by
  refine basic_step p.large ha hc ?_
  exact le_trans (show left e h i ≤ left e h (i+1)+edge e i by unfold left edge; omega)
    (Nat.add_le_add_left (p.back i hi) _)

lemma front_step (ha : k ≤ a) (hi : h ≤ i) (hj : i < N) (hc : right e h i ≤ a) :
    right e h (i+1) ≤ a*l^2 := by
  refine basic_step p.large ha hc ?_
  exact le_trans (show right e h (i+1) ≤ right e h i+edge e i by unfold right edge; omega)
    (Nat.add_le_add_left (p.front i hi hj) _)

lemma back_iter (ha : k ≤ a) (hi : i ≤ h) (hc : left e h i ≤ a)
    (t : ℕ) (ht : t ≤ i) : left e h (i-t) ≤ a*l^(2*t) := by
  induction t with
  | zero => simpa using hc
  | succ t ih =>
    have h₀ := ih (by omega)
    rw [show 2*(t+1) = 2*t+2 by omega,pow_add,← mul_assoc]
    apply p.back_step (ha.trans (budget_le p.lpos _ _)) (by omega)
    rwa [show i-(t+1)+1 = i-t by omega]


lemma behind (ha : k ≤ a) (hL : a*l^8 ≤ left e h 0) :
    ∃ i, i+2 < h ∧ a < left e h (i+2) ∧ left e h i ≤ a*l^6 := by
  have h₀ := p.apos ha
  have h₁ := increase (a:=a) p.large (show 0 < 8 by decide)
  simp only [pow_zero,mul_one] at h₁
  have hh : ∃ j, a < left e h (h-j) :=
    ⟨h,by rw [Nat.sub_self]; omega⟩
  let j := Nat.find hh
  have hj : a < left e h (h-j) := Nat.find_spec hh
  have hj' : 0 < j := by
    by_contra! he
    rw [show j = 0 by omega,Nat.sub_zero,left,Nat.sub_self] at hj
    omega
  have he : j ≤ h := Nat.find_min' hh (by rw [Nat.sub_self]; omega)
  let z := h-j
  have hz : left e h (z+1) ≤ a := by
    have := Nat.find_min hh (show j-1 < j by omega)
    rwa [show h-(j-1) = z+1 by unfold z; omega,not_lt] at this
  have hz' : 2 ≤ z := by
    by_contra! hf
    have hv := p.back_iter ha (i:=z+1) (by unfold z; omega) hz (z+1) le_rfl
    rw [Nat.sub_self] at hv
    have hp := increase (a:=a) p.large (show 2*(z+1) < 8 by omega)
    omega
  refine ⟨z-2,?_,?_,?_⟩
  · unfold z at *; omega
  · rwa [Nat.sub_add_cancel hz']
  · have hv := p.back_iter ha (i:=z+1) (by unfold z; omega) hz 3 (by omega)
    rwa [show z+1-3=z-2 by omega] at hv

lemma ahead (ha : k ≤ a) (hR : a*l^6 ≤ right e h N) :
    ∃ j, h < j ∧ j+1 ≤ N ∧ 2^a*e j < e h ∧ e h ≤ 2^(a*l^6)*e (j+1) := by
  have h₀ := p.apos ha
  have h₁ := increase (a:=a) p.large (show 0 < 6 by decide)
  simp only [pow_zero,mul_one] at h₁
  have hh : ∃ j, a < right e h j := ⟨N,by omega⟩
  let j := Nat.find hh
  have hj : a < right e h j := Nat.find_spec hh
  have hj' : j ≤ N := Nat.find_min' hh (by omega)
  have hl : h < j := by
    by_contra! hf
    have := shrink_lg p.seg hf p.loc
    unfold right at hj
    omega
  have hm : right e h (j-1) ≤ a :=
    le_of_not_gt (Nat.find_min hh (show j-1 < j by omega))
  have hu := p.front_step ha (by omega) (by omega) hm
  rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at hu
  have hn := increase (a:=a) p.large (show 2 < 6 by decide)
  have ht : j+1 ≤ N := by
    by_contra! hf
    rw [show j = N by omega] at hu
    omega
  have hr := p.front_step (ha.trans (budget_le p.lpos _ _)) hl.le ht hu
  rw [mul_assoc,← pow_add] at hr
  have hs := increase (a:=a) p.large (show 2+2 < 6 by decide)
  refine ⟨j,hl,ht,lg_lower (p.seg.pos _ hj') ?_,(lg_upper (p.seg.pos _ ht) ?_).le⟩
  · unfold right at hj; omega
  · unfold right at hr; omega

end Pivot

end ShortGCD.Acceleration
