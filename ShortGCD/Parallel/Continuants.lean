module

public import ShortGCD.Parallel.Channels

@[expose] public section

/-! # An explicit solution of the dyadic approximation problem
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

/-- Two successive Euclidean remainders and their continuants. -/
structure Frame where
  a : ℕ
  b : ℕ
  p : ℕ
  q : ℕ
  t : ℕ
  u : ℕ

def beginAt (D x : ℕ) : Frame := ⟨D,x,1,0,0,1⟩

def Frame.turn (z : Frame) : Frame :=
  let k := z.a / z.b
  ⟨z.b,z.a % z.b,z.q,z.p+k*z.q,z.u,z.t+k*z.u⟩

structure Tracks (B x : ℕ) (z : Frame) : Prop where
  long : B < z.a
  order : z.b < z.a
  pos : 0 < z.u
  mass : z.a*z.u + z.b*z.t = B^2
  value : z.a*z.q + z.b*z.p = x
  det : Nat.dist (z.u*z.p) (z.t*z.q) = 1

variable {B x k a b p q t u m : ℕ} {z : Frame}

theorem begin_tracks (hb : 1 < B) (hx : x < B^2) : Tracks B x (beginAt (B^2) x) := by
  refine ⟨?_,hx,Nat.zero_lt_one,?_,?_,?_⟩
  · change B < B^2
    nlinarith
  all_goals simp [beginAt,Nat.dist]

theorem combine (a b t u : ℕ) :
    b*(t+(a/b)*u) + a%b*u = a*u + b*t := by
  calc
    _ = (a%b+b*(a/b))*u + b*t := by ring
    _ = _ := by rw [Nat.mod_add_div]

theorem turn_det (p q t u k : ℕ) :
    Nat.dist ((t+k*u)*q) (u*(p+k*q)) = Nat.dist (u*p) (t*q) := by
  rw [add_mul,mul_add u,mul_comm k u,mul_assoc u k q,Nat.dist_add_add_right,Nat.dist_comm]

theorem Tracks.turn (h : Tracks B x z) (hl : B < z.b) : Tracks B x z.turn :=
  ⟨hl,Nat.mod_lt _ (Nat.zero_lt_of_lt hl),by
    have h₁ := Nat.div_pos h.order.le (Nat.zero_lt_of_lt hl)
    exact Nat.add_pos_right _ (Nat.mul_pos h₁ h.pos),
    (combine ..).trans h.mass,(combine ..).trans h.value,(turn_det ..).trans h.det⟩

theorem Tracks.error (h : Tracks B x z) : Nat.dist (z.u*x) (z.q*B^2) = z.b := by
  rw [← h.value,← h.mass,mul_add,mul_add z.q,
    show z.q*(z.a*z.u) = z.u*(z.a*z.q) by ring,Nat.dist_add_add_left,
    mul_left_comm z.u z.b,mul_left_comm z.q z.b,mul_comm z.q z.t,
    Nat.dist_mul_left,h.det,mul_one]

theorem Tracks.den (h : Tracks B x z) : z.u ≤ B := by
  by_contra! hn
  exact (Nat.mul_lt_mul_of_lt_of_lt h.long hn).not_ge
    ((Nat.le_add_right _ (z.b*z.t)).trans (h.mass.trans (sq _)).le)

theorem Tracks.num (h : Tracks B x z) (hb : 1 < B) (hx : x < B^2) (hz : z.b ≤ B) :
    z.q ≤ z.u := by
  by_contra! hn
  have h₁ := Nat.mul_le_mul_right (B^2) (show z.u+1 ≤ z.q from hn)
  rw [Nat.succ_mul] at h₁
  have h₂ := Nat.mul_le_mul_left z.u hx.le
  have h₃ := Nat.dist_tri_right (z.u*x) (z.q*B^2)
  rw [h.error] at h₃
  have : B < B^2 := by nlinarith
  omega

theorem Tracks.active (h : Tracks B x z) (hx : x < B^2) (hl : B < z.b) :
    z.a ≤ B^2 ∧ z.b ≤ B^2 ∧ z.p ≤ B^2 ∧ z.q ≤ B^2 ∧
    z.t ≤ B^2 ∧ z.u ≤ B^2 ∧ z.a / z.b ≤ B^2 := by
  have ha := (Nat.le_mul_of_pos_right _ h.pos).trans
    ((Nat.le_add_right _ _).trans h.mass.le)
  have hp := Nat.zero_lt_of_lt hl
  have hq := hp.trans h.order
  have hu := h.value.trans_lt hx
  exact ⟨ha,h.order.le.trans ha,(Nat.le_mul_of_pos_left _ hp).trans
    ((Nat.le_add_left _ _).trans hu.le),(Nat.le_mul_of_pos_left _ hq).trans
    ((Nat.le_add_right _ _).trans hu.le),(Nat.le_mul_of_pos_left _ hp).trans
    ((Nat.le_add_left _ _).trans h.mass.le),(Nat.le_mul_of_pos_left _ hq).trans
    ((Nat.le_add_right _ _).trans h.mass.le),(Nat.div_le_self ..).trans ha⟩

def solve (B : ℕ) : ℕ → Frame → Frame
  | 0,z => z
  | k+1,z => if z.b ≤ B then z else solve B k z.turn

theorem half_step (hb : 0 < b) (ha : b < a) : 2*(a%b) ≤ a := by
  have hh := Nat.mod_add_div a b
  have hf := Nat.mod_lt a hb
  have ht := Nat.le_mul_of_pos_right b (Nat.div_pos ha.le hb)
  omega

theorem Tracks.stops (h : Tracks B x z) (ha : z.a ≤ 2^k) :
    Tracks B x (solve B (2*k) z) ∧ (solve B (2*k) z).b ≤ B := by
  induction k generalizing z with
  | zero =>
    rw [pow_zero] at ha
    exact ⟨h,by change z.b ≤ B; have := h.order; omega⟩
  | succ k ih =>
    rw [Nat.mul_succ,solve]
    by_cases hb : z.b ≤ B
    · simp only [ite_eq_left hb]
      exact ⟨h,hb⟩
    rw [ite_eq_right hb,solve]
    have h' := h.turn (lt_of_not_ge hb)
    by_cases hc : z.turn.b ≤ B
    · simp only [ite_eq_left hc]
      exact ⟨h',hc⟩
    rw [ite_eq_right hc]
    apply ih (h'.turn (lt_of_not_ge hc))
    change z.a % z.b ≤ 2^k
    rw [pow_succ] at ha
    have := half_step (by omega) h.order
    omega

def answer (m x : ℕ) : ℕ × ℕ :=
  let z := solve (2^m) (4*m) (beginAt (2^(2*m)) x)
  (z.q,z.u)

theorem answer_close (hx : x < 2^(2*m)) : Close m x (answer m x).1 (answer m x).2 := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [show x = 0 by norm_num at hx; omega]
    exact ⟨by decide,by decide,by decide,by decide⟩
  have hb : 1 < 2^m := one_lt_pow₀ (by decide) hm.ne'
  have he : 2^(2*m) = (2^m)^2 := by rw [mul_comm 2,pow_mul]
  rw [he] at hx
  obtain ⟨h,h'⟩ := (begin_tracks hb hx).stops he.ge
  unfold answer
  rw [he,show 4*m = 2*(2*m) by omega]
  refine ⟨(h.num hb hx h').trans h.den,h.den,h.pos,?_⟩
  rw [he]
  exact h.error.trans_le h'

end ShortGCD.Parallel
