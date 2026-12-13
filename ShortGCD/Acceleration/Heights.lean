module

public import ShortGCD.Acceleration.Potential
public import ShortGCD.Deterministic.Window

@[expose] public section

/-! # Coefficient growth and the reserve

A bound on the height of a Euclidean entry telescopes along the
segment. Conversely, any positive linear combination with sufficiently
small signed coefficients is at least a prescribed later entry.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

variable {S : ℕ → Prop} {e : ℕ → ℕ} {N i j t a b H X Y m u x y d : ℕ}


theorem linear_pair (s : Segment e N) (hj : j+1 ≤ N) :
    ∃ H, H * e j ≤ 2^j * e 0 ∧
      Linear (e 0) (e 1) H (e j) ∧ Linear (e 0) (e 1) H (e (j+1)) := by
  induction j with
  | zero => exact ⟨1,by simp,Linear.left ..,Linear.right ..⟩
  | succ j ih =>
    obtain ⟨H,hH,hl,hr⟩ := ih (by omega)
    let q := e j / e (j+1)
    have h₁ : (q+1)*e (j+1) ≤ 2*e j := by
      have hq : q*e (j+1) ≤ e j := Nat.div_mul_le_self ..
      have := s.desc j (by omega)
      rw [Nat.succ_mul]
      omega
    refine ⟨(q+1)*H,?_,hr.mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),?_⟩
    · rw [mul_comm (q+1),mul_assoc,pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left H h₁).trans
        (by rw [mul_left_comm]; exact Nat.mul_le_mul_left 2 hH)
    · rw [s.step j hj]
      exact hl.rem hr le_rfl

theorem linear_entry (s : Segment e N) (hi : i ≤ j) (hj : j ≤ N)
    (ht : e 0 ≤ 2^t * e j) :
    Linear (e 0) (e 1) (2^(j+t)) (e i) := by
  cases i with
  | zero => exact (Linear.left ..).mono (Nat.one_le_pow _ 2 (by omega))
  | succ i =>
    obtain ⟨H,hm,-,hh⟩ := linear_pair s (j:=i) (by omega)
    apply hh.mono
    apply Nat.le_of_mul_le_mul_right _ (s.pos _ hj)
    rw [pow_add,mul_assoc]
    exact (Nat.mul_le_mul_left H (s.mono (by omega) hj)).trans
      (hm.trans (Nat.mul_le_mul (exp_le (by omega)) ht))

theorem signed_separation (s : Segment e N) (hj : j+1 ≤ N)
    (h : H*e j < e 0) (hx : Linear (e 0) (e 1) H x) (hp : 0 < x) :
    e (j+1) ≤ x := by
  obtain ⟨p,q,hp',hq,he⟩ := hx
  have ht := s.mono (show 1 ≤ j+1 by omega) hj
  have ht' : e 1 < e 0 := s.desc 0 (by omega)
  have hb : q.natAbs * e j < e 0 := (Nat.mul_le_mul_right _ hq).trans_lt h
  have h₂ : 0 < p.natAbs+q.natAbs := by
    by_contra! hf
    rw [show p=0 by omega,show q=0 by omega,zero_mul,zero_mul,zero_add] at he
    omega
  have hs := separate s (Nat.zero_le _) hj h₂ hb
  have hu := Nat.le_mul_of_pos_left (e 1) h₂
  rw [add_mul] at hu
  have hv := Nat.mul_le_mul_left p.natAbs ht'.le
  have hh (c : ℤ) (z : ℕ) : c*z = (↑(c.natAbs*z:ℕ):ℤ) ∨
      c*z = -(↑(c.natAbs*z:ℕ):ℤ) := by
    have hd : (c*(z:ℤ)).natAbs = c.natAbs*z := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
    omega
  rw [show 0+1=1 by rfl] at hs
  unfold Apart at hs
  rcases hh p (e 0) with h|h <;> rcases hh q (e 1) with h'|h' <;>
    rw [h,h'] at he <;> omega

theorem positive_later (s : Segment e N) (hj : 2*(t+1)+1 ≤ N)
    (hx : Linear (e 0) (e 1) (2^t) x) (hp : 0 < x) : e (2*(t+1)+1) ≤ x := by
  apply signed_separation s hj _ hx hp
  exact (Nat.mul_lt_mul_of_pos_right (exp_lt (Nat.lt_succ_self t))
    (s.pos _ (by omega))).trans_le (decay s (i:=0) (by omega) (by omega))

theorem Get.le (hs : ∀ u, S u → u ≤ a) (h : Get S d x) : x ≤ a := by
  induction h with
  | leaf h => exact hs _ h
  | reduce _ _ _ h _ => exact (Nat.mod_le ..).trans h


theorem Get.linear {R z : ℕ} (h : Get S d x)
    (hs : ∀ u, S u → u ≤ a) (hr : a ≤ R*z) (hx : z ≤ x)
    (hl : ∀ u, S u → Linear a b H u) :
    Linear a b ((R+1)^d * H) x := by
  induction h with
  | leaf h => exact (hl _ h).mono (Nat.le_mul_of_pos_left _ (by positivity))
  | @reduce d x y h₁ h₂ hy ih ih' =>
    have hm := Nat.mod_lt x hy
    have hu := (ih (hx.trans (Nat.mod_le ..))).rem (ih' (hx.trans hm.le))
      (show x / y ≤ R by
        apply Nat.le_of_mul_le_mul_right _ hy
        exact (Nat.div_mul_le_self ..).trans
          ((h₁.le hs).trans (hr.trans (Nat.mul_le_mul_left _ (hx.trans hm.le)))))
    rw [pow_succ',mul_assoc]
    exact hu

def Entries (e : ℕ → ℕ) (n x : ℕ) := ∃ i ≤ n, e i = x

theorem Get.window {r : ℕ} (s : Segment e N) (hn : N ≤ 2^r)
    (hr : e 0 ≤ ratio r * e N) (hd : d+2 ≤ r)
    (h : Get (Entries e N) d x) (hx : e N ≤ x) :
    Linear (e 0) (e 1) (2^testBits r) x := by
  have hs : ∀ u, Entries e N u → u ≤ e 0 := by
    rintro u ⟨i,hi,rfl⟩
    exact s.mono (Nat.zero_le _) hi
  have hv : ∀ u, Entries e N u → Linear (e 0) (e 1) ((ratio r+1)^2) u := by
    rintro u ⟨i,hi,rfl⟩
    have h₁ := linear_entry (t:=(r+1)*2^r+2) s hi le_rfl hr
    have h₂ := Nat.le_mul_of_pos_left (2^r) (show 0 < r+1 by omega)
    apply h₁.mono
    rw [sq,pow_add]
    exact Nat.mul_le_mul ((exp_le (by omega : N ≤ (r+1)*2^r+2)).trans (Nat.le_succ _))
      (Nat.le_succ _)
  apply (h.linear hs hr hx hv).mono
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (Nat.succ_pos _) hd).trans (height_le _)

end ShortGCD.Acceleration
