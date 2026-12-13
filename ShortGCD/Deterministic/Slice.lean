module

public import ShortGCD.Deterministic.Light
public import ShortGCD.Deterministic.Segment

@[expose] public section

/-! # Parameters of a finite initialization

The allowance `k` is at least the requested coefficient bound.
All operations used to set the window width are elementary.
Only the analysis uses these numbers.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset GreedyProbe
open scoped Classical

variable {e : ℕ → ℕ} {i j n k h K p t N : ℕ}

def stride (k : ℕ) := 10000 * k^2
def reach (k : ℕ) := 2^(300*k)
def boxes (k : ℕ) := 2^(reach k ^ 2)
def width (k : ℕ) := stride k ^ (10 * boxes k + 20)

lemma width_elementary : Elementary width := by
  have h₁ : Elementary stride := (Elementary.const _).mul (Elementary.identity.pow (.const 2))
  have h₂ : Elementary reach := (Elementary.const 2).pow ((Elementary.const 300).mul .identity)
  have h₃ : Elementary boxes := (Elementary.const 2).pow (h₂.pow (.const 2))
  exact h₁.pow (((Elementary.const 10).mul h₃).add (.const 20))

lemma stride_big (_hk : 0 < k) : 10000*k ≤ stride k := by
  unfold stride
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

lemma stride_pos (hk : 0 < k) : 0 < stride k := lt_of_lt_of_le (by positivity) (stride_big hk)

lemma reach_pos (k : ℕ) : 0 < reach k := by unfold reach; positivity
lemma boxes_pos (k : ℕ) : 0 < boxes k := by unfold boxes; positivity

lemma reach_big (hk : 4 ≤ k) : stride k ≤ reach k := by
  have h₁ : 10000 ≤ 2^14 := by decide
  have h₂ := Nat.mul_le_mul h₁ (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : k ≤ 2^k) 2)
  rw [← pow_mul,← pow_add] at h₂
  exact h₂.trans (exp_le (by omega))

lemma width_big (hk : 4 ≤ k) : stride k * reach k ≤ width k := by
  have hp := stride_big (show 0 < k by omega)
  have ha := reach_pos k
  have hr : reach k ≤ boxes k :=
    (Nat.le_self_pow (n:=2) (by decide) (reach k)).trans Nat.lt_two_pow_self.le
  have hl : reach k ≤ stride k ^ boxes k :=
    (hr.trans Nat.lt_two_pow_self.le).trans
      (Nat.pow_le_pow_left (show 2 ≤ stride k by omega) _)
  have hq := Nat.mul_le_mul_left (stride k) hl
  rw [← pow_succ'] at hq
  exact hq.trans (Nat.pow_le_pow_right (by omega) (by omega))

def front (e : ℕ → ℕ) (h i : ℕ) := e (h+i)
def back (e : ℕ → ℕ) (h i : ℕ) := e (h+1-i)
def past (e : ℕ → ℕ) (h i : ℕ) := bits e (h-1-i)

structure Slice (e : ℕ → ℕ) (N k h : ℕ) : Prop where
  seg : Segment e (N+1)
  large : 4 ≤ k
  before : width k + 2 ≤ h
  after : h + (width k + 2) < N
  forward : Light (bits (front e h)) k (width k)
  backward : Light (past e h) k (width k)

def sampleSize (K t : ℕ) := extent (fun x => width (4*x)) K t

lemma sample_height {v : ℕ → ℕ} (hv : LinearHeight v) (C : ℕ) :
    LinearHeight (fun j => sampleSize (v j) (C*(j+1))) :=
  extent_height (width_elementary.comp ((Elementary.const 4).mul .identity)) hv C

lemma choose_slice (hk : 0 < K) (hkp : 2*p ≤ K) (ht : 2*p < 2^t)
    (hN : sampleSize K t = N) (s : Segment e (N+1)) (hd : mass (bits e) N ≤ p*N) :
    ∃ k h, K ≤ k ∧ Slice e N k h := by
  obtain ⟨L,h,hl,_,ha,hb,hc,he⟩ :=
    two_sided (fun x => width (4*x)) hk hkp ht hN (fun j _ => bits_pos e j) hd
  refine ⟨4*L,h,by omega,s,by omega,ha,hb,?_,he⟩
  have heq : bits (front e h) = fun i => bits e (h+i) := by
    funext i
    simp only [bits,digit,front,Nat.add_assoc]
  rwa [heq]

namespace Slice

variable (s : Slice e N k h)
include s

lemma pos : 0 < k := by have := s.large; omega

lemma enough : stride k * reach k ≤ width k := width_big s.large

lemma space : 10000*k ≤ width k :=
  (stride_big s.pos).trans ((Nat.le_mul_of_pos_right _ (reach_pos k)).trans s.enough)

lemma front_segment : Segment (front e h) (width k+1) where
  pos i hi := s.seg.pos _ (by have := s.after; omega)
  desc i hi := by
    simpa only [front,Nat.add_assoc] using s.seg.desc (h+i) (by have := s.after; omega)
  step i hi := by
    simpa only [front,Nat.add_assoc] using s.seg.step (h+i) (by have := s.after; omega)

lemma front_bound (hi : i ≤ width k) : front e h 0 ≤ 2^(k*i) * front e h i :=
  ratio_of_bits s.front_segment (Nat.zero_le i) (by omega)
    (by simpa using s.forward.bound i hi)

lemma lower (hi : i ≤ width k) : front e h 2 ≤ 2^(k*i) * front e h i :=
  (s.front_segment.mono (Nat.zero_le _) (by have := s.space; have := s.pos; omega)).trans
    (s.front_bound hi)

lemma past_sum (hi : i ≤ width k) :
    mass (bits e) (h-i) + mass (past e h) i = mass (bits e) h :=
  mass_reverse _ (by have := s.before; omega)

lemma first : bits e h ≤ k := by
  have h₀ := s.forward.bound 1 (by have := s.space; have := s.pos; omega)
  simpa only [mass_succ,mass_zero,zero_add,mul_one,bits,digit,front,
    Nat.add_zero,Nat.add_assoc] using h₀

lemma back_upper (hi : i ≤ width k) :
    back e h i ≤ 2^(k*(i+1)) * front e h 1 := by
  have ha := s.before
  have hb := s.after
  apply ratio_of_bits s.seg (by omega) (by omega)
  have := s.past_sum hi
  have := s.backward.bound i hi
  have := mass_mono (bits e) (show h-i ≤ h+1-i by omega)
  have := s.first
  rw [mass_succ,Nat.mul_succ]
  omega

end Slice

end ShortGCD.Deterministic.Initialization
