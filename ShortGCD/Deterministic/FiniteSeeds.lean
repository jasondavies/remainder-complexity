module

public import ShortGCD.Deterministic.Delivery
public import ShortGCD.Deterministic.Lift

@[expose] public section

/-! # Quantitative seeds on an integer segment

This construction gives a direct polynomial bound in the length
of the selected prefix. The time bound, the height allowance for
cleanup and the guard on every divisor are all uniform.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open TailProgram (inputs)
open scoped Classical

variable {e : ℕ → ℕ} {a b k h N C Y x y i j z M L d r : ℕ} {ms : List ℕ}

def wordTime (N : ℕ) := 4*((N+1)+(N+1)+1) + 4*(N+1+2)*N + 1
def cleanBits (N : ℕ) := 36*N + (1+N*(N+1))
def requirement (N : ℕ) := wordTime N + cleanBits N

lemma requirement_elementary : Elementary requirement := by
  have hi := Elementary.identity
  have hs := hi.add (.const 1)
  have hw : Elementary wordTime :=
    (((Elementary.const 4).mul ((hs.add hs).add (.const 1))).add
      (((Elementary.const 4).mul (hs.add (.const 2))).mul hi)).add (.const 1)
  exact hw.add (((Elementary.const 36).mul hi).add ((Elementary.const 1).add (hi.mul hs)))

lemma release (hz : z ≤ Y) (hd : d < Y) :
    Plan z (live a b Y x y d) 1 {d} := by
  have h₀ := live_card a b Y x y d
  have h₁ := Plan.rem (S:=live a b Y x y d) (x:=Y+d) (by omega)
    (by simp [live]) (by simp [live]) hz
  rw [Nat.add_mod_left,Nat.mod_eq_of_lt hd] at h₁
  exact h₁.finish (by simp)

lemma divides (h : Available a b z r x) (h₀ : b ≤ a) (hz : 0 < z) :
    Nat.gcd a b ∣ x := by
  obtain ⟨w,i,_,hg,rfl⟩ := h
  exact (run_linear (a:=a) (b:=b) (H:=1) (s:=inputs 22 a b)
    (by intro j; unfold inputs; split <;> [exact Linear.right _ _;exact Linear.left _ _])
    (by intro j; unfold inputs; split <;> omega)
    (Nat.le_mul_of_pos_right a hz) hg i).1.dvd

lemma test_bound (r : ℕ) : r ≤ testBits r := by
  have hl := Nat.le_mul_of_pos_right (r+1) (show 0 < 2^r by positivity)
  exact (show r ≤ (r+1)*2^r+3 by omega).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))

namespace Slice

local notation "V" => front e h
local notation "U" => front e h 2

variable (s : Slice e N k h) (hz : Protected e N k h z)
include s

lemma width_le : width k ≤ N := by have := s.after; omega

lemma cluster_bound (c : Cluster e k h C x y) (hm : M ≤ cap k) :
    Nat.gcd (M*x) (M*y) ≤ 2^cleanBits N * Nat.gcd (e 0) (e 1) := by
  rw [Nat.gcd_mul_left]
  refine (Nat.mul_le_mul hm c.bound).trans ?_
  rw [cap,← mul_assoc,← pow_add]
  have hn := s.width_le
  have hk : k ≤ N := by have := s.space; omega
  have ht := Nat.mul_le_mul hk (show width k + 1 ≤ N+1 by omega)
  exact Nat.mul_le_mul_right _ (exp_le (by unfold cleanBits; omega))

include hz

lemma produce (c : Cluster e k h C x y) (hr : Route V k C Y ms)
    (hm : M ≤ cap k) (ht : 2*k ≤ ms.count M)
    (hi : i ≤ k) (hj : j ≤ k) :
    Available (e 0) (e 1) z (wordTime N) (i*(M*x)+j*(M*y)) := by
  have hu : C ≤ U := by
    obtain ⟨a,_,ha⟩ := c.center
    rw [← ha]
    exact (s.res_lt a).le
  have hc := s.initial_high c.high
  have hY := s.route_high hr hc
  have ha := amount_le hi hj c.ordered s.budget_lower hm
  have hd : amount M x y i j < Y :=
    ha.trans_lt ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (limit_pos k) (by decide : 13 ≤ 55))).trans_lt
      (margin_room s.large c.tiny hY))
  have h₀ := s.begin_plan hz c
  have h₁ := s.deliver hz hr hc c.tiny c.ordered (d:=0) (i:=i) (j:=j) (M:=M)
    (by omega) (by simpa using ha)
  rw [zero_add] at h₁
  have h₂ := release (a:=e 0) (b:=e 1) (x:=x) (y:=y) (hz.le s.large hY) hd
  have hn := (s.route_length hr hu c.high).trans ((fee_bound s.large).trans s.width_le)
  have hp := ((h₀.trans h₁).trans h₂).cost (show _ ≤ wordTime N by
    unfold wordTime
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _) _)
  exact hp.available (mem_singleton_self _)

theorem seeds (hp : 0 < z) (hr : requirement N ≤ r) (hb : L ≤ k) :
    Seeds (e 0) (e 1) z r L := by
  obtain ⟨C,x,y,c⟩ := s.cluster
  have hu : C ≤ U := by
    obtain ⟨i,_,hi⟩ := c.center
    rw [← hi]
    exact (s.res_lt i).le
  obtain ⟨Y,ms,M,hroute,hM,hm,ht⟩ := s.repeated hu c.high
  have gen {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) := s.produce hz c hroute hm ht hi hj
  have hd : z ≤ y := Nat.le_of_mul_le_mul_left (hz.scale.trans c.lower) (by positivity)
  have h₁ : z ≤ M*y := hd.trans (Nat.le_mul_of_pos_left _ hM)
  have hk := s.pos
  unfold requirement at hr
  refine ⟨M*x,M*y,h₁,hp.trans_le h₁,Nat.mul_lt_mul_of_pos_left c.ordered hM,?_,?_⟩
  · have hab : e 1 ≤ e 0 := (s.seg.desc 0 (by omega)).le
    have hx : Nat.gcd (e 0) (e 1) ∣ M*x := by
      simpa using divides (gen (i:=1) (j:=0) hk (Nat.zero_le _)) hab hp
    have hy : Nat.gcd (e 0) (e 1) ∣ M*y := by
      simpa using divides (gen (i:=0) (j:=1) (Nat.zero_le _) hk) hab hp
    have hg := Nat.gcd_pos_of_pos_right (M*x) (hp.trans_le h₁)
    obtain ⟨he,hl⟩ := finish_cost (s.seg.pos 0 (by omega)) hg
      (Nat.dvd_gcd hx hy) (s.cluster_bound c hm)
    have := test_bound r
    exact ⟨he,by omega⟩
  · intro i j hi hj _
    obtain ⟨w,t,hw,hg,he⟩ := gen (hi.trans hb) (hj.trans hb)
    exact ⟨w,t,by omega,hg,he⟩

end Slice

end ShortGCD.Deterministic.Initialization
