module

public import ShortGCD.Acceleration.Heights

@[expose] public section

/-! # A uniform guard for bounded-depth expressions

An offset with bounded average loss on every prefix allows the
coefficient estimate to be applied repeatedly. The amount of room
needed grows by a constant times the average loss at each step.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {C n N i j H d x y D m : ℕ}


def height (C n d : ℕ) := (n+C*n+1)*(8*C)^d

theorem height_lower (hc : 0 < C) (n d : ℕ) : n+C*n+1 ≤ height C n d :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem height_pos (hc : 0 < C) (n d : ℕ) : 0 < height C n d :=
  lt_of_lt_of_le (Nat.succ_pos _) (height_lower hc n d)

theorem height_next (hc : 0 < C) (n d : ℕ) :
    C*(2*(height C n d+1)+1)+1+height C n d ≤ height C n (d+1) := by
  have h₁ := height_pos hc n d
  have h₂ := Nat.le_mul_of_pos_left (height C n d) hc
  have h₃ := Nat.mul_le_mul_left C (show
    2*(height C n d+1)+1 ≤ 5*height C n d by omega)
  rw [mul_left_comm C 5] at h₃
  have he : height C n (d+1) = 8*(C*height C n d) := by unfold height; rw [pow_succ]; ring
  omega

theorem height_increase (hc : 0 < C) (n d : ℕ) : height C n d ≤ height C n (d+1) :=
  (Nat.le_add_left ..).trans (height_next hc n d)

theorem height_of_get (hc : 0 < C) (s : Window.Bounded C e N)
    (hr : 2*(height C n d+1)+1 ≤ N) (h : Get (Entries e n) d x) :
    Linear (e 0) (e 1) (2^height C n d) x := by
  induction h with
  | @leaf d x h =>
    obtain ⟨i,hi,rfl⟩ := h
    have := height_lower hc n d
    have hn : n ≤ N := by omega
    exact (linear_entry s.toSegment hi hn (s.bound n hn)).mono (exp_le (by omega))
  | @reduce d x y h₁ h₂ hy ih ih' =>
    have hl := height_increase hc n d
    let j := 2*(height C n d+1)+1
    have hj : j ≤ N := by unfold j; omega
    have hh := positive_later s.toSegment hj (ih' hj) hy
    have hu : x ≤ e 0 := h₁.le (by
      rintro u ⟨i,hi,rfl⟩
      have := height_lower hc n d
      exact s.toSegment.mono (Nat.zero_le _) (by omega))
    have hq : x/y ≤ 2^(C*j) := by
      apply Nat.le_of_mul_le_mul_right _ hy
      exact (Nat.div_mul_le_self ..).trans (hu.trans ((s.bound _ hj).trans
        (Nat.mul_le_mul_left _ hh)))
    apply ((ih hj).rem (ih' hj) hq).mono
    have ht : 2^(C*j)+1 ≤ 2^(C*j+1) := by
      rw [pow_succ]
      have : 0 < 2^(C*j) := by positivity
      omega
    refine (Nat.mul_le_mul_right _ ht).trans ?_
    rw [← pow_add]
    exact exp_le (height_next hc n d)


theorem buffer (s : Segment e N) (hi : i + 2*(m+1) ≤ N) :
    2^m*Nat.gcd (e 0) (e 1) < e i := by
  have h₁ : Nat.gcd (e 0) (e 1) ∣ e N := by
    have he := s.gcd (N-1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ N by omega)] at he
    rw [← he]
    exact Nat.gcd_dvd_right ..
  have hp := s.pos N le_rfl
  exact (Nat.mul_le_mul_left (2^m) (Nat.le_of_dvd hp h₁)).trans_lt
    ((Nat.mul_lt_mul_of_pos_right (exp_lt (Nat.lt_succ_self m)) hp).trans_le
      (decay s hi le_rfl))

def EnoughRoom (C n d N : ℕ) := 20*height C n d ≤ N

theorem usable (hc : 0 < C) (s : Window.Bounded C e N) (hs : EnoughRoom C n d N)
    (h : Get (Entries e n) d x) (hx : 0 < x) :
    e N ≤ x ∧ cost (C*n) (Nat.gcd (e 0) (e 1)) < x := by
  unfold EnoughRoom at hs
  have hb := height_lower hc n d
  let i := 2*(height C n d+1)+1
  have hi : i ≤ N := by unfold i; omega
  have hl := positive_later s.toSegment hi (height_of_get hc s hi h) hx
  refine ⟨(s.toSegment.mono hi le_rfl).trans hl,?_⟩
  rw [cost,← two_mul,← pow_succ']
  exact (buffer s.toSegment (i:=i) (by unfold i; omega)).trans_le hl

theorem sample_of_room (hc : 0 < C) (s : Window.Bounded C e N)
    (hs : EnoughRoom C n d N) :
    Sample (Entries e n) e n (C*n) (Nat.gcd (e 0) (e 1)) := by
  unfold EnoughRoom at hs
  have hb := height_lower hc n d
  have hn : n ≤ N := by omega
  refine ⟨⟨fun i hi => s.pos _ (by omega),fun i hi => s.desc _ (by omega),
    fun i hi => s.step _ (by omega)⟩,fun i hi => ⟨_,hi,rfl⟩,s.bound _ hn,
    fun j hj => s.gcd _ (by omega),?_⟩
  rw [← two_mul,← pow_succ']
  exact buffer s.toSegment (by omega)

theorem sample_mass (s : Window.Bounded C e N) (hn : n ≤ N) : mass (edge e) n ≤ C*n := by
  have ha := edge_total s.toSegment hn
  have hb := lg_mono (s.bound n hn)
  rw [lg_shift _ (s.pos _ hn)] at hb
  omega


def Opening (S : ℕ → Prop) (H z G : ℕ) :=
  ∃ x y, z ≤ y ∧ 0 < y ∧ y < x ∧ Nat.gcd x y ≤ G ∧
    (∀ j, 0 < j → j ≤ H → Get S (depth H) (j*x)) ∧
    (∀ j ≤ H, Get S (depth H) (y+j*x))

theorem opening_of_success (hc : 0 < C) (hH : 0 < H)
    (s : Window.Bounded C e N) (hs : EnoughRoom C n (depth H) N)
    (h : Success (Entries e n) H (C*n) (Nat.gcd (e 0) (e 1))) :
    Opening (Entries e n) H (e N) (cost (C*n) (Nat.gcd (e 0) (e 1))) := by
  obtain ⟨x,y,hx,hy,hg,h₁,h₂⟩ := h
  have h₃ : Get (Entries e n) (depth H) x := by simpa using h₁ 1 (by omega) hH
  have h₄ : Get (Entries e n) (depth H) y := by simpa using h₂ 0 (Nat.zero_le _)
  have hp : 0 < y := by
    by_contra! hh
    have := (usable hc s hs h₃ hx).2
    rw [show y = 0 by omega,Nat.gcd_zero_right] at hg
    omega
  exact ⟨x,y,(usable hc s hs h₄ hp).1,hp,hy,hg,h₁,h₂⟩

theorem opening_of_room (hc : 0 < C) (hH : 0 < H)
    (s : Window.Bounded C e N) (hn : 2^(rate H*C) ≤ n) (hs : EnoughRoom C n (depth H) N) :
    Opening (Entries e n) H (e N) (cost (C*n) (Nat.gcd (e 0) (e 1))) := by
  have he : n ≤ N := by
    have := height_lower hc n (depth H)
    unfold EnoughRoom at hs
    omega
  exact opening_of_success hc hH s hs ((sample_of_room hc s hs).success hc (sample_mass s he) hn)

end ShortGCD.Acceleration
