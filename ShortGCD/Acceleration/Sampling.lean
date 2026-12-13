module

public import ShortGCD.Acceleration.Reserve

@[expose] public section

/-! # A singly exponential Euclidean interval suffices

The only unbounded choices in this construction are the positions
of finitely many leaves. Each leaf is an entry on the original
Euclidean walk. Its position is at most the span of the level.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {N r C n p H i j : ℕ}


def length (H C : ℕ) := 2^(rate H*C)
def exponent (H : ℕ) := rate H+8+4*depth H
def level (H : ℕ) := 20*exponent H+8

theorem level_large (H : ℕ) : depth H+4 ≤ level H := by unfold level exponent; omega

theorem length_scale (hc : 0 < C) (H : ℕ) :
    20*height C (length H C) (depth H) ≤ 2^(exponent H*C) := by
  let d := depth H
  let n := length H C
  have hn : 0 < n := by unfold n length; positivity
  have h₁ : C ≤ 2^C := (Nat.lt_two_pow_self).le
  have h₂ : 8*C ≤ 2^(4*C) := by
    have ht := Nat.mul_le_mul_left 8 h₁
    apply ht.trans
    rw [show (8:ℕ) = 2^3 by decide,← pow_add]
    exact exp_le (by omega)
  have h₃ : n+C*n+1 ≤ 2^(3*C)*n := by
    have hv := Nat.le_mul_of_pos_left n hc
    have ht : 3*C ≤ 2^(3*C) := (Nat.lt_two_pow_self).le
    have := Nat.mul_le_mul_right n ht
    rw [mul_assoc] at this
    omega
  have h₄ : 20 ≤ 2^(5*C) := (show 20 ≤ (2:ℕ)^5 by decide).trans (exp_le (by omega))
  apply (Nat.mul_le_mul h₄ (Nat.mul_le_mul h₃ (Nat.pow_le_pow_left h₂ d))).trans
  dsimp only [n,length,exponent,d]
  rw [← pow_mul,← pow_add,← pow_add,← pow_add]
  exact exp_le (le_of_eq (by ring))

theorem room_at (hp : 0 < p) (hr : level H*p ≤ r) (hj : 2*j ≤ span r) :
    EnoughRoom (10*(p+1)) (length H (10*(p+1))) (depth H) (span r-j) := by
  have h₁ := Nat.le_mul_of_pos_right (level H) hp
  have h₂ := level_large H
  have h₃ := span_add (show 4 ≤ r by omega)
  have h₄ : 16 ≤ 2^r := exp_le (a:=4) (by omega)
  have h₅ := Nat.mul_le_mul_left (exponent H) (show 10*(p+1) ≤ 20*p by omega)
  rw [mul_left_comm _ 20] at h₅
  unfold level at hr
  rw [Nat.add_mul,mul_assoc] at hr
  have h₆ := exp_le (show exponent H*(10*(p+1))+2 ≤ r by omega)
  rw [pow_add,show (2:ℕ)^2=4 by decide] at h₆
  exact (length_scale (C:=10*(p+1)) (by omega) H).trans (by omega)

def seedBound (r g : ℕ) := 2^testBits r*g

theorem window_seeds (s : Segment e N) (hi : i+span r ≤ N)
    (hs : e i ≤ 4*factor p r*e (i+span r)) (hH : 0 < H) (hp : 0 < p)
    (hr : level H*p ≤ r) :
    Opening (Entries (Window.shift e i) (span r)) H (e (i+span r))
      (seedBound r (Nat.gcd (e i) (e (i+1)))) := by
  have h₁ := Nat.le_mul_of_pos_right (level H) hp
  have h₂ := level_large H
  obtain ⟨j,hj,hb⟩ := Window.offset (p:=p) (Window.shift_segment s hi) (by omega)
    (by simpa [Window.shift] using hs)
  let C := 10*(p+1)
  let n := length H C
  have hc : 0 < C := by unfold C; omega
  have hR : EnoughRoom C n (depth H) (span r-j) := room_at hp hr hj
  obtain ⟨x,y,hz,hp',hy,hg,ha,hu⟩ :=
    opening_of_room hc hH hb (n:=n) le_rfl hR
  have he := height_lower hc n (depth H)
  have hl := span_add (show 4 ≤ r by omega)
  have hd : 16 ≤ 2^r := exp_le (a:=4) (by omega)
  unfold EnoughRoom at hR
  have hm : ∀ z, Entries (Window.shift (Window.shift e i) j) n z →
      Entries (Window.shift e i) (span r) z := by
    rintro z ⟨m,hm,rfl⟩
    exact ⟨j+m,by omega,rfl⟩
  have hh := (Window.shift_segment s hi).gcd j (by omega)
  have hg' : Nat.gcd x y ≤ seedBound r (Nat.gcd (e i) (e (i+1))) := by
    unfold Window.shift at hg hh
    rw [Nat.add_zero,hh,Nat.add_zero] at hg
    apply hg.trans
    rw [cost,← two_mul,← pow_succ',seedBound]
    apply Nat.mul_le_mul_right
    apply exp_le
    have hw : 2^r ≤ testBits r :=
      (Nat.le_mul_of_pos_left (2^r) (Nat.succ_pos r)).trans
        ((Nat.le_add_right _ 3).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos r)))
    omega
  unfold Window.shift at hz
  rw [Nat.add_sub_of_le (show j ≤ span r by omega)] at hz
  exact ⟨x,y,hz,hp',hy,hg',fun k hk hk' => (ha k hk hk').expand hm,
    fun k hk => (hu k hk).expand hm⟩

end ShortGCD.Acceleration
