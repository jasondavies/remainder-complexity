module

public import ShortGCD.Deterministic.Sweep

@[expose] public section

/-! # Reaching a successful path

The outer scan visits a path where all the local bounds hold and
the remaining logarithmic size is small relative to this path's
own budget. The second fact is needed because we run the winning
candidate only once.
-/

noncomputable section

namespace ShortGCD.Deterministic.Job

open GreedyProbe

variable {e : ℕ → ℕ} {s : Search} {N T H h p i : ℕ}

theorem skipped (seg : Segment e N) (ht : T+1 ≤ N) (hh : 2^(h+1+1) ≤ T) :
    (atIndex e (outer T (h+1)) (h+1)).next = atIndex e (outer T h) h := by
  rw [pow_succ (n:=h+1)] at hh
  have he : outer T (h+1)+2^(h+1) = outer T h := by
    unfold outer
    rw [pow_succ (n:=h+1)]
    omega
  have hu : outer T (h+1)+2^(h+1)+1 ≤ N := by
    rw [he]
    exact (Nat.add_le_add_right (Nat.sub_le ..) _).trans ht
  have hw := walk_segment seg hu
  rw [he] at hw
  have hv : (atIndex e (outer T (h+1)) (h+1)).skip = (e (outer T h),e (outer T h+1)) := hw
  rw [next,hv]
  rfl

theorem visit (seg : Segment e N) (ht : T+1 ≤ N) (hi : 0 < h)
    (hr : (atIndex e (outer T h) h).ready s) (hl : h ≤ H) (hh : 2^(H+1) ≤ T) :
    (atIndex e (outer T H) H).Good s := by
  induction H,hl using Nat.le_induction with
  | base => exact .hit hi hr
  | succ j hj ih =>
    apply Good.more (Nat.succ_pos j)
    rw [skipped seg ht hh]
    apply ih
    rw [pow_succ (n:=j+1)] at hh
    omega

theorem ready_at (seg : Segment e N) (hp : 0 < p) (hh : 4 ≤ h)
    (hc : i+span h+1 ≤ N) (hs : Safe e i (i+span h))
    (hu : e i ≤ factor p h*common e) (hen : ∃ k, Enough s p h k) :
    (atIndex e i h).ready s := by
  apply prepared s seg hp hh hc hen hu
  intro r hr hr'
  have hpos : common e ≤ e (i+span h) :=
    Nat.le_of_dvd (seg.pos _ (by omega)) (seg.common_dvd hc)
  have hu' : e i ≤ 4*factor p h*e (i+span h) :=
    hu.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) hpos)
  have hsum : r+(h-r) = h := by omega
  have hpath := path seg hr i (h-r) p (by rwa [hsum]) (by rwa [hsum]) (by rwa [hsum])
  rw [hsum] at hpath
  exact hpath.2.2

theorem productive_from (hp : 0 < p) {b : ℕ} (hb : 4 ≤ b)
    (hen : ∀ h ≥ b, ∃ k, Enough s p h k) :
    ∀ H ≥ p+b, ∀ (e : ℕ → ℕ) (N : ℕ), Segment e N →
      2^(H+1)+2*2^H+1 ≤ N → e 0 ≤ factor p H * common e →
        (atIndex e 0 H).Good s := by
  intro H hH e N seg hlong hsize
  let T := 2^(H+1)
  have hT : T+1 ≤ N := by unfold T; omega
  have hsmall : p * 2^b < 2^H := by
    apply lt_of_lt_of_le (b:=2^(p+b)) _ (Nat.pow_le_pow_right (by decide) hH)
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
  have htail : factor p b * common e < e T := by
    have hg : 0 < common e := Nat.gcd_pos_of_pos_left _ (seg.pos _ (by omega))
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hsmall) hg) (seg.large_tail hlong)
  have hu : e (outer T H) ≤ factor p H * common e := by simpa [outer,T] using hsize
  obtain ⟨h,hl,hh,hs,he⟩ := first_safe seg T hb (by omega : b ≤ H) (by omega)
    le_rfl hu htail
  have hc : outer T h + span h + 1 ≤ N := by
    have hge := span_add (show 4 ≤ h by omega)
    have hht : 2^(h+1) ≤ T := Nat.pow_le_pow_right (by decide) (by omega : h+1 ≤ H+1)
    unfold outer
    rw [pow_succ] at hht ⊢
    omega
  have hr := ready_at seg hp (by omega) hc hs he (hen h hl)
  have hv := visit seg hT (by omega) hr hh le_rfl
  simpa only [outer,T,Nat.sub_self] using hv

theorem productive (s : Search) (p : ℕ) (hp : 0 < p) :
    ∃ M, ∀ H ≥ M, ∀ (e : ℕ → ℕ) (N : ℕ), Segment e N →
      2^(H+1)+2*2^H+1 ≤ N → e 0 ≤ factor p H * common e →
        (atIndex e 0 H).Good s := by
  obtain ⟨b,hb,hen⟩ := enough_eventually s p
  exact ⟨p+b,productive_from hp hb hen⟩

end ShortGCD.Deterministic.Job
