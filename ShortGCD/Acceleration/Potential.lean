module

public import ShortGCD.Acceleration.Scales
public import ShortGCD.Acceleration.Components

@[expose] public section

/-! # A potential that counts components

Include one copy of the threshold for every component. The additional
term absorbs the losses from larger edges at the next scale. The
factor l-16 then makes the growth factor exactly eight.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic.Initialization
open scoped Classical

variable {S : ℕ → Prop} {e : ℕ → ℕ} {H k l w g N p m n u v T r : ℕ}


def potential (e : ℕ → ℕ) (N k l : ℕ) :=
  (l-16)*(l*low k e N + k*parts k e N)

private theorem first (hl : 1024 ≤ l)
    (ht : m = T*l^2) (hm : l*k ≤ m)
    (h : 2*l*u ≤ (l+3)*v+l*T*r) (h' : k*n ≤ v+k*r) :
    4*l*(l*u+k*n) ≤ (l+5)*(2*l*v+m*r) := by
  calc
    _ = 2*l*(2*l*u)+4*l*(k*n) := by ring
    _ ≤ 2*l*((l+3)*v+l*T*r)+4*l*(v+k*r) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ h')
    _ = (l+5)*(2*l*v) + 2*(m*r) + 4*(l*k*r) := by rw [ht]; ring
    _ ≤ (l+5)*(2*l*v) + 6*(m*r) := by have := Nat.mul_le_mul_right r hm; omega
    _ ≤ _ := by
      rw [mul_add (l+5)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

private theorem second (hl : 1024 ≤ l) (h : 4*l*u ≤ (l+5)*v) :
    8*((l-16)*u) ≤ (2*l-16)*v := by
  have h₁ : 8*(l-16)*(l+5) ≤ (2*l-16)*(4*l) := by
    have h₂ : l-16+16=l := Nat.sub_add_cancel (by omega)
    have h₃ : 2*l-16+16=2*l := Nat.sub_add_cancel (by omega)
    nlinarith only [congrArg (· * l) h₂,h₂,congrArg (· * l) h₃,Nat.zero_le l]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < l+5 by omega)
  calc
    _ = 8*(l-16)*(l+5)*u := by ring
    _ ≤ (2*l-16)*(4*l)*u := Nat.mul_le_mul_right _ h₁
    _ ≤ (2*l-16)*((l+5)*v) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ h
    _ = _ := by ring

theorem Sample.growth (s : Sample S e N w g) (q : Scale H k l) (hno : ¬Success S H w g) :
    8*potential e N k l ≤ potential e N (nextCut H k l) (2*l) :=
  second q.large (first q.large rfl q.next_le (s.components q q.larger hno)
    (parts_le k _ N e))

theorem Sample.growth_iter (s : Sample S e N w g) (q : Scale H k l)
    (hno : ¬Success S H w g) (j : ℕ) :
    ∃ m, Scale H m (2^j*l) ∧ 8^j*potential e N k l ≤ potential e N m (2^j*l) := by
  induction j with
  | zero => simpa using (show ∃ m, Scale H m l ∧ potential e N k l ≤ potential e N m l from
      ⟨k,q,le_rfl⟩)
  | succ j ih =>
    obtain ⟨m,hm,hp⟩ := ih
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact ⟨_,hm.next,(Nat.mul_le_mul_left 8 hp).trans (s.growth hm hno)⟩


theorem potential_lower (s : Segment e N) (q : Scale H k l) :
    l^2*N ≤ 4*potential e N k l := by
  have h₁ := count_positions s k
  have h₂ : l ≤ 2*(l-16) := by have := q.large; omega
  calc
    _ ≤ l^2*(2*(low k e N + parts k e N)) := Nat.mul_le_mul_left _ h₁
    _ = 2*l*(l*low k e N + l*parts k e N) := by ring
    _ ≤ 2*(2*(l-16))*(l*low k e N + k*parts k e N) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h₂)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ q.index) _)
    _ = _ := by unfold potential; ring

theorem potential_upper (q : Scale H k l) (hk : k ≤ N) (hp : 0 < p)
    (he : mass (edge e) N ≤ p*N) :
    potential e N k l ≤ 3*l^2*(p*N) := by
  have h₁ := parts_size k N e
  have h₂ := total_edge k N e
  have h₃ : p*N ≤ l*(p*N) := Nat.le_mul_of_pos_left _ q.lpos
  have h₄ := Nat.le_mul_of_pos_left N hp
  have h₅ : low k e N ≤ p*N := by omega
  have h₆ := Nat.mul_le_mul_left l h₅
  exact (Nat.mul_le_mul (Nat.sub_le l 16)
    (by omega : l*low k e N+k*parts k e N ≤ 3*(l*(p*N)))).trans (le_of_eq (by ring))

theorem growth_limit {j : ℕ} (s : Segment e N) (q : Scale H k l)
    (q' : Scale H m (2^j*l)) (hm : m ≤ N) (hp : 0 < p)
    (he : mass (edge e) N ≤ p*N)
    (ht : 8^j * potential e N k l ≤ potential e N m (2^j*l)) : 2^j ≤ 12*p := by
  have hl := q.lpos
  have hn : 0 < N := q'.lpos.trans_le (q'.index.trans hm)
  have hh := potential_upper q' hm hp he
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2^j*l)^2*N by positivity)
  calc
    _ = 8^j*(l^2*N) := by
      rw [show (8:ℕ)^j = (2^j)^3 by rw [← pow_mul,Nat.mul_comm j,pow_mul]; rfl]
      ring
    _ ≤ 8^j*(4*potential e N k l) := Nat.mul_le_mul_left _ (potential_lower s q)
    _ = 4*(8^j*potential e N k l) := by ring
    _ ≤ 4*(3*(2^j*l)^2*(p*N)) := Nat.mul_le_mul_left _ (ht.trans hh)
    _ = _ := by ring


def rate (H : ℕ) := 64*startScale H

theorem rate_pos (H : ℕ) : 0 < rate H := by unfold rate startScale; positivity

/-- A window whose length is singly exponential in its mean edge length
contains an opening. None of the thresholds are inputs to the program. -/
theorem Sample.success (s : Sample S e N w g) (hp : 0 < p)
    (he : mass (edge e) N ≤ p*N) (hn : 2^(rate H * p) ≤ N) :
    Success S H w g := by
  let j := lg p+5
  have h₁ : 12*p < 2^j := by
    have := pow_lg_succ p
    rw [pow_succ] at this
    unfold j
    rw [pow_add,show (2:ℕ)^5 = 32 by decide]
    omega
  have h₂ : 2^j ≤ 32*p := by
    unfold j
    rw [pow_add,show (2:ℕ)^5 = 32 by decide]
    have := pow_lg hp
    omega
  by_contra hno
  obtain ⟨m,q,hq⟩ := s.growth_iter (initial_scale H) hno j
  have hm : m ≤ N := by
    have hb : 2*(2^j*startScale H) ≤ rate H*p := by
      exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h₂)).trans (by
        unfold rate
        exact le_of_eq (by ring))
    exact q.top.trans ((exp_le hb).trans hn)
  exact h₁.not_ge (growth_limit s.seg (initial_scale H) q hm hp he hq)

end ShortGCD.Acceleration
