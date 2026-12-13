module

public import ShortGCD.Parallel.Tables

@[expose] public section

/-! # Rounding a sum of fractions with different prime-power denominators
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

variable {s : Finset ℕ} {P p e r x y a b k t U V : ℕ} {w : ℕ → ℕ → ℕ}

/-- A table entry may have quadratic bit length. -/
def limit (P : ℕ) := 2^(P^2)
def span (P : ℕ) := limit P ^ 2

def Fits (P : ℕ) (s : Finset ℕ) (w : ℕ → ℕ → ℕ) : Prop :=
  ∀ p ∈ s, ∀ r < p, w p r ≤ limit P

theorem limit_pos (P : ℕ) : 0 < limit P := by unfold limit; positivity
theorem span_pos (P : ℕ) : 0 < span P := pow_pos (limit_pos P) 2

theorem spare (P : ℕ) : P < limit P :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) P).trans_lt Nat.lt_two_pow_self

theorem span_sq (P : ℕ) : 2^precision P = span P ^ 2 := by
  unfold span limit precision
  rw [← pow_mul,← pow_mul]
  congr 1
  ring

theorem Fits.low (hw : Fits P s w) (h : Pool P s) (x : ℕ) : total s w x < span P := by
  unfold total
  have ht := sum_le_sum (s:=s) (fun p hp => hw p hp _ (Nat.mod_lt x (h.prime p hp).pos))
  rw [sum_const,smul_eq_mul] at ht
  rw [span,sq]
  exact ht.trans_lt (Nat.mul_lt_mul_of_pos_right (h.size.trans_lt (spare P)) (limit_pos P))

theorem scarce (h : Pool P s) : #s * span P < 2^precision P := by
  rw [span_sq,sq]
  have he : limit P ≤ span P := Nat.le_self_pow (by decide : 2 ≠ 0) _
  exact Nat.mul_lt_mul_of_pos_right ((h.size.trans_lt (spare P)).trans_le he) (span_pos P)

def liftWeight (P : ℕ) (w : ℕ → ℕ → ℕ) (p r : ℕ) :=
  p^precision P * w p r / span P + 1

theorem charge {d S a c L : ℕ} (hl : 0 < L) (h : d*c = S) :
    S*a ≤ L*(d*(c*a/L+1)) ∧ L*(d*(c*a/L+1)) ≤ S*a + d*L := by
  rw [← h,mul_left_comm L,mul_assoc d c,Nat.mul_succ,← mul_add]
  have h₁ := Nat.lt_mul_div_succ (c*a) hl
  have h₂ := Nat.mul_div_le (c*a) L
  rw [Nat.mul_succ] at h₁
  exact ⟨Nat.mul_le_mul_left _ h₁.le, Nat.mul_le_mul_left _ (Nat.add_le_add_right h₂ _)⟩

def errorUnits (s : Finset ℕ) (e : ℕ) := ∑ p ∈ s, (modulus s/p)^e

theorem units (h : Pool P s) (e : ℕ) :
    2^e * errorUnits s e ≤ #s * modulus s ^ e := by
  rw [errorUnits,mul_sum]
  have ht : ∀ p ∈ s, 2^e*(modulus s/p)^e ≤ modulus s^e := by
    intro p hp
    rw [← mul_pow]
    exact Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ (h.prime p hp).two_le).trans
      (Nat.mul_div_le ..)) _
  simpa only [sum_const, smul_eq_mul] using sum_le_sum ht

theorem error_small (h : Pool P s) :
    errorUnits s (precision P) * span P < ringSize P s := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^precision P)
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right _ (units h (precision P))).trans_lt
  rw [mul_right_comm]
  exact Nat.mul_lt_mul_of_pos_right (scarce h) h.ring_pos

theorem rounding (h : Pool P s) (w : ℕ → ℕ → ℕ) (x : ℕ) :
    ringSize P s * total s w x ≤ span P * level s (precision P) (liftWeight P w) x ∧
    span P * level s (precision P) (liftWeight P w) x < ringSize P s * (total s w x + 1) := by
  have hc (p : ℕ) (hp : p ∈ s) :
      ringSize P s * w p (x%p) ≤
        span P * ((modulus s/p)^precision P * liftWeight P w p (x%p)) ∧
      span P * ((modulus s/p)^precision P * liftWeight P w p (x%p)) ≤
        ringSize P s * w p (x%p) + (modulus s/p)^precision P * span P := by
    apply charge (span_pos P)
    rw [← mul_pow,Nat.div_mul_cancel (h.dvd hp)]
    rfl
  have hlo := sum_le_sum (s:=s) fun p hp => (hc p hp).1
  have hhi := sum_le_sum (s:=s) fun p hp => (hc p hp).2
  rw [← mul_sum,← mul_sum] at hlo
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_mul] at hhi
  exact ⟨hlo,hhi.trans_lt (by rw [Nat.mul_succ]; exact Nat.add_lt_add_left (error_small h) _)⟩

theorem exact_sum (h : Pool P s) (w : ℕ → ℕ → ℕ) (x : ℕ) :
    span P * level s (precision P) (liftWeight P w) x / ringSize P s = total s w x := by
  obtain ⟨ha,hb⟩ := rounding h w x
  exact Nat.div_eq_of_lt_le (by rwa [mul_comm]) (by rwa [mul_comm (_+1)])

theorem no_wrap (h : Pool P s) (hw : Fits P s w) (x : ℕ) :
    level s (precision P) (liftWeight P w) x < ringSize P s := by
  apply Nat.lt_of_mul_lt_mul_left (a:=span P)
  apply (rounding h w x).2.trans_le
  rw [mul_comm (span P) (ringSize P s)]
  exact Nat.mul_le_mul_left _ (hw.low h x)

end ShortGCD.Parallel
