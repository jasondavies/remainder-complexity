module

public import ShortGCD.Packed.Factor

@[expose] public section

/-! # Simultaneous evaluation of tables indexed by small residues

Each input selects one weight from each prime table. The univariate
polynomial below accounts for all the selected weights in a single
evaluation modulo a fixed integer.
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

open Polynomial
variable {s : Finset ℕ} {P p e r x y a b k t U V : ℕ} {w : ℕ → ℕ → ℕ}

/-- The selected weights are added as ordinary natural numbers. -/
def total (s : Finset ℕ) (w : ℕ → ℕ → ℕ) (x : ℕ) := ∑ p ∈ s, w p (x%p)

def lookup (T e p : ℕ) (f : ℕ → ℕ) : ℕ[X] :=
  ∑ r ∈ range p, (weighted T e p (f r)).comp (X + C (p-r))

def poly (s : Finset ℕ) (e : ℕ) (w : ℕ → ℕ → ℕ) : ℕ[X] :=
  ∑ p ∈ s, lookup (modulus s) e p (w p)

def level (s : Finset ℕ) (e : ℕ) (w : ℕ → ℕ → ℕ) (x : ℕ) :=
  ∑ p ∈ s, (modulus s / p)^e * w p (x%p)

theorem hit (hr : r < p) : p ∣ x + (p-r) ↔ x%p = r := by
  rw [← Nat.modEq_zero_iff_dvd]
  have h : x + (p-r) + r = x + p := by omega
  constructor
  · intro hd
    have h₁ := hd.add_right r
    rw [h,zero_add] at h₁
    simpa only [Nat.ModEq,Nat.add_mod_right,Nat.mod_eq_of_lt hr] using h₁
  · intro hd
    have h₁ : x ≡ r [MOD p] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hr]
    have h₂ := h₁.add_right (p-r)
    rw [Nat.add_sub_of_le hr.le] at h₂
    exact h₂.trans (dvd_refl _).modEq_zero_nat

theorem eval_lookup {T : ℕ} (hp : p.Prime) (hd : p ∣ T) (he : 0 < e)
    (f : ℕ → ℕ) (x : ℕ) :
    (lookup T e p f).eval x ≡ (T/p)^e * f (x%p) [MOD T^e] := by
  unfold lookup
  rw [eval_finsetSum]
  have hm (r : ℕ) (hr : r ∈ range p) :
      ((weighted T e p (f r)).comp (X+C (p-r))).eval x ≡
        (if x%p = r then (T/p)^e * f r else 0) [MOD T^e] := by
    rw [eval_comp,eval_add,eval_X,eval_C]
    simpa only [hit (mem_range.mp hr)] using weighted_mod hp he hd (x+(p-r)) (f r)
  have hv := Nat.ModEq.sum hm
  simpa [mem_range.mpr (Nat.mod_lt x hp.pos)] using hv

theorem eval_poly (h : Pool P s) (he : 0 < e) (w : ℕ → ℕ → ℕ) (x : ℕ) :
    (poly s e w).eval x ≡ level s e w x [MOD (modulus s)^e] := by
  rw [poly,eval_finsetSum,level]
  exact Nat.ModEq.sum fun p hp => eval_lookup (h.prime p hp) (h.dvd hp) he _ _

theorem poly_degree (h : Pool P s) (w : ℕ → ℕ → ℕ) :
    (poly s (precision P) w).natDegree ≤ degreeBound P := by
  apply natDegree_sum_le_of_forall_le
  intro p hp
  apply natDegree_sum_le_of_forall_le
  intro r hr
  rw [natDegree_comp, natDegree_X_add_C, mul_one,weighted]
  refine (natDegree_C_mul_le ..).trans ((degree_test ..).trans ?_)
  have he : precision P * (precision P * P) = degreeBound P := by
    unfold precision degreeBound
    ring
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h.top p hp))).trans_eq he

/-- Reducing the coefficients first avoids estimating the mass of a
composition of high powers. -/
def trim (f : ℕ[X]) (S : ℕ) : ℕ[X] :=
  ∑ i ∈ range (f.natDegree+1), C (f.coeff i % S) * X^i

theorem trim_mod (f : ℕ[X]) (S x : ℕ) : (trim f S).eval x ≡ f.eval x [MOD S] := by
  rw [trim,eval_finsetSum,eval_eq_sum_range (p:=f)]
  apply Nat.ModEq.sum
  intro i hi
  rw [eval_mul,eval_C,eval_pow,eval_X]
  exact (Nat.mod_modEq _ _).mul_right _

theorem trim_small {f : ℕ[X]} {S : ℕ} (hp : 0 < P) (hs : 0 < S)
    (hb : S ≤ 2^(4*P^4)) (hd : f.natDegree ≤ degreeBound P) :
    Small (trim f S) (degreeBound P) (bits P) := by
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le ..).trans ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hd)
  · rw [trim,eval_finsetSum]
    have h : ∀ i ∈ range (f.natDegree+1), eval 1 (C (f.coeff i % S) * X^i) ≤ S := by
      intro i hi
      simpa only [eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one] using
        (Nat.mod_lt (f.coeff i) hs).le
    apply (sum_le_sum h).trans
    rw [sum_const,card_range,smul_eq_mul]
    have he : f.natDegree+1 ≤ 2^(degreeBound P) := by have := Nat.lt_two_pow_self (n:=degreeBound P); omega
    apply (Nat.mul_le_mul he hb).trans
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.pow_le_pow_right hp (show 5 ≤ 8 by decide)
    have := Nat.pow_le_pow_right hp (show 4 ≤ 8 by decide)
    unfold degreeBound bits
    omega

end ShortGCD.Parallel
