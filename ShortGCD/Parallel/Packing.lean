module

public import ShortGCD.Parallel.Rounding

@[expose] public section

/-! # Four constants for a whole family of residue tables
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

open Polynomial
variable {s : Finset ℕ} {P p e r x y a b k t U V : ℕ} {w : ℕ → ℕ → ℕ}

def coefficients (P : ℕ) (s : Finset ℕ) (w : ℕ → ℕ → ℕ) : ℕ[X] :=
  trim (poly s (precision P) (liftWeight P w)) (ringSize P s)

def dataWord (P : ℕ) (s : Finset ℕ) (w : ℕ → ℕ → ℕ) :=
  (coefficients P s w).eval (base P)

def advice (P : ℕ) (s : Finset ℕ) (w : ℕ → ℕ → ℕ) :=
  ({base P,dataWord P s w,ringSize P s,span P} : Finset ℕ)

theorem advice_count (P : ℕ) (s : Finset ℕ) (w : ℕ → ℕ → ℕ) : #(advice P s w) ≤ 4 := by
  unfold advice
  exact (card_insert_le ..).trans (Nat.succ_le_succ
    ((card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)))))

theorem coefficients_small (hp : 0 < P) (h : Pool P s) (w : ℕ → ℕ → ℕ) :
    Packed.Small (coefficients P s w) (degreeBound P) (bits P) :=
  trim_small hp h.ring_pos h.ring_le (poly_degree h _)

theorem input_room (hp : 0 < P) : span P ≤ 2^(bits P) := by
  rw [span,limit,← pow_mul,bits]
  have := Nat.pow_le_pow_right hp (show 2 ≤ 8 by decide)
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem product_room (hp : 1024 ≤ P) (h : Pool P s) :
    span P * ringSize P s ≤ space P := by
  have hp' : 0 < P := by omega
  apply (Nat.mul_le_mul_left _ h.ring_le).trans
  rw [span,limit,←pow_mul,←pow_add,space]
  have h₁ := Nat.pow_le_pow_right hp' (show 2 ≤ 4 by decide)
  have h₂ : 6*P^4 ≤ P^5 := (Nat.mul_le_mul_right _ (show 6 ≤ P by omega)).trans_eq (by ring)
  have h₃ := Nat.pow_le_pow_right hp' (show 5 ≤ 20 by decide)
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem advice_fit (hp : 1024 ≤ P) (h : Pool P s)
    (hx : x ∈ advice P s w) : x ≤ space P := by
  have ht := coefficients_small (by omega) h w
  have hh := product_room hp h
  simp only [advice,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ht.constants.1.trans (pack_size hp)
  · exact ht.constants.2.trans (pack_size hp)
  · exact (Nat.le_mul_of_pos_left _ (span_pos P)).trans hh
  · exact (Nat.le_mul_of_pos_right _ h.ring_pos).trans hh

theorem base_large (hp : 0 < P) : span P < base P := by
  rw [base,radix]
  apply (input_room hp).trans_lt
  exact Nat.pow_lt_pow_right (by decide) (by rw [Nat.mul_succ]; omega)

theorem table_eval (hp : 0 < P) (h : Pool P s) (hw : Fits P s w) (hx : x ≤ span P) :
    span P * (dataWord P s w % (base P - x) % ringSize P s) / ringSize P s =
      total s w x := by
  have he : 0 < precision P := by unfold precision; positivity
  have h₁ := coefficients_small hp h w
  have h₂ : dataWord P s w % (base P - x) = (coefficients P s w).eval x :=
    h₁.decode (hx.trans (input_room hp))
  have h₃ : (coefficients P s w).eval x ≡
      level s (precision P) (liftWeight P w) x [MOD ringSize P s] :=
    (trim_mod ..).trans (eval_poly h he _ _)
  rw [h₂,show (coefficients P s w).eval x % ringSize P s =
    level s (precision P) (liftWeight P w) x from Eq.trans h₃ (Nat.mod_eq_of_lt (no_wrap h hw x)),
    exact_sum h]

end ShortGCD.Parallel
