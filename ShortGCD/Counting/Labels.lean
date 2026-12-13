module

public import ShortGCD.Modulus.Transfer

@[expose] public section

/-! # Multiplicative labels

Every field stores a zero-based integer and costs one plus its contents.
Reuse the quotient-product bound to count tuples of a given cost.
-/

open Finset
open scoped Classical
open ShortGCD.Modulus.Transfer

namespace ShortGCD.Counting

abbrev Labels (n : ℕ) := Fin n → ℕ
abbrev weight {n : ℕ} (w : Labels n) := qProd w

variable {n m : ℕ} {u v : Labels n} {a b : ℕ} {s t : Labels m}

lemma weight_cons (a : ℕ) (u : Labels n) :
    weight (Fin.cons a u : Labels (n+1)) = (1 + a) * weight u := by
  simp only [weight, qProd, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma weight_append (u : Labels n) (v : Labels m) :
    weight (Fin.append u v) = weight u * weight v := by
  simp only [weight, qProd, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

lemma cons_inj (h : (Fin.cons a u : Labels (n+1)) = Fin.cons b v) :
    a = b ∧ u = v := by
  refine ⟨by simpa using congrFun h 0, ?_⟩
  exact funext fun i => by simpa using congrFun h i.succ

lemma append_inj (h : Fin.append u s = Fin.append v t) : u = v ∧ s = t := by
  constructor
  · exact funext fun i => by simpa using congrFun h (Fin.castAdd m i)
  · exact funext fun i => by simpa using congrFun h (Fin.natAdd n i)

end ShortGCD.Counting
