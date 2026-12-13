module

public import ShortGCD.TwoSlots.Reload
public import ShortGCD.QuotientDepth

@[expose] public section

/-! # Two ways of using the same first remainder

For the alternating-quotient examples, keeping the two even operands
gives a recurrence of trace eight. Two calls can either triple their index
gap or shift the pair by one gap. Thus all indices, including those that
are not powers of three, are handled in logarithmically many calls.
-/

namespace ShortGCD.TwoSlots

open Finset

namespace Solo

theorem E_recurrence (n : Nat) : E (n+2)+E n = 8*E (n+1) := by
  rw [E_succ (n+1), O_succ, E_succ n]
  ring

theorem E_eval (n : Nat) : (E n : Int) =
    (Polynomial.Chebyshev.C Int (n : Int)).eval 8 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num [E_succ]
  | more n ih0 ih1 =>
    have h := congrArg (Polynomial.eval (8 : Int))
      (Polynomial.Chebyshev.C_add_two Int (n : Int))
    have hrec : (E (n+2) : Int)+E n = 8*E (n+1) := by exact_mod_cast E_recurrence n
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at h
    rw [show (n : Int)+2 = ((n+2 : Nat) : Int) by omega,
      show (n : Int)+1 = ((n+1 : Nat) : Int) by omega, ← ih0, ← ih1] at h
    linarith

theorem E_product (j d : Nat) : E (j+d)*E d = E (j+2*d)+E j := by
  have h := congrArg (Polynomial.eval (8 : Int))
    (Polynomial.Chebyshev.C_mul_C Int ((j+d : Nat) : Int) (d : Int))
  simp only [Polynomial.eval_mul, Polynomial.eval_add] at h
  rw [show ((j+d : Nat) : Int)+(d : Int) = ((j+2*d : Nat) : Int) by omega,
      show ((j+d : Nat) : Int)-(d : Int) = (j : Int) by omega,
      ← E_eval (j+d), ← E_eval d, ← E_eval (j+2*d), ← E_eval j] at h
  exact_mod_cast h

theorem E_doubles {i j : Nat} (hij : i < j) : 2*E i < E j := by
  have h : 2*E i < E (i+1) := by
    rw [E_succ]
    have := hard_properties i
    omega
  exact lt_of_lt_of_le h (E_strictMono.monotone (by omega))

theorem triple_gap {j d : Nat} (hd : 0 < d) :
    E (j+3*d) % E (j+2*d) = E (j+2*d)-E (j+d) ∧
    E (j+3*d) % (E (j+3*d) % E (j+2*d)) = E j := by
  let A := E (j+3*d)
  let B := E (j+2*d)
  let C := E (j+d)
  let D := E j
  let Q := E d
  have h1 : Q*B = A+C := by
    have h := E_product (j+d) d
    rw [show j+d+d = j+2*d by omega, show j+d+2*d = j+3*d by omega] at h
    simpa [A,B,C,Q,Nat.mul_comm] using h
  have h2 : Q*C = B+D := by
    simpa [A,B,C,D,Q, Nat.mul_comm] using E_product j d
  have hC : 2*C < B := E_doubles (by omega)
  have hD : D ≤ C := E_strictMono.monotone (by omega)
  have hQ : 1 < Q := (hard_properties d).1
  have hCpos : 0 < C := by have := (hard_properties (j+d)).1; omega
  have hRpos : 0 < B-C := by omega
  have hRlt : B-C < B := by omega
  have hDlt : D < B-C := by omega
  have hBC : B-C+C = B := Nat.sub_add_cancel (by omega)
  have hQ1 : Q-1+1 = Q := Nat.sub_add_cancel (by omega)
  have hA : A = (Q-1)*B+(B-C) := by nlinarith
  have hA' : A = (Q+1)*(B-C)+D := by nlinarith
  have hr : A % B = B-C := by rw [hA]; simp [Nat.add_mod, Nat.mod_eq_of_lt hRlt]
  refine ⟨hr, ?_⟩
  change A % (A % B) = D
  rw [hr, hA']
  simp [Nat.add_mod, Nat.mod_eq_of_lt hDlt]

end Solo
end ShortGCD.TwoSlots
