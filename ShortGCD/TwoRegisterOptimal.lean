module

public import ShortGCD.TwoRegisterTime
public import ShortGCD.RegisterEuclid

@[expose] public section

/-! # Pointwise optimality of the ordinary two-register loop

The optimal instruction count includes the halt and depends on
whether a zero in the divisor slot is allowed at entry.
-/

namespace ShortGCD.TwoRegisters

open Register TotalGuess

inductive Label where
  | test (i j : Fin 2)
  | step (i j : Fin 2)
  | out (i : Fin 2)
  deriving Fintype

def line : Label → Line 2 Label
  | .test i j => .cmds [.branch (.eq0 j) (.out i) (.step i j)]
  | .step i j => .cmds [.assign i (.rem i j) (.test j i)]
  | .out i => .halt (.reg i)

def loop : Register.Euclid line where
  test := .test
  step := .step
  exit := .out
  at_test _ _ := rfl
  at_step _ _ := rfl

def start (zero : Bool) : Label := if zero then .test 0 1 else .step 0 1

def budget (zero : Bool) (a b : ℕ) := 2*divisions a b + 1 + zero.toNat

def Admits (zero : Bool) (Q : Program 2) :=
  ∀ a b, zero = true ∨ 0 < b → ∃ n, All Q.line (Nat.gcd a b) n (0,TailProgram.inputs 2 a b)

theorem attains (zero : Bool) :
    ∃ Q : Program 2, Q.Deterministic ∧ ∀ a b, zero = true ∨ 0 < b →
      All Q.line (Nat.gcd a b) (budget zero a b) (0,TailProgram.inputs 2 a b) := by
  refine ⟨ofLabels line (start zero),deterministic_labels ?_,?_⟩
  · intro l
    cases l <;> simp [line,Single]
  intro a b hb
  have he := loop.run (m:=1) (z:=Nat.gcd a b) (TailProgram.inputs 2 a b) 0 1 (by decide)
    (fun _ _ _ he _ => All.halt rfl he)
  apply All.number
  cases zero
  · exact he.2 (by exact (hb.resolve_left (by decide)).ne')
  · exact he.1

theorem optimal (zero : Bool) {a b n : ℕ} (hb : 0 < b) (ha : b < a) :
    (∃ Q : Program 2, Admits zero Q ∧
      All Q.line (Nat.gcd a b) n (0,TailProgram.inputs 2 a b)) ↔ budget zero a b ≤ n := by
  constructor
  · rintro ⟨Q,hq,ht⟩
    have h : Total Q.line 0 0 := by
      intro x y hy _
      rw [← initial]
      exact hq x y (.inr hy)
    obtain ⟨_,hr⟩ := ht.exists
    obtain ⟨m,d,hr⟩ := hr.run
    have hu := hr.instructions ht
    rw [initial] at hr
    obtain ⟨_,_,hn,he⟩ := time h hb ha hr
    cases zero
    · simpa [budget] using (show 2*divisions a b+1 ≤ n by omega)
    have hz : Boundary Q.line 0 0 := by
      unfold Boundary
      rw [← initial]
      exact hq 1 0 (.inl rfl)
    have := he hz
    change 2*divisions a b+1+1 ≤ n
    omega
  · intro hn
    obtain ⟨Q,_,hQ⟩ := attains zero
    exact ⟨Q,fun a b h => ⟨_, hQ a b h⟩,(hQ a b (.inr hb)).weaken hn⟩

end ShortGCD.TwoRegisters
