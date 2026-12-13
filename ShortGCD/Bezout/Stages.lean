module

public import ShortGCD.Bezout.Memory

@[expose] public section

/-! # A polynomial-width threshold computation with one block per round
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

open State TC
open Parallel (Level operate binary digit collect)

variable {X : Type} {A : Context X} {n m k d B w t s : ℕ}
  {x u : X → Row m} {v : X → Parallel.Row w} {a f g : X → ℕ} {z : X → State m}
  {table : X → Fin k → Row m} {p : Setting n}

theorem next_state (p : Setting n) (x : Row m) (r : Fin k → Row m) (t : ℕ) :
    state p x r (t+1) = advance p.T (base x) x r (state p x r t) := by
  rw [state,run_add,run,run]
  rfl

/-- The upper bound on the width is the same for every number of rounds. -/
theorem steps (hx : ∀ r, Fits n (x r)) (ht : ∀ r, ValidTable n (table r))
    (p : Setting n) (hw : rows n m k ≤ w)
    (hu : Available (bus v (budget n m k)) 0 x)
    (hv : ∀ j, Available (bus v (budget n m k)) 0 (fun r => table r j)) (t : ℕ) :
    ∃ L : List (Level w), L.length = 2965*t ∧ Ready (budget n m k)
      (fun r => operate L (v r)) x table (fun r => state p (x r) (table r) t) := by
  induction t with
  | zero =>
    exact ⟨[],by simp,hu,hv,⟨available_base hu (fits n m k v).1,fun _ => zero_word ..⟩⟩
  | succ t ih =>
    obtain ⟨L,hL,h₁,h₂,h₃⟩ := ih
    let y r := operate L (v r)
    obtain ⟨hm,hk,hn⟩ := fits n m k y
    have hh := (bus y (budget n m k)).mono (Nat.zero_le 73)
    have ha := available_base h₁ hm
    have hb := advance_visible (x:=x) (table:=table)
      (fun i => (h₁ i).up 73) (fun i j => (h₂ i j).up 73) h₃ ha
      ((Nat.le_of_succ_le hm).trans hh) (hn.trans hh) (hk.trans hh) p
    have hnew : Visible (bus y (budget n m k)) 988
        (fun r => state p (x r) (table r) (t+1)) := by
      simp_rw [next_state]
      exact hb
    obtain ⟨J,hJ,ho⟩ := store hx ht p (t+1) hw
      (expose (x:=x) (table:=table) (fun i => (h₁ i).up 988)
        (fun i j => (h₂ i j).up 988) hnew)
    refine ⟨L++J,by rw [List.length_append,hL,hJ,Nat.mul_succ 2965],?_⟩
    simpa only [y,operate,List.foldl_append] using ho

theorem produce (hx : ∀ r, Fits n (x r)) (ht : ∀ r, ValidTable n (table r))
    (p : Setting n) (hw : rows n m k ≤ w)
    (hu : Available (bus v (budget n m k)) 0 x)
    (hv : ∀ j, Available (bus v (budget n m k)) 0 (fun r => table r j)) :
    ∃ L : List (Level w), L.length = 2965*(p.rounds+1) ∧
      ∀ i, wired (width n m) (fun r => operate L (v r))
        (fun r => field (answer p (x r) (table r)) i) := by
  obtain ⟨L,hL,h₁,_,h₃⟩ := steps hx ht p hw hu hv p.rounds
  let y r := operate L (v r)
  obtain ⟨hm,_,_⟩ := fits n m k y
  have hh : width n m ≤ budget n m k := by unfold budget; omega
  have hq : m+1 ≤ (bus y (budget n m k)).cap 73 :=
    hm.trans ((bus y _).mono (Nat.zero_le 73))
  have ho (i) : Word (bus y (budget n m k)) 988
      (fun r => field (answer p (x r) (table r)) i) :=
    (available_report (x:=x) (fun j => (h₁ j).up 73) h₃ hq i).up 619
  obtain ⟨J,hJ,h⟩ := batch (by decide : 0 < 988) hw (counts n m k).2 hh ho
  refine ⟨L++J,?_,?_⟩
  · rw [List.length_append,hL,hJ,Nat.mul_succ 2965]
  simpa only [y,operate,List.foldl_append] using h

theorem field_bound {z : Report m} {x : Row m} (h : z.Sound x n) (i : Field m) :
    field z i < 2^width n m := by
  have h₁ : m < 2^(Deterministic.bitLength m) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have h₂ := Nat.mul_le_mul_right (2^n) (Nat.succ_le_of_lt h₁)
  rw [Nat.succ_mul, mul_comm (2^Deterministic.bitLength m) (2^n),← pow_add] at h₂
  have h₃ : 1+m*2^n < 2^width n m := by
    rw [width,pow_succ]
    have : 0 < 2^n := by positivity
    omega
  rcases i with ⟨(_|_),(_|j)⟩
  · exact h.2.2.2.1.trans_le (Nat.pow_le_pow_right (by decide) (by unfold width; omega))
  · exact lt_of_le_of_lt ((Nat.le_add_right ..).trans (h.2.2.2.2 j).2) h₃
  · change z.flag < _
    have := h.1
    omega
  exact lt_of_le_of_lt ((Nat.le_add_left ..).trans (h.2.2.2.2 j).2) h₃

end ShortGCD.Bezout
