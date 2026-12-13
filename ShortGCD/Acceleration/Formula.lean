module

public import ShortGCD.Acceleration.Coefficients

@[expose] public section

/-! # Remainder trees with exact coefficients and operand counts
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

/-- A leaf requests the Euclidean entry at the given relative index. -/
inductive Formula
  | leaf (i : ℕ)
  | rem (s t : Formula)

namespace Formula

variable {e : ℕ → ℕ} {C n N d j i t x y z a b q H : ℕ}
variable {u v : ℤ × ℤ}

variable {f g : Formula}

def run (e : ℕ → ℕ) : Formula → ℕ
  | .leaf i => e i
  | .rem f g => run e f % run e g

def row (e : ℕ → ℕ) : Formula → ℤ × ℤ
  | .leaf i => entry e i
  | .rem f g => submul (row e f) (row e g) (run e f / run e g)

def liftBy (j : ℕ) : Formula → Formula
  | .leaf i => .leaf (j+i)
  | .rem f g => .rem (liftBy j f) (liftBy j g)

def leaves : Formula → ℕ
  | .leaf _ => 1
  | .rem f g => leaves f + leaves g

def gates : Formula → ℕ
  | .leaf _ => 0
  | .rem f g => gates f + gates g + 1

/-- Every leaf has an allowed index. All divisions have positive divisors.
The third argument bounds the number of remainders on any path. -/
inductive Legal (e : ℕ → ℕ) (n : ℕ) : ℕ → Formula → Prop
  | leaf {d i : ℕ} (h : i ≤ n) : Legal e n d (.leaf i)
  | rem {d : ℕ} {f g : Formula} (hf : Legal e n d f) (hg : Legal e n d g) (h : 0 < g.run e) :
      Legal e n (d+1) (.rem f g)

/-- Every intermediate value, including each operand and the root, meets the floor. -/
def above (e : ℕ → ℕ) (z : ℕ) : Formula → Prop
  | .leaf i => z ≤ e i
  | .rem f g => z ≤ run e (.rem f g) ∧ above e z f ∧ above e z g

theorem run_lift (e : ℕ → ℕ) (j : ℕ) (f : Formula) :
    (f.liftBy j).run e = f.run (Window.shift e j) := by
  induction f with
  | leaf i => rfl
  | rem f g ih ih' => rw [liftBy,run,ih,ih',run]

theorem row_lift (e : ℕ → ℕ) (j : ℕ) (f : Formula) :
    (f.liftBy j).row e = restore e j (f.row (Window.shift e j)) := by
  induction f with
  | leaf i => exact restore_add e j i (1,0)
  | rem f g ih ih' =>
    rw [liftBy,row,ih,ih',run_lift,run_lift,row,restore_submul]

theorem Legal.lift (h : Legal (Window.shift e j) n d f) (hj : j+n ≤ N) :
    Legal e N d (f.liftBy j) := by
  induction h with
  | leaf h => exact .leaf (by omega)
  | rem _ _ hg h₁ h₂ => exact .rem h₁ h₂ (by rwa [run_lift])

theorem Legal.above (h : Legal e n d f) (hz : z ≤ f.run e) : f.above e z := by
  induction h with
  | leaf h => exact hz
  | rem _ _ hg h₁ h₂ =>
    exact ⟨hz,h₁ (hz.trans (Nat.mod_le ..)),h₂ (hz.trans (Nat.mod_lt _ hg).le)⟩

theorem Legal.bill (h : Legal e n d f) : f.gates+1 = f.leaves ∧ f.leaves ≤ 2^d := by
  induction h with
  | leaf h => exact ⟨rfl,Nat.one_le_pow _ _ (by decide)⟩
  | rem _ _ _ h₁ h₂ =>
    rw [gates,leaves,pow_succ]
    omega

theorem Legal.get (h : Legal e n d f) : Get (Entries e n) d (f.run e) := by
  induction h with
  | leaf h => exact .leaf ⟨_,h,rfl⟩
  | rem _ _ h h₁ h₂ => exact .reduce h₁ h₂ h

theorem realize (h : Get (Entries e n) d x) : ∃ f : Formula, Legal e n d f ∧ f.run e = x := by
  induction h with
  | leaf h =>
    obtain ⟨i,hi,rfl⟩ := h
    exact ⟨.leaf i,.leaf hi,rfl⟩
  | reduce _ _ h h₁ h₂ =>
    obtain ⟨f,hf,rfl⟩ := h₁
    obtain ⟨g,hg,rfl⟩ := h₂
    exact ⟨.rem f g,.rem hf hg h,rfl⟩

theorem Legal.value (h : Legal e n d f) (s : Segment e N) (hn : n ≤ N) :
    Formal.value (e 0) (e 1) (f.row e) = f.run e := by
  induction h with
  | leaf hi => exact entry_value s (hi.trans hn)
  | @rem d f g _ _ _ h₁ h₂ =>
    rw [row,value_submul,h₁,h₂,run,sub_eq_iff_eq_add]
    exact_mod_cast (by rw [mul_comm (f.run e / g.run e),Nat.mod_add_div] :
      f.run e = f.run e % g.run e + (f.run e / g.run e)*g.run e)

end Formula

end ShortGCD.Acceleration.Formal
