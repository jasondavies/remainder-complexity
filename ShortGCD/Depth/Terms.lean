module

public import ShortGCD.Depth.Rates

@[expose] public section

/-! # Arbitrary nesting of arithmetic and conditionals

A branch compares two integer terms. Both arguments and both candidate
results may be conditional. The lower bound uses the full arithmetic
vocabulary. The upper bound uses only addition and quotient.
-/

namespace ShortGCD.ClosureDepth

open Real Finset

inductive Operator
  | add | sub | quot | mod

def Operator.apply : Operator → ℤ → ℤ → ℤ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .quot => iq
  | .mod => rem

inductive Term (ι : Type) where
  | zero
  | one
  | var (i : ι)
  | op (f : Operator) (u v : Term ι)
  | branch (s t yes no : Term ι)

variable {ι : Type}

def Term.value (x : ι → ℤ) : Term ι → ℤ
  | .zero => 0
  | .one => 1
  | .var i => x i
  | .op f u v => f.apply (u.value x) (v.value x)
  | .branch s t u v => if s.value x = t.value x then u.value x else v.value x

def Term.height : Term ι → ℕ
  | .zero | .one | .var _ => 0
  | .op _ u v => max u.height v.height + 1
  | .branch s t u v => max (max s.height t.height) (max u.height v.height)

/-- The sublanguage used for the upper bound. -/
def Term.basic : Term ι → Prop
  | .zero | .one | .var _ => True
  | .op f u v => (f = .add ∨ f = .quot) ∧ u.basic ∧ v.basic
  | .branch s t u v => s.basic ∧ t.basic ∧ u.basic ∧ v.basic

/-- Logical selection cannot escape a closure stage. -/
theorem Term.mem_stage (a b : ℤ) (x : ι → ℤ)
    (h : ∀ i, x i ∈ stage a b 0) (t : Term ι) :
    t.value x ∈ stage a b t.height := by
  induction t with
  | zero | one => simp [value, height, stage]
  | var i => exact h i
  | op f u v hu hv =>
    refine Or.inr ⟨_, stage_mono _ _ (le_max_left u.height v.height) hu,
      _, stage_mono _ _ (le_max_right u.height v.height) hv, ?_⟩
    cases f <;> simp [value, Operator.apply]
  | branch s t u v _ _ hu hv =>
    rw [value,height]
    split
    · exact stage_mono _ _ (le_max_of_le_right (le_max_left ..)) hu
    · exact stage_mono _ _ (le_max_of_le_right (le_max_right ..)) hv

def Expr.lift (i : ι) : Expr → Term ι
  | .zero => .zero
  | .one => .one
  | .input => .var i
  | .add s t => .op .add (s.lift i) (t.lift i)
  | .quot s t => .op .quot (s.lift i) (t.lift i)

def Lookup.lift : Lookup ι → Term ι
  | .leaf i s => s.lift i
  | .branch i s t u v => .branch (s.lift i) (t.lift i) u.lift v.lift

variable (x : ι → ℕ) (i : ι)

lemma Expr.lift_cost (t : Expr) :
    (t.lift i).height = t.height ∧ (t.lift i).basic := by
  induction t <;> simp_all [lift,height,Term.height,Term.basic]

lemma Expr.lift_value (t : Expr) :
    (t.lift i).value (fun j => x j) = (t.eval (x i) : ℤ) := by
  induction t with
  | zero | one | input => simp [lift,eval,Term.value]
  | add s t hs ht => simp [lift,eval,Term.value,Operator.apply,hs,ht]
  | quot s t hs ht =>
    by_cases h : t.eval (x i) = 0
    · simp [lift,eval,Term.value,Operator.apply,hs,ht,iq,h]
    · simp [lift,eval,Term.value,Operator.apply,hs,ht,iq,h,Int.natCast_ediv,Int.floor_div_natCast]

theorem Lookup.lift_cost (t : Lookup ι) :
    t.lift.height = t.arithDepth ∧ t.lift.basic := by
  induction t with
  | leaf i s => exact s.lift_cost i
  | branch i s t u v hu hv =>
    simp [lift,arithDepth,Term.height,Term.basic,(s.lift_cost i).1,(t.lift_cost i).1,
      (s.lift_cost i).2,(t.lift_cost i).2,hu.1,hu.2,hv.1,hv.2]

theorem Lookup.lift_value (t : Lookup ι) :
    t.lift.value (fun j => x j) = (t.eval x : ℤ) := by
  induction t with
  | leaf i s => exact s.lift_value x i
  | branch i s t u v hu hv =>
    simp [lift,Term.value,eval,Expr.lift_value,hu,hv]

/-- One and the same term is correct on the positive square. -/
def Term.solves (N : ℕ) (t : Term Bool) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a ≤ N → b ≤ N →
    t.value (fun i => coords a b i) = (Nat.gcd a b : ℤ)

noncomputable def worst (N : ℕ) :=
  (Icc 1 N).sup (fun a => (Icc 1 a).sup (fun b => depth a b))

noncomputable def minimum (N : ℕ) :=
  sInf {h : ℕ | ∃ t : Term Bool, t.solves N ∧ t.height = h}

variable {N a b : ℕ}

/-- An unrestricted term has to pay the pointwise depth on the worst input. -/
theorem Term.worst_le {t : Term Bool} (ht : t.solves N) : worst N ≤ t.height := by
  apply Finset.sup_le
  intro a ha
  obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
  apply Finset.sup_le
  intro b hb
  obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
  apply Nat.sInf_le
  simp only [Set.mem_ofPred_eq, Int.gcd_natCast_natCast]
  rw [← ht a b ha₁ hb₁ ha₂ (hb₂.trans ha₂)]
  apply t.mem_stage
  intro i
  cases i <;> simp [coords,stage]

open Fast

theorem basic_table {r : ℝ} (hr : 1 < r) (he : r^3 = r^2+1) (hn : 2 ≤ N) :
    ∃ t : Term Bool, t.solves N ∧ t.basic ∧ t.height ≤ ⌈logb r (logb 2 N)⌉₊+6 := by
  obtain ⟨u,hu,hc⟩ := finite_table N (budget_spec hr he N hn)
  refine ⟨u.lift,?_,u.lift_cost.2,u.lift_cost.1.trans_le hc⟩
  intro a b ha hb hua hub
  rw [Lookup.lift_value,hu a b ha hb hua hub]

/-- The two optima in the paper for the full arithmetic language. -/
theorem optima {r : ℝ} (hr : 1 < r) (he : r^3 = r^2+1) (N : ℕ) (hn : 4096 ≤ N) :
    logb 3 (logb 2 N / 12) < worst N ∧ worst N ≤ minimum N ∧
    minimum N ≤ ⌈logb r (logb 2 N)⌉₊+6 := by
  obtain ⟨t,ht,_,hh⟩ := basic_table hr he (by omega : 2 ≤ N)
  let H := {h : ℕ | ∃ t : Term Bool, t.solves N ∧ t.height = h}
  have hmem : t.height ∈ H := ⟨t,ht,rfl⟩
  obtain ⟨a,b,hb,hle,ha,hd⟩ := Pell.log_bound N hn
  refine ⟨hd.trans_le ?_,?_,(Nat.sInf_le hmem).trans hh⟩
  · have hw : depth a b ≤ worst N :=
      (Finset.le_sup (f := fun i : ℕ => depth a i) (mem_Icc.mpr ⟨hb,hle.le⟩)).trans
        (Finset.le_sup (f := fun a : ℕ => (Icc 1 a).sup (fun i => depth a i))
          (mem_Icc.mpr ⟨hb.trans hle.le,ha⟩))
    exact_mod_cast hw
  · obtain ⟨s,hs,heq⟩ := Nat.sInf_mem (show H.Nonempty from ⟨_,hmem⟩)
    exact (Term.worst_le hs).trans_eq heq

end ShortGCD.ClosureDepth
