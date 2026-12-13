module

public import ShortGCD.Deterministic.Main
public import ShortGCD.RegisterRecursion

@[expose] public section

/-! # Transfer to deterministic tail recursion

The finite register program also gives a recursive program with
exactly one body per function symbol. The translation preserves
remainder calls and bounds both machine stacks even on prefixes.
-/

noncomputable section

namespace ShortGCD.Deterministic.Tail

open Register Recursive

variable {k : ℕ} (P : Program k)

abbrev Sym := Fin (P.L+1)

def body := Register.compile P.line

def pick (i : Fin k) : Fin 2 := if i.val = 1 then 1 else 0

def entry : RExpr k (Sym P) 2 := Register.head 0 pick

def start (a b : ℕ) : Machine.State (arity k (Sym P)) :=
  ⟨[.eval (.mk ![a,b] (entry P))],[]⟩

def halt (z : ℕ) : Machine.State (arity k (Sym P)) := ⟨[],[.nat z]⟩

theorem singleton (hd : P.Deterministic) (f : Sym P) :
    ∃ e, body P f = {e} := by
  have h := hd f
  unfold body compile
  cases he : P.line f with
  | halt t => exact ⟨t.toExpr,rfl⟩
  | cmds cs =>
    rw [he] at h
    obtain ⟨c,rfl⟩ := h
    refine ⟨c.toExpr,?_⟩
    ext e
    simp [Set.mem_singleton_iff,eq_comm]

theorem run (a b c z : ℕ) :
    Machine.Steps (body P) (start P a b) c (halt P z) ↔
      P.Returns (TailProgram.inputs k a b) c z := by
  have hi : ![a,b] ∘ (pick (k:=k)) = TailProgram.inputs k a b := by
    funext i
    simp only [Function.comp,pick,TailProgram.inputs]
    split <;> rfl
  unfold start halt entry body
  rw [← Machine.eval_iff_steps,Register.eval_iff_halts,hi]
  rfl

theorem bounded {a b c : ℕ} {t : Machine.State (arity k (Sym P))}
    (h : Machine.Steps (body P) (start P a b) c t) :
    t.control.length+t.values.length ≤ 2*k+4 :=
  Register.stacks_bounded P.line 0 pick h

theorem correct (h : Efficient P) (a b c z : ℕ)
    (hu : Machine.Steps (body P) (start P a b) c (halt P z)) :
    z = Nat.gcd a b ∧ c ≤ time P a b :=
  (h.total a b).standard.correct ((run P a b c z).mp hu)

theorem exceptions (h : Efficient P) {r : ℝ} (hr : 0 < r) :
    {x : ℕ × ℕ | x.1 > x.2 ∧ x.2 ≥ 1 ∧
      ∃ c z, Machine.Steps (body P) (start P x.1 x.2) c (halt P z) ∧
        (c:ℝ) ≥ r*Real.logb 2 x.1}.Finite := by
  refine (h.finite hr).subset ?_
  rintro ⟨a,b⟩ ⟨hab,hb,c,z,hs,hc⟩
  exact ⟨hab,hb,hc.trans (Nat.cast_le.mpr (correct P h a b c z hs).2)⟩

/-- The counterexample on the two-stack recursive machine. -/
theorem counterexample :
    ∃ k ≥ 2, ∃ P : Program k, P.Deterministic ∧
      (∀ f, ∃ e, body P f = {e}) ∧ IsTailRecursive (body P) (entry P) ∧
      (∀ a b c t, Machine.Steps (body P) (start P a b) c t →
        t.control.length+t.values.length ≤ 2*k+4) ∧
      (∀ a b, ∃ c, Machine.Steps (body P) (start P a b) c (halt P (Nat.gcd a b))) ∧
      (∀ a b c z, Machine.Steps (body P) (start P a b) c (halt P z) →
        z = Nat.gcd a b ∧ c ≤ time P a b) ∧
      (∀ r : ℝ, 0 < r → {x : ℕ × ℕ | x.1 > x.2 ∧ x.2 ≥ 1 ∧
        ∃ c z, Machine.Steps (body P) (start P x.1 x.2) c (halt P z) ∧
          (c:ℝ) ≥ r*Real.logb 2 x.1}.Finite) := by
  obtain ⟨k,hk,P,hP,h⟩ := program_exists
  refine ⟨k,hk,P,hP,singleton P hP,compile_tailRecursive _ 0 pick,
    fun _ _ _ _ => bounded P,?_,correct P h,fun _ hr => exceptions P h hr⟩
  intro a b
  obtain ⟨c,hc⟩ := (h.total a b).standard.exists
  exact ⟨c,(run P ..).mpr hc⟩

end ShortGCD.Deterministic.Tail
