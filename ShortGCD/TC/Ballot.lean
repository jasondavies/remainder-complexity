module

public import ShortGCD.TC.Tiny
public import ShortGCD.Parallel.Threshold

@[expose] public section

/-! # Unweighted threshold gates with a choice of polarity for every incoming wire
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

variable {X α : Type} {A : Context X} {B d e k n m t w : ℕ}
  {f g : X → Prop} {u : α → X → Prop}

/-- A vote can be made for a bit or for its complement. -/
def vote (s : Bool) (P : Prop) : ℕ :=
  if P then s.toNat else (!s).toNat

def win [Fintype α] (u : α → X → Prop) (s : α → Bool) (q : ℕ) (x : X) :=
  q ≤ ∑ i, vote (s i) (u i x)

structure Request (X : Type) (B : ℕ) where
  voters : Type
  finite : Fintype voters
  card : Fintype.card voters ≤ B
  below : voters → X → Prop
  sign : voters → Bool
  quota : ℕ
  fits : quota ≤ B+1

attribute [instance] Request.finite

def Request.out (r : Request X B) := win r.below r.sign r.quota

inductive Formula (A : Context X) (B : ℕ) : ℕ → (X → Prop) → Prop
  | input {f : X → ℕ} : A.input f → Formula A B 0 (fun x => f x = 1)
  | gate {d : ℕ} (r : Request X B) : (∀ i, Formula A B d (r.below i)) →
      Formula A B (d+1) r.out

namespace Formula

theorem expose (h : Formula A B (d+1) f) :
    ∃ r : Request X B, (∀ i, Formula A B d (r.below i)) ∧ f = r.out := by
  cases h with
  | gate r hr => exact ⟨r,hr,rfl⟩

theorem top [Fintype α] (hu : ∀ i, Formula A B d (u i)) (hc : Fintype.card α ≤ B)
    (s : α → Bool) (q : ℕ) (hq : q ≤ B+1) : Formula A B (d+1) (win u s q) :=
  gate ⟨α,inferInstance,hc,u,s,q,hq⟩ hu

theorem fixed (P : Prop) : Formula A B (d+1) (fun _ => P) := by
  let r : Request X B := ⟨Empty,inferInstance,by simp,fun _ _ => False,fun _ => true,
    if P then 0 else 1,by split <;> omega⟩
  have hr : Formula A B (d+1) r.out := gate r (fun i => nomatch i)
  convert hr using 1
  funext x
  by_cases h : P <;> simp [h,r,Request.out,win]

theorem unary (hB : 0 < B) (h : Formula A B d f) (s : Bool) :
    Formula A B (d+1) (fun x => 1 ≤ vote s (f x)) := by
  have hv := top (fun _ : Unit => h) (by simp; omega) (fun _ => s) 1 (by omega)
  convert hv using 1
  funext x
  simp [win]

theorem pass (hB : 0 < B) (h : Formula A B d f) : Formula A B (d+1) f := by
  convert unary hB h true using 1
  funext x
  by_cases hh : f x <;> simp [vote,hh]

theorem raise (h : Formula A B d f) (hB : 0 < B) (he : d ≤ e) : Formula A B e f := by
  induction e, he using Nat.le_induction with
  | base => exact h
  | succ e _ ih => exact pass hB ih

theorem leaf {v} (hv : A.input v) (hB : 0 < B) (P : ℕ → Prop) :
    Formula A B 1 (fun x => P (v x)) := by
  have ha := fun x => show v x = 0 ∨ v x = 1 by have := A.bit v hv x; omega
  have hh : Formula A B 0 (fun x => v x = 1) := input hv
  by_cases h₀ : P 0 <;> by_cases h₁ : P 1
  · convert (fixed (A:=A) (B:=B) (d:=0) True) using 1
    funext x
    rcases ha x with h|h <;> simp [h,h₀,h₁]
  · convert unary hB hh false using 1
    funext x
    rcases ha x with h|h <;> simp [h,h₀,h₁,vote]
  · convert pass hB hh using 1
    funext x
    rcases ha x with h|h <;> simp [h,h₀,h₁]
  · convert (fixed (A:=A) (B:=B) (d:=0) False) using 1
    funext x
    rcases ha x with h|h <;> simp [h,h₀,h₁]

end Formula

end ShortGCD.TC
