module

public import ShortGCD.Parallel.Binary

@[expose] public section

/-! # Simulating unweighted threshold circuits
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

variable {X : Type} {P n m t : ℕ} {s r : Finset ℕ} {f : X → ℕ}

/-- Positive and complemented wires both count toward the fan-in. -/
structure Gate (n : ℕ) where
  yes : Fin n → ℕ
  no : Fin n → ℕ
  quota : Fin (n+2)
  fan : ∑ i, (yes i + no i) ≤ n

abbrev Level (n : ℕ) := Fin n → Gate n
abbrev Row (n : ℕ) := Fin n → ℕ

def Gate.vote (g : Gate n) (i : Fin n) (r : ℕ) := if r = 0 then g.no i else g.yes i

def Gate.poll (g : Gate n) (v : Row n) := ∑ i, g.vote i (v i)

def Gate.output (g : Gate n) (v : Row n) := if g.quota.val ≤ g.poll v then 1 else 0

def operate (net : List (Level n)) (v : Row n) : Row n :=
  net.foldl (fun u level i => (level i).output u) v

def binary (n x : ℕ) : Row n := fun i => digit 2 x i

def value (addr : Fin (m+1) → Fin n) (v : Row n) :=
  ∑ i, 2^i.val * v (addr i)

structure Threshold (n m : ℕ) where
  levels : List (Level n)
  num : Fin (m+1) → Fin n
  den : Fin (m+1) → Fin n

def Threshold.state (A : Threshold n m) (x : ℕ) :=
  operate A.levels (binary n x)

def Threshold.correct (A : Threshold n m) : Prop :=
  ∀ x < 2^(2*m), Close m x (value A.num (A.state x)) (value A.den (A.state x))

theorem Gate.le (g : Gate n) (v : Row n) : g.poll v ≤ n := by
  apply le_trans _ g.fan
  apply sum_le_sum
  intro i _
  unfold vote
  split <;> omega

variable {start : X → State} {v : X → Row n}

theorem Grid.level (h : Grid P n s) (hr : Ready s t start v) (L : Level n) :
    Ready s (t+1) start (fun x i => (L i).output (v x)) := by
  apply hr.step h.prime_min h.positions
  intro i
  have hh : n < capacity n := (Nat.lt_add_of_pos_right (by decide : 0 < 3)).trans h.small
  exact ⟨fun x => (L i).poll (v x),⟨(L i).vote,fun _ => rfl⟩,
    fun x => ((L i).le _).trans_lt hh,
    fun k => if (L i).quota.val ≤ k then 1 else 0,fun _ => rfl⟩

theorem Grid.operate (h : Grid P n s) (hr : Ready s t start v) (net : List (Level n)) :
    Ready s (t+net.length) start (fun x => Parallel.operate net (v x)) := by
  induction net generalizing t v with
  | nil => exact hr
  | cons L rest ih =>
    rw [List.length_cons,show t+(rest.length+1) = t+1+rest.length by omega]
    exact ih (h.level hr L)

theorem output_form (addr : Fin (m+1) → Fin n) (v : X → Row n) :
    Form v (fun x => value addr (v x)) :=
  Form.sum (l:=univ) (f:=fun x i => 2^i.val * v x (addr i))
    (fun i => Form.single (addr i) (2^i.val * ·))

theorem Grid.compile (h : Grid P n s) (hm : 2*m ≤ n) (A : Threshold n m)
    (ha : A.correct) :
    ∃ D : Network, D.steps.length = 5+A.levels.length ∧ Solves P s D m := by
  let f : Fin (2^(2*m)) → ℕ := Fin.val
  have hf : ∀ x, f x < 2^n :=
    fun x => x.isLt.trans_le (Nat.pow_le_pow_right (by decide) hm)
  have hr : Ready s 5 (input ∘ f) (Parallel.binary n ∘ f) := h.binary hf
  obtain ⟨net,ht,slot,dec,he⟩ := h.operate hr A.levels
  have hs : n+3 ≤ P := h.small.le.trans (h.size_le.trans h.size)
  have hp : 2^m ≤ limit P :=
    Nat.pow_le_pow_right (by decide) ((show m ≤ P by omega).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  let u x := run s net (input (f x))
  obtain ⟨a,h₁,h₂⟩ := (output_form A.num (A.state ∘ f)).table
    (fun x => (ha _ x.isLt).num.trans hp) u slot dec he
  obtain ⟨b,h₃,h₄⟩ := (output_form A.den (A.state ∘ f)).table
    (fun x => (ha _ x.isLt).den.trans hp) u slot dec he
  refine ⟨⟨net,a,b⟩,ht,h₁,h₃,?_⟩
  intro x hx
  let y : Fin (2^(2*m)) := ⟨x,hx⟩
  change Close m x (read s a (u y)) (read s b (u y))
  rw [h₂,h₄]
  exact ha x hx

end ShortGCD.Parallel
