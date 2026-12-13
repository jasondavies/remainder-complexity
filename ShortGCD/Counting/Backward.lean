module

public import ShortGCD.Counting.Divisor
public import ShortGCD.Counting.History
public import ShortGCD.Counting.Labels

@[expose] public section

/-! # Numerical labels for a backward reconstruction

A guide specifies which values are supplied and which equations carry
additional data. The set of recoverable vertices is inductively generated.
No order of deductions needs to be encoded.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

abbrev Vertex (k : ℕ) := Fin (k+2)

/-- A graph presented by the unrolled expression at each vertex, with
the operand references of its k calls. Acyclicity at each equation follows
from the expression identity. Distinct vertices may compute equal terms. -/
structure Graph (k : ℕ) where
  term : Vertex k → Expr
  lhs : Fin k → Vertex k
  rhs : Fin k → Vertex k
  out : Fin k → Vertex k
  equation : ∀ i, term (out i) = .rem (term (lhs i)) (term (rhs i))
  depth : ∀ i, (term i).depth ≤ k

/-- The four modes are no advice, quotient, global divisor rank, and
dyadic scale plus local divisor rank. Forward evaluation is always free. -/
abbrev Guide (k : ℕ) := Finset (Vertex k) × (Fin k → Fin 4)

variable {k : ℕ}

namespace Graph

def val (g : Graph k) (x : Point) (v : Vertex k) := (g.term v).val x
def Strict (g : Graph k) (x : Point) := ∀ v, (g.term v).Strict x

variable {g : Graph k} {x y : Point} {a : Guide k} {r v : Vertex k}

lemma eval (g : Graph k) (x : Point) (i : Fin k) :
    g.val x (g.lhs i) % g.val x (g.rhs i) = g.val x (g.out i) := by
  unfold val
  rw [g.equation]
  rfl

lemma inputs (hx : g.Strict x) (i : Fin k) :
    0 < g.val x (g.rhs i) ∧ g.val x (g.rhs i) < g.val x (g.lhs i) := by
  have h := hx (g.out i)
  rw [g.equation] at h
  exact ⟨h.2.2.1, h.2.2.2.1⟩

/-- All rules use the same advice throughout the derivation. -/
inductive Known (g : Graph k) (a : Guide k) (r : Vertex k) : Vertex k → Prop where
  | start : Known g a r r
  | given (v : Vertex k) : v ∈ a.1 → Known g a r v
  | forward (i) : Known g a r (g.lhs i) → Known g a r (g.rhs i) → Known g a r (g.out i)
  | dividend (i) : a.2 i = 1 →
      Known g a r (g.rhs i) → Known g a r (g.out i) → Known g a r (g.lhs i)
  | divisor (i) : (a.2 i = 2 ∨ a.2 i = 3) →
      Known g a r (g.lhs i) → Known g a r (g.out i) → Known g a r (g.rhs i)

def supplied (g : Graph k) (a : Guide k) (x : Point) : Labels (k+2) := fun v =>
  if v ∈ a.1 then g.val x v - 1 else 0

def first (g : Graph k) (a : Guide k) (x : Point) : Labels k := fun i =>
  if a.2 i = 1 then g.val x (g.lhs i) / g.val x (g.rhs i) - 1
  else Divisor.band (decide (a.2 i = 3)) (g.val x (g.rhs i)) (g.val x (g.out i))

noncomputable def second (g : Graph k) (a : Guide k) (x : Point) : Labels k := fun i =>
  if a.2 i = 2 ∨ a.2 i = 3 then
    Divisor.place (g.val x (g.lhs i)) (g.val x (g.rhs i)) (g.val x (g.out i)) (decide (a.2 i = 3))
  else 0

noncomputable def data (g : Graph k) (a : Guide k) (x : Point) : Labels (k+2+(k+k)) :=
  Fin.append (g.supplied a x) (Fin.append (g.first a x) (g.second a x))

noncomputable def price (g : Graph k) (a : Guide k) (x : Point) := weight (g.data a x)

lemma dividend_eq {u v w z : ℕ} (hv : 0 < v) (hu : v < u) (hw : v < w)
    (h : u % v = z) (h' : w % v = z) (he : u / v - 1 = w / v - 1) : u = w := by
  have hq : u / v = w / v := by
    have := Nat.div_pos hu.le hv
    have := Nat.div_pos hw.le hv
    omega
  have ha := Nat.mod_add_div u v
  have hb := Nat.mod_add_div w v
  rw [h, hq] at ha
  rw [h'] at hb
  omega

/-- The recovered value depends only on the known output and the data
attached to this guide, even if the orders of the deductions differ. -/
theorem recover {X : ℕ} (hx : Box X x) (hy : Box X y) (hs : g.Strict x) (ht : g.Strict y)
    (hr : g.val x r = g.val y r) (he : g.data a x = g.data a y)
    (h : g.Known a r v) : g.val x v = g.val y v := by
  obtain ⟨h1, h23⟩ := append_inj he
  obtain ⟨h2, h3⟩ := append_inj h23
  induction h with
  | start => exact hr
  | given v hv =>
    have hval := congrFun h1 v
    simp only [supplied, hv, ↓reduceIte] at hval
    have hp : 0 < g.val x v := Expr.pos hx (hs v)
    have hq : 0 < g.val y v := Expr.pos hy (ht v)
    omega
  | forward i _ _ hl hv =>
    rw [← g.eval x, ← g.eval y, hl, hv]
  | dividend i hi _ _ hv ho =>
    have hq := congrFun h2 i
    simp only [first, hi, ↓reduceIte, hv] at hq
    have hresp := g.eval x i
    have hlt := (inputs hs i).2
    rw [hv, ho] at hresp
    rw [hv] at hlt
    exact dividend_eq (inputs ht i).1 hlt (inputs ht i).2 hresp (g.eval y i) hq
  | divisor i hi _ _ hl ho =>
    have hne : a.2 i ≠ 1 := by omega
    have hb := congrFun h2 i
    have hp := congrFun h3 i
    simp only [first, hne, ↓reduceIte, ho] at hb
    simp only [second, hi, ↓reduceIte, hl, ho] at hp
    have hresp := g.eval x i
    have hlt := (inputs hs i).2
    rw [hl, ho] at hresp
    rw [hl] at hlt
    exact Divisor.recover hlt (inputs hs i).1 hresp (inputs ht i).2 (inputs ht i).1 (g.eval y i) hb hp

end Graph
end ShortGCD.Counting
