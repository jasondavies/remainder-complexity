module

public import ShortGCD.Counting.Backward
public import ShortGCD.Packed.Graphs

@[expose] public section

/-! # Reading straight-line programs as graphs

Entries in both lists are newest first. Out-of-range indices are
wrapped only to make the translation total. The run correspondence
uses the original indices on every well-formed execution.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

open Packed.Graph

variable {k a b : ℕ} {c : Code} {v : List ℕ}

def Graph.add (g : Graph k) (i j : Vertex k) : Graph (k+1) where
  term := Fin.cons (.rem (g.term i) (g.term j)) g.term
  lhs := Fin.cons i.succ fun z => (g.lhs z).succ
  rhs := Fin.cons j.succ fun z => (g.rhs z).succ
  out := Fin.cons 0 fun z => (g.out z).succ
  equation := by
    intro z
    cases z using Fin.cases with
    | zero => simp
    | succ z => simpa using g.equation z
  depth := by
    intro z
    cases z using Fin.cases with
    | zero => simpa [Expr.depth] using And.intro (g.depth i) (g.depth j)
    | succ z => simpa using (g.depth z).trans (Nat.le_succ _)

lemma add_zero (g : Graph k) (i j : Vertex k) :
    (g.add i j).term 0 = .rem (g.term i) (g.term j) := by
  simp [Graph.add]

lemma add_succ (g : Graph k) (i j z : Vertex k) :
    (g.add i j).term z.succ = g.term z := by
  simp [Graph.add]

def inputs : Graph 0 where
  term := ![.a, .b]
  lhs := Fin.elim0
  rhs := Fin.elim0
  out := Fin.elim0
  equation := fun z => z.elim0
  depth := by intro i; fin_cases i <;> exact Nat.le_refl _

def index (k i : ℕ) : Vertex k := ⟨i % (k+2), Nat.mod_lt i (by omega)⟩

def compile : (c : Code) → Graph c.length
  | [] => inputs
  | (i,j)::c => (compile c).add (index _ i) (index _ j)

lemma has_inputs (c : Code) :
    ∃ i j, (compile c).term i = .a ∧ (compile c).term j = .b := by
  induction c with
  | nil => exact ⟨0, 1, rfl, rfl⟩
  | cons p c ih =>
    obtain ⟨i,j,hi,hj⟩ := ih
    refine ⟨i.succ, j.succ, ?_, ?_⟩ <;> simp [compile, add_succ, hi, hj]

private lemma ref_eq {i x : ℕ} (h : Run a b c v)
    (hh : ∀ z : Vertex c.length, v[z.val]? = some ((compile c).val (a,b) z))
    (hi : v[i]? = some x) : (compile c).val (a,b) (index _ i) = x := by
  have ht := (List.getElem?_eq_some_iff.mp hi).choose
  rw [h.len] at ht
  have hx := hh (index _ i)
  rw [show (index c.length i).val = i from Nat.mod_eq_of_lt ht, hi] at hx
  exact (Option.some.inj hx).symm

theorem compile_run (h : Run a b c v) :
    (compile c).Strict (a,b) ∧
      ∀ z : Vertex c.length, v[z.val]? = some ((compile c).val (a,b) z) := by
  induction h with
  | start =>
    constructor
    · intro z; fin_cases z <;> trivial
    · intro z; fin_cases z <;> rfl
  | @step c v i j x y h hi hj hp hlt hm _ ih =>
    have ei := ref_eq h ih.2 hi
    have ej := ref_eq h ih.2 hj
    unfold Graph.val at ei ej
    rw [compile]
    constructor
    · intro z
      cases z using Fin.cases with
      | zero =>
        rw [add_zero, Expr.Strict, ei, ej]
        exact ⟨ih.1 _, ih.1 _, hp, hlt, hm⟩
      | succ z => rw [add_succ]; exact ih.1 _
    · intro z
      cases z using Fin.cases with
      | zero => simp [Graph.val, add_zero, Expr.val, ei, ej]
      | succ z => simpa [Graph.val, add_succ] using ih.2 z

theorem compile_hit (h : Hit c a b) :
    (compile c).Strict (a,b) ∧ (compile c).val (a,b) 0 = 1 := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨hs,hw⟩ := compile_run hv
  exact ⟨hs, (Option.some.inj (hw 0)).symm⟩

end ShortGCD.Counting
