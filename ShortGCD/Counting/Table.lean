module

public import ShortGCD.Counting.Supports
public import ShortGCD.Counting.Joint
public import ShortGCD.Counting.Advice

@[expose] public section

/-! # A graph with all advice modes on one support
-/

noncomputable section

namespace ShortGCD.Counting

open Finset Real
open scoped Classical


/-- Entries are shared by expression. For every compound expression
there is one copy of its equation for each possible advice mode. -/
structure Table (S : Finset Expr) (k : ℕ) where
  graph : Graph (4*k)
  atTerm : Expr → Vertex (4*k)
  mark : Fin (4*k) → Fin 4
  store : ∀ i, graph.term i ∈ S
  right : ∀ e ∈ S, graph.term (atTerm e) = e
  slot : ∀ {u v}, Expr.rem u v ∈ S → ∀ a, ∃ j, mark j = a ∧
    graph.lhs j = atTerm u ∧ graph.rhs j = atTerm v ∧ graph.out j = atTerm (u.rem v)

variable {S : Finset Expr} {k : ℕ}

namespace Table

def leftChild : Expr → Expr
  | .rem u _ => u
  | _ => .a

def rightChild : Expr → Expr
  | .rem _ v => v
  | _ => .b

lemma unfold_entry (h : Corpus S) {e : Expr} (he : e ∈ compound S) :
    leftChild e ∈ S ∧ rightChild e ∈ S ∧ e = .rem (leftChild e) (rightChild e) := by
  cases e with
  | a | b => simp [compound] at he
  | rem u v =>
    have hh := h.parents (compound_mem.mp he)
    exact ⟨hh.1,hh.2,rfl⟩

theorem exists_table (h : Corpus S) (hk : #(compound S) = k) : Nonempty (Table S k) := by
  let e : ↥S ≃ Fin (k+2) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,h.size,hk])
  let ι : ↥S ↪ Vertex (4*k) := e.toEmbedding.trans (Fin.castLEEmb (by omega))
  let _ : Nonempty ↥S := ⟨⟨.a,h.left⟩⟩
  let f := Function.invFun ι
  let row := fun i : Vertex (4*k) => (f i).val
  let rep := fun u : Expr => if hu : u ∈ S then ι ⟨u,hu⟩ else ι ⟨.a,h.left⟩
  have he (u : Expr) (hu : u ∈ S) : row (rep u) = u := by
    have hi := Function.leftInverse_invFun ι.injective
    simp only [row,rep,hu,↓reduceDIte, f,hi _]
  let all : Fin (4*k) ≃ (Fin 4 × ↥(compound S)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,
      Fintype.card_coe,hk])).symm
  let t (i : Fin (4*k)) := (all i).2.val
  have ht (i : Fin (4*k)) : t i ∈ compound S := (all i).2.property
  let g : Graph (4*k) := {
    term := row
    lhs := fun i => rep (leftChild (t i))
    rhs := fun i => rep (rightChild (t i))
    out := fun i => rep (t i)
    equation := by
      intro i
      obtain ⟨hl,hr,hout⟩ := unfold_entry h (ht i)
      rw [he _ (mem_erase.mp (mem_erase.mp (ht i)).2).2,he _ hl,he _ hr]
      exact hout
    depth := by
      intro i
      exact (h.depth (f i).property).trans (by omega)
  }
  refine ⟨⟨g,rep,fun i => (all i).1,fun i => (f i).property,he,?_⟩⟩
  intro u v hu a
  let p : Fin 4 × ↥(compound S) := (a,⟨.rem u v,compound_mem.mpr hu⟩)
  refine ⟨all.symm p,?_⟩
  simp [g,t,p,leftChild,rightChild]

end Table

lemma product_image_le {α β : Type} [DecidableEq β] {r : α → β}
    {p : α → ℕ} {q : β → ℕ} (A : Finset α)
    (hp : ∀ i ∈ A, 0 < p i) (he : ∀ i ∈ A, q (r i) = p i) :
    ∏ j ∈ A.image r, q j ≤ ∏ i ∈ A, p i := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    have hl := ih (fun j hj => hp _ (mem_insert_of_mem hj))
      (fun j hj => he _ (mem_insert_of_mem hj))
    rw [image_insert,prod_insert hi]
    by_cases hh : r i ∈ B.image r
    · rw [insert_eq_of_mem hh]
      exact hl.trans (Nat.le_mul_of_pos_left _ (hp i (mem_insert_self ..)))
    rw [prod_insert hh,he i (mem_insert_self ..)]
    exact Nat.mul_le_mul_left _ hl

end ShortGCD.Counting
