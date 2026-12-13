module

public import ShortGCD.Counting.Compile

@[expose] public section

/-! # Counting closed sets of expressions independent of ordering
-/

noncomputable section

namespace ShortGCD.Counting

open Finset Real
open scoped Classical


/-- All expressions of a computation, including both inputs. -/
structure Corpus (S : Finset Expr) : Prop where
  left : .a ∈ S
  right : .b ∈ S
  parents : ∀ {u v}, Expr.rem u v ∈ S → u ∈ S ∧ v ∈ S

def compound (S : Finset Expr) := (S.erase .a).erase .b

def Graph.support {k : ℕ} (g : Graph k) := univ.image g.term

variable {n k : ℕ} {S : Finset Expr} {u v : Expr}

lemma compound_mem : Expr.rem u v ∈ compound S ↔ Expr.rem u v ∈ S := by simp [compound]

lemma Corpus.size (h : Corpus S) : #S = #(compound S) + 2 := by
  have ha := card_erase_add_one h.left
  have hb := card_erase_add_one (mem_erase.mpr ⟨by simp,h.right⟩ : Expr.b ∈ S.erase .a)
  unfold compound
  omega

lemma Corpus.depth (h : Corpus S) (hu : u ∈ S) : u.depth ≤ #(compound S) := by
  let F (i : ℕ) := (compound S).filter fun e => e.depth ≤ i
  have hs : u.depth ≤ #(F u.depth) := by
    induction u with
    | a | b => exact Nat.zero_le _
    | rem u v ih iu =>
      obtain ⟨hu',hv'⟩ := h.parents hu
      have hg : ∀ e : Expr, e.depth ≤ max u.depth v.depth →
          e.depth ≤ #(F e.depth) → e.depth < #(F (Expr.rem u v).depth) := by
        intro e he hc
        have ht : e.depth < (Expr.rem u v).depth := Nat.lt_succ_of_le he
        apply hc.trans_lt (card_lt_card _)
        rw [ssubset_iff_of_subset (show F e.depth ⊆ F (Expr.rem u v).depth from
          fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans ht.le⟩)]
        refine ⟨_,mem_filter.mpr ⟨compound_mem.mpr hu,le_refl _⟩,?_⟩
        exact fun hh => ht.not_ge (mem_filter.mp hh).2
      exact Nat.succ_le_of_lt (max_lt (hg u (le_max_left ..) (ih hu'))
        (hg v (le_max_right ..) (iu hv')))
  exact hs.trans (card_le_card (filter_subset ..))

lemma support_mem {g : Graph k} :
    u ∈ g.support ↔ ∃ i, g.term i = u := by simp [Graph.support]

lemma support_add (g : Graph k) (i j : Vertex k) :
    (g.add i j).support = insert (.rem (g.term i) (g.term j)) g.support := by
  ext e
  simp only [support_mem,mem_insert]
  constructor
  · rintro ⟨r,rfl⟩
    cases r using Fin.cases with
    | zero => exact Or.inl (add_zero ..)
    | succ r => exact Or.inr ⟨r,(add_succ ..).symm⟩
  rintro (rfl|⟨r,rfl⟩)
  · exact ⟨0,add_zero ..⟩
  exact ⟨r.succ,add_succ ..⟩

lemma support_closed (c : Packed.Graph.Code) : Corpus (compile c).support := by
  induction c with
  | nil =>
    refine ⟨support_mem.mpr ⟨0,rfl⟩,support_mem.mpr ⟨1,rfl⟩,?_⟩
    intro u v he
    obtain ⟨i,hi⟩ := support_mem.mp he
    fin_cases i <;> simp [compile,inputs] at hi
  | cons p c ih =>
    obtain ⟨i,j⟩ := p
    rw [compile,support_add]
    refine ⟨mem_insert_of_mem ih.left,mem_insert_of_mem ih.right,?_⟩
    intro u v he
    rcases mem_insert.mp he with he|he
    · obtain ⟨rfl,rfl⟩ := Expr.rem.inj he
      exact ⟨mem_insert_of_mem (support_mem.mpr ⟨_,rfl⟩),
        mem_insert_of_mem (support_mem.mpr ⟨_,rfl⟩)⟩
    exact ⟨mem_insert_of_mem (ih.parents he).1,mem_insert_of_mem (ih.parents he).2⟩

lemma Graph.compound_le {g : Graph k} (h : Corpus g.support) : #(compound g.support) ≤ k := by
  have hs : #g.support ≤ k+2 := card_image_le.trans (by simp [Vertex])
  rw [h.size] at hs
  omega

def terms : ℕ → Finset Expr
  | 0 => {.a, .b}
  | n+1 => insert .a (insert .b ((terms n ×ˢ terms n).image (fun p => p.1.rem p.2)))

lemma mem_terms (hi : u.depth ≤ n) : u ∈ terms n := by
  induction n generalizing u with
  | zero => cases u <;> simp_all [Expr.depth,terms]
  | succ n ih =>
    cases u with
    | a | b => simp [terms]
    | rem u v =>
      simp only [Expr.depth,Nat.succ_le_succ_iff,max_le_iff] at hi
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
        ⟨(u,v),mem_product.mpr ⟨ih hi.1,ih hi.2⟩,rfl⟩))

def ground (k : ℕ) := (terms k).powerset.filter fun S => Corpus S ∧ #(compound S) = k

lemma mem_ground : S ∈ ground k ↔ Corpus S ∧ #(compound S) = k := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_,h⟩⟩
  intro u hu
  exact mem_terms ((h.1.depth hu).trans_eq h.2)

end ShortGCD.Counting
