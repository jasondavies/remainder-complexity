module

public import ShortGCD.Search.Order

@[expose] public section

/-! # Sorting stored values at a cost of two calls per comparison

The sorted list is known at the current branch of the finite
program. No indices or list structure are stored in the registers.
-/

namespace ShortGCD.Search.Context

variable {W V : Context} {x y : ℕ} {l r : List ℕ} {n : ℕ}

def Loaded (W : Context) (l : List ℕ) := ∀ i ∈ l, W.Has (term i)
def Sorted (W : Context) (l : List ℕ) :=
  l.Pairwise (fun i j => W.Le (term i) (term j))
def Arranged (W : Context) (l : List ℕ) :=
  ∃ u : List ℕ, u.Perm l ∧ W.Sorted u

lemma Sorted.persist (h : W.Sorted l) (e : W.Extends V) : V.Sorted l :=
  List.Pairwise.imp (fun h => Le.persist h e) h

lemma Loaded.persist (h : W.Loaded l) (e : W.Extends V) : V.Loaded l :=
  fun i hi => (h i hi).persist e

lemma Loaded.perm (hv : W.Loaded l) (hr : r.Perm l) : W.Loaded r :=
  fun i hi => hv i (hr.mem_iff.mp hi)

lemma Arranged.reorder (h : W.Arranged l) (hr : l.Perm r) : W.Arranged r := by
  obtain ⟨u,hu,hs⟩ := h
  exact ⟨u,hu.trans hr,hs⟩

lemma Sorted.cons (h : W.Sorted (x::l)) :
    (∀ i ∈ l, W.Le (term x) (term i)) ∧ W.Sorted l :=
  List.pairwise_cons.mp h

lemma Loaded.cons (h : W.Loaded (x::l)) : W.Has (term x) ∧ W.Loaded l :=
  List.forall_mem_cons.mp h

lemma put (hl : W.Sorted (x::l)) (hr : W.Sorted (y::r))
    (hxy : W.Le (term x) (term y)) (ha : W.Arranged (l ++ y::r)) :
    W.Arranged ((x::l) ++ y::r) := by
  obtain ⟨u,hu,hs⟩ := ha
  refine ⟨x::u,hu.cons x,List.pairwise_cons.mpr ⟨?_,hs⟩⟩
  intro i hi
  rcases List.mem_append.mp (hu.mem_iff.mp hi) with hi|hi
  · exact hl.cons.1 i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · exact hxy
  exact hxy.trans (hr.cons.1 i hi)

theorem merge (hn : l.length + r.length ≤ n) (hl : W.Sorted l) (hr : W.Sorted r)
    (hL : W.Loaded l) (hR : W.Loaded r) :
    W.Plan (2*n) (fun V => V.Arranged (l++r)) := by
  induction n generalizing l r W with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact Plan.done ⟨r,.refl r,hr⟩
  | succ n ih =>
    cases l with
    | nil => exact Plan.done ⟨r,.refl r,hr⟩
    | cons x l =>
      cases r with
      | nil => exact Plan.done ⟨_,by rw [List.append_nil],hl⟩
      | cons y r =>
        simp only [List.length_cons] at hn
        rw [show 2*(n+1) = 2 + 2*n by omega]
        apply (Plan.compare hL.cons.1 hR.cons.1).bind
        intro V hv he
        rcases he with he|he
        · have tail := ih (l := l) (r := y::r) (by simp; omega)
            (hl.cons.2.persist hv) (hr.persist hv) (hL.cons.2.persist hv) (hR.persist hv)
          apply tail.weaken le_rfl
          intro U hu hh
          exact put (hl.persist (hv.trans hu)) (hr.persist (hv.trans hu)) (he.persist hu) hh
        · have tail := ih (l := r) (r := x::l) (by simp; omega)
            (hr.cons.2.persist hv) (hl.persist hv) (hR.cons.2.persist hv) (hL.persist hv)
          apply tail.weaken le_rfl
          intro U hu hh
          exact (put (hr.persist (hv.trans hu)) (hl.persist (hv.trans hu))
            (he.persist hu) hh).reorder List.perm_append_comm

theorem sort (hs : W.Loaded l) (hn : l.length ≤ 2^n) :
    W.Plan (2*n*l.length) (fun V => V.Arranged l) := by
  induction n generalizing W l with
  | zero =>
    apply Plan.done
    refine ⟨l,.refl l,?_⟩
    cases l with
    | nil => exact .nil
    | cons x l =>
      have he : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons,pow_zero] at hn; omega)
      subst l
      simp [Sorted]
  | succ n ih =>
    let a := l.take (2^n)
    let b := l.drop (2^n)
    have he : a++b = l := List.take_append_drop ..
    have len : a.length+b.length = l.length := by rw [← List.length_append,he]
    have ha : a.length ≤ 2^n := by simp [a]
    have hb : b.length ≤ 2^n := by
      rw [pow_succ] at hn
      simp only [b,List.length_drop]
      omega
    have hA : W.Loaded a := fun i hi => hs i (he ▸ List.mem_append_left b hi)
    have hB : W.Loaded b := fun i hi => hs i (he ▸ List.mem_append_right a hi)
    have hcost : 2*(n+1)*l.length = 2*n*a.length+(2*n*b.length+2*l.length) := by
      rw [← len]; ring
    rw [hcost]
    apply (ih hA ha).bind
    rintro V hv ⟨u,hu,hU⟩
    apply (ih (hB.persist hv) hb).bind
    rintro R hr ⟨v,hv',hV⟩
    have hu' := hv.trans hr
    have hlen : u.length+v.length ≤ l.length := by
      rw [hu.length_eq,hv'.length_eq,len]
    apply (merge hlen (hU.persist hr) hV ((hA.persist hu').perm hu)
      ((hB.persist hu').perm hv')).weaken le_rfl
    intro T _ ht
    exact ht.reorder (by rw [← he]; exact hu.append hv')

lemma Sorted.comparable (hs : W.Sorted l) (hx : x ∈ l) (hy : y ∈ l) :
    W.Comparable (term x) (term y) := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    rcases List.mem_cons.mp hx with rfl|hx'
    · rcases List.mem_cons.mp hy with rfl|hy'
      · exact .inl (fun _ _ => le_rfl)
      exact .inl (hs.cons.1 _ hy')
    rcases List.mem_cons.mp hy with rfl|hy'
    · exact .inr (hs.cons.1 _ hx')
    exact ih hs.cons.2 hx' hy'

end ShortGCD.Search.Context
