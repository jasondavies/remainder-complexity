module

public import ShortGCD.Counting.Table

@[expose] public section

/-! # Transporting cuts and advice through a many-to-one graph map
-/

noncomputable section

namespace ShortGCD.Counting

open Finset Real
open scoped Classical

variable {k l X Y : ℕ} {G : Finset Point} {x : Point}

/-- A projection can identify repeated expressions. If the advice
mode differs, their corresponding equations must remain separate. -/
structure Projection (g : Graph l) (d : Guide l) (h : Graph k) (e : Guide k) where
  v : Vertex l → Vertex k
  j : Fin l → Fin k
  term : ∀ i, h.term (v i) = g.term i
  lhs : ∀ i, h.lhs (j i) = v (g.lhs i)
  rhs : ∀ i, h.rhs (j i) = v (g.rhs i)
  out : ∀ i, h.out (j i) = v (g.out i)
  mode : ∀ i, e.2 (j i) = d.2 i
  rest : ∀ i, i ∉ univ.image j → e.2 i = 0
  supplies : e.1 = d.1.image v

namespace Projection

variable {g : Graph l} {d : Guide l} {h : Graph k} {e : Guide k}
  (p : Projection g d h e)

lemma eval (i : Vertex l) : h.val x (p.v i) = g.val x i := by rw [Graph.val,p.term]; rfl

lemma known {r i : Vertex l} (ha : g.Known d r i) :
    h.Known e (p.v r) (p.v i) := by
  induction ha with
  | start => exact .start
  | given i hi =>
    apply Graph.Known.given
    rw [p.supplies]
    exact mem_image_of_mem _ hi
  | forward i _ _ lh rh =>
    rw [←p.lhs] at lh
    rw [←p.rhs] at rh
    rw [←p.out]
    exact .forward _ lh rh
  | dividend i hd _ _ rh oh =>
    rw [←p.rhs] at rh
    rw [←p.out] at oh
    rw [←p.lhs]
    exact .dividend _ ((p.mode i).trans hd) rh oh
  | divisor i hd _ _ lh oh =>
    rw [←p.lhs] at lh
    rw [←p.out] at oh
    rw [←p.rhs]
    exact .divisor _ (by rw [p.mode]; exact hd) lh oh

lemma bill (i : Fin l) : h.bill x e (p.j i) = g.bill x d i := by
  simp only [Graph.bill,Graph.first,Graph.second,p.mode,p.lhs,p.rhs,p.out,p.eval]

lemma noop (i : Fin k) (hi : i ∉ univ.image p.j) : h.bill x e i = 1 := by
  simp [Graph.bill,Graph.first,Graph.second,p.rest i hi,Divisor.band]

include p in
lemma price (hx : Box X x) (hg : g.Strict x) (hh : h.Strict x) :
    h.price e x ≤ g.price d x := by
  rw [Graph.price_eq hx hg,Graph.price_eq hx hh,p.supplies]
  apply Nat.mul_le_mul
  · exact product_image_le _ (fun i _ => Expr.pos hx (hg i)) (fun i _ => p.eval i)
  rw [←prod_subset (subset_univ (univ.image p.j)) (fun i _ hi => p.noop i hi)]
  exact product_image_le _ (fun i _ => by unfold Graph.bill; positivity) (fun i _ => p.bill i)

def flags (a : Flags l) : Flags k :=
  ⟨p.v a.root,p.v a.anchor,a.cut.image p.v,a.target,e⟩

theorem valid {a : Flags l} (hx : Box X x) (hh : h.Strict x) (hd : d = a.guide)
    (ha : g.Valid G Y x a) : h.Valid G Y x (p.flags a) := by
  subst d
  refine ⟨hh, (p.eval _).trans ha.hit,ha.active.image _,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    simp only [flags,p.term]
    exact ha.small r hr
  · intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    exact p.known (ha.recover r hr)
  · change (a.cut.image p.v).gcd (h.val x) ≤ _
    rw [gcd_image,show h.val x ∘ p.v = g.val x from funext fun i => p.eval i]
    exact ha.gcd
  apply le_trans _ ha.cheap
  unfold Graph.cost
  simp only [flags,p.term]
  exact Nat.mul_le_mul_left _ (p.price hx ha.strict hh)

end Projection

namespace Table

variable {S : Finset Expr} {g : Graph l} (t : Table S k)

lemma lift (hs : g.support = S) (d : Guide l) : ∃ e, Nonempty (Projection g d t.graph e) := by
  have hu (i : Vertex l) : g.term i ∈ S := hs ▸ support_mem.mpr ⟨i,rfl⟩
  have he (i : Fin l) : (g.term (g.lhs i)).rem (g.term (g.rhs i)) ∈ S :=
    g.equation i ▸ hu (g.out i)
  have hj (i : Fin l) := t.slot (he i) (d.2 i)
  choose j hm hl hr ho using hj
  let f := t.atTerm ∘ g.term
  let e : Guide (4*k) := (d.1.image f, fun i => if i ∈ univ.image j then t.mark i else 0)
  refine ⟨e,⟨⟨f,j,fun i => t.right _ (hu i),hl,hr,?_,?_,?_,rfl⟩⟩⟩
  · intro i
    simp only [f,Function.comp_apply,g.equation,ho]
  · intro i
    simp [e,mem_image_of_mem j (mem_univ i),hm]
  intro i hi
  simp [e,hi]

theorem covers (hs : g.support = S) (hG : ∀ x ∈ G, Box X x) (Y : ℕ) :
    g.cheap G Y ⊆ t.graph.cheap G Y := by
  intro x hx
  obtain ⟨hg,a,ha⟩ := Graph.mem_cheap.mp hx
  obtain ⟨e,⟨p⟩⟩ := t.lift hs a.guide
  have ht : t.graph.Strict x := by
    intro i
    have he : t.graph.term i ∈ g.support := by rw [hs]; exact t.store i
    obtain ⟨j,hj⟩ := support_mem.mp he
    rw [←hj]
    exact ha.strict j
  exact Graph.mem_cheap.mpr ⟨hg,_,p.valid (hG _ hg) ht rfl ha⟩

end Table

end ShortGCD.Counting
