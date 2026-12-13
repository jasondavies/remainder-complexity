module

public import ShortGCD.Search.Plan

@[expose] public section

/-! # Ordering two stored quantities without an order test

For positive `x,y` put `u = x % y`. Then `x < y` precisely if
`u > 0` and `u % x = 0`. Two calls decide the order. When the
order is already known, one call suffices for the symmetric
remainder, including the zero cases.
-/

namespace ShortGCD.Search.Context

variable {W V : Context} {x y z : Quantity}

def Le (W : Context) (x y : Quantity) := W.Fact (fun p => x p ≤ y p)
def Comparable (W : Context) (x y : Quantity) := W.Le x y ∨ W.Le y x

lemma Le.persist (e : W.Le x y) (h : W.Extends V) : V.Le x y := Fact.persist e h

lemma Le.trans (e : W.Le x y) (e' : W.Le y z) : W.Le x z :=
  fun p h => (e p h).trans (e' p h)

lemma Comparable.persist (e : W.Comparable x y) (h : W.Extends V) : V.Comparable x y :=
  e.imp (fun hl => hl.persist h) (fun hl => hl.persist h)

lemma lt_of_checks {a b : ℕ} (hp : 0 < a%b) (he : a%b%a = 0) : a < b ∨ b = 0 := by
  by_cases hb : b = 0
  · exact .inr hb
  left
  have hl : a ≤ a%b := by
    by_contra! hlo
    rw [Nat.mod_eq_of_lt hlo] at he
    omega
  exact hl.trans_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hb))

namespace Plan

theorem compare (hx : W.Has x) (hy : W.Has y) :
    W.Plan 2 (fun V => V.Comparable x y) := by
  apply split hx
  · intro V _ h
    exact done (.inl (fun p e => (h p e).trans_le (Nat.zero_le _)))
  intro V hv hxp
  apply split (hy.persist hv)
  · intro U _ h
    exact done (.inr (fun p e => (h p e).trans_le (Nat.zero_le _)))
  intro U hu hyp
  have hxu := hx.persist (hv.trans hu)
  have hyu := hy.persist (hv.trans hu)
  apply bind (m := 1) (rem hxu hyu hyp)
  intro R hr ha
  apply split ha
  · intro S hS hs
    apply done
    right
    intro p e
    apply le_of_not_gt
    intro hl
    have he : x p % y p = 0 := hs p e
    rw [Nat.mod_eq_of_lt hl] at he
    exact (hxp p (hu.subset _ (hr.subset _ (hS.subset _ e)))).ne' he
  intro S hs hpos
  have hx' := hxu.persist (hr.trans hs)
  have hxp' := hxp.persist (hu.trans (hr.trans hs))
  apply bind (m := 0) (rem (ha.persist hs) hx' hxp')
  intro T ht hz
  apply split hz
  · intro A hA ea
    apply done
    left
    intro p e
    have hu' := hr.trans (hs.trans (ht.trans hA))
    exact ((lt_of_checks (hpos p (ht.subset _ (hA.subset _ e))) (ea p e)).resolve_right
      (hyp p (hu'.subset _ e)).ne').le
  intro A _ ea
  apply done
  right
  intro p e
  apply le_of_not_gt
  intro hl
  have he : 0 < x p % y p % x p := ea p e
  rw [Nat.mod_eq_of_lt hl,Nat.mod_self] at he
  omega

lemma directed (hx : W.Has x) (hy : W.Has y) (he : W.Le y x) :
    W.Plan 1 (fun V => V.Has fun p => Query.combine (x p) (y p)) := by
  apply split hy
  · intro V hv hz
    apply done
    apply (hy.persist hv).congr
    intro p hp
    simp [Query.combine,hz p hp]
  intro V hv hp
  apply (rem (hx.persist hv) (hy.persist hv) hp).weaken le_rfl
  intro U hu hm
  apply hm.congr
  intro p ep
  have e := he p (hv.subset _ (hu.subset _ ep))
  simp [Query.combine,min_eq_right e,max_eq_left e,(hp _ (hu.subset _ ep)).ne']

lemma known (hx : W.Has x) (hy : W.Has y) (he : W.Comparable x y) :
    W.Plan 1 (fun V => V.Has fun p => Query.combine (x p) (y p)) := by
  rcases he with he|he
  · apply (directed hy hx he).weaken le_rfl
    intro V _ hv
    exact hv.congr (fun _ _ => Query.combine_comm ..)
  exact directed hx hy he

lemma pair (hx : W.Has x) (hy : W.Has y) :
    W.Plan 3 (fun V => V.Has fun p => Query.combine (x p) (y p)) := by
  apply bind (m := 1) (compare hx hy)
  intro V hv he
  exact known (hx.persist hv) (hy.persist hv) he

end Plan

def term (i : ℕ) (p : Input) := Query.eval p.1 p.2 i

def Ready (W : Context) (S : Finset ℕ) : Prop := ∀ i ∈ S, W.Has (term i)

lemma Ready.persist {S : Finset ℕ} (hr : W.Ready S) (h : W.Extends V) : V.Ready S :=
  fun i hi => (hr i hi).persist h

lemma has_node {i j} (hx : W.Has (fun p => Query.combine (term i p) (term j p))) :
    W.Has (term (node i j)) :=
  hx.congr (fun p _ => (Query.eval_node p.1 p.2 i j).symm)

theorem prepare (W : Context) {S : Finset ℕ} (hs : Closed S) :
    W.Plan (3*(S.card-2)) (fun V => V.Ready S) := by
  refine hs.induction (P := fun U => W.Plan (3*(U.card-2)) (fun V => V.Ready U)) ?_ ?_
  · apply Plan.done
    intro i hi
    simp at hi
    rcases hi with rfl|rfl
    · exact W.has_left.congr (fun p _ => (Query.eval_zero ..).symm)
    · exact W.has_right.congr (fun p _ => (Query.eval_one ..).symm)
  intro U hu i hi j hj _ hn ih
  rw [Finset.card_insert_of_notMem hn,show 3*(U.card+1-2) = 3*(U.card-2)+3 by
    have := hu.size; omega]
  apply ih.bind
  intro V _ hv
  apply (Plan.pair (hv i hi) (hv j hj)).weaken le_rfl
  intro R hr hm k hk
  rcases Finset.mem_insert.mp hk with rfl|hk
  · exact has_node hm
  exact (hv k hk).persist hr

end ShortGCD.Search.Context
