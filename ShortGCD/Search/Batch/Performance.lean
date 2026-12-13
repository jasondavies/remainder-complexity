module

public import ShortGCD.Search.Batch.Decision
public import ShortGCD.Search.Plan

@[expose] public section

/-! # Compiling plans with input-dependent deadlines
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Batch

open Query Function

open Context

abbrev Aim := Input → ℕ → ℕ → Prop

/-- The specification R p z d accepts output z on input p at residual
budget d. The prefix may use a further k calls on every input. -/
def Performs (w : ℕ) (R : Aim) (V : Context) (k : ℕ) : Prop :=
  ∃ q : Tree w V.count, ∀ p, V.allowed p → ∀ s, V.Loads p s →
    ∃ c z d, Exec q s c z ∧ c ≤ k+d ∧ R p z d

variable {w k m : ℕ} {R R' : Aim} {V U : Context} {x y : Quantity}

lemma Performs.change (hq : Performs w R V k)
    (h : ∀ p, V.allowed p → ∀ z d, R p z d → ∃ d', k+d ≤ m+d' ∧ R' p z d') :
    Performs w R' V m := by
  obtain ⟨q,hq⟩ := hq
  refine ⟨q,fun p e s hs => ?_⟩
  obtain ⟨c,z,d,hc,hd,he⟩ := hq p e s hs
  obtain ⟨d',hl,hr⟩ := h p e z d he
  exact ⟨c,z,d',hc,hd.trans hl,hr⟩

lemma Performs.weaken (hq : Performs w R V k) (hl : k ≤ m) : Performs w R V m :=
  hq.change fun _ _ _ d h => ⟨d,Nat.add_le_add_right hl d,h⟩

lemma Performs.give (hx : V.Has x) (he : ∀ p, V.allowed p → R p (x p) 0) :
    Performs w R V k := by
  obtain ⟨i,hi,ei⟩ := hx
  refine ⟨.ret ⟨i,hi⟩,fun p e s hs => ⟨0,x p,0,?_,Nat.zero_le _,he p e⟩⟩
  rw [← ei p e,← hs i hi]
  exact .ret _ _

lemma Performs.ordered (hx : V.Has x) (hy : V.Has y)
    (hl : ∀ U, V.Extends U → U.Fact (fun p => x p < y p) → Performs 0 R U k)
    (hr : ∀ U, V.Extends U → U.Fact (fun p => y p ≤ x p) → Performs 0 R U k) :
    Performs 0 R V k := by
  obtain ⟨t,ht⟩ := hl _ (V.restricted (fun p => x p < y p)) (fun _ h => h.2)
  obtain ⟨u,hu⟩ := hr _ (V.restricted (fun p => y p ≤ x p)) (fun _ h => h.2)
  obtain ⟨i,hi,ei⟩ := hx
  obtain ⟨j,hj,ej⟩ := hy
  refine ⟨.lt rfl ⟨i,hi⟩ ⟨j,hj⟩ t u,fun p e s hs => ?_⟩
  have ha := (hs i hi).trans (ei p e)
  have hb := (hs j hj).trans (ej p e)
  rcases lt_or_ge (x p) (y p) with h|h
  · obtain ⟨c,z,d,hc,he⟩ := ht p ⟨e,h⟩ s hs
    exact ⟨c,z,d,.left (ha.trans_lt (h.trans_eq hb.symm)) hc,he⟩
  obtain ⟨c,z,d,hc,he⟩ := hu p ⟨e,h⟩ s hs
  exact ⟨c,z,d,.right (hb.trans_le (h.trans_eq ha.symm)) hc,he⟩

def task (w : ℕ) (R : Aim) : Context.Task where
  goal := Performs w R
  weaken h hl := h.weaken hl
  split {W x k} hx hy hn := by
    obtain ⟨t,ht⟩ := hy
    obtain ⟨u,hu⟩ := hn
    obtain ⟨i,hi,he⟩ := hx
    refine ⟨.test ⟨i,hi⟩ t u,fun p e s hs => ?_⟩
    have hi' := (hs i hi).trans (he p e)
    rcases (x p).eq_zero_or_pos with h0|h0
    · obtain ⟨c,z,d,hc,hb⟩ := ht p ⟨e,h0⟩ s hs
      exact ⟨c,z,d,.yes (hi'.trans h0) hc,hb⟩
    obtain ⟨c,z,d,hc,hb⟩ := hu p ⟨e,h0⟩ s hs
    exact ⟨c,z,d,.no (hi'.trans_ne h0.ne') hc,hb⟩
  rem {W x y k} hx hy hp hr := by
    obtain ⟨i,hi,ei⟩ := hx
    obtain ⟨j,hj,ej⟩ := hy
    let v : Quantity := fun p => x p % y p
    obtain ⟨t,ht⟩ := hr
    refine ⟨.mod ⟨i,hi⟩ ⟨j,hj⟩ t,fun p e s hs => ?_⟩
    have h₁ := (hs i hi).trans (ei _ e)
    have h₂ := (hs j hj).trans (ej _ e)
    obtain ⟨c,z,d,hc,hb,he⟩ := ht p e _ (hs.add v)
    refine ⟨c+1,z,d,.mod (by simpa only [h₂] using hp p e) ?_,by omega,he⟩
    change Exec t (Function.update s W.count (s i % s j)) c z
    rw [h₁,h₂]
    exact hc

lemma Performs.split (hx : V.Has x)
    (hl : ∀ U, V.Extends U → U.Fact (fun p => x p = 0) → Performs w R U k)
    (hr : ∀ U, V.Extends U → U.Fact (fun p => 0 < x p) → Performs w R U k) :
    Performs w R V k :=
  (task w R).split hx (hl _ (V.restricted _) (fun _ h => h.2))
    (hr _ (V.restricted _) (fun _ h => h.2))

lemma beforeTask {K : Context → Prop} (h : V.Plan m K)
    (post : ∀ U, V.Extends U → K U → Performs w R U k) :
    Performs w R V (m+k) := h (task w R) k post

end Batch

end ShortGCD.Search
