module

public import ShortGCD.Search.Batch.Winner

@[expose] public section

/-! # A deadline for each occurrence in a batch schedule
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Batch

open Query Function

open Context

abbrev Schedule := List (Finset ℕ)

def fee (w : ℕ) (S : Finset ℕ) := (w+1)*S.card + 2

def toll (w : ℕ) (l : Schedule) := (l.map (fee w)).sum

/-- A total program uses Euclid at the end when necessary.
For a hard cap the algorithm instead gives up after the last batch.
Both variants must return the correct result by the end of each
batch containing an occurrence of the gcd. -/
structure Target (hard : Bool) (w : ℕ) (l : Schedule) (p : Input) (z d : ℕ) : Prop where
  total : hard = false → z = answer p
  bound : hard = true → d ≤ toll w l
  hit : ∀ (a b : Schedule) (S : Finset ℕ), l = a ++ S::b →
      ∀ i ∈ S, term i p = answer p → z = answer p ∧ d ≤ toll w a + fee w S

variable {w : ℕ} {S : Finset ℕ} {l r : Schedule} {p : Input} {hard : Bool} {z d : ℕ}

@[simp] lemma toll_nil (w : ℕ) : toll w [] = 0 := rfl

@[simp] lemma toll_cons (w : ℕ) (S : Finset ℕ) (l : Schedule) :
    toll w (S::l) = fee w S + toll w l := rfl

lemma toll_append (w : ℕ) (l r : Schedule) :
    toll w (l++r) = toll w l + toll w r := by
  simp [toll]

lemma toll_reverse (w : ℕ) (l : Schedule) : toll w l.reverse = toll w l := by
  simp [toll,List.map_reverse]

lemma Target.success (he : z = answer p) : Target hard w (S::l) p z (fee w S) := by
  refine ⟨fun _ => he,fun _ => by simp,?_⟩
  intro a b U e i hi h
  refine ⟨he,?_⟩
  cases a with
  | nil =>
    obtain ⟨rfl,_⟩ := List.cons.inj e
    simp
  | cons V a =>
    obtain ⟨rfl,_⟩ := List.cons.inj e
    rw [toll_cons]
    omega

lemma Target.miss (ht : Target hard w l p z d)
    (hn : ∀ i ∈ S, term i p ≠ answer p) :
    Target hard w (S::l) p z (fee w S+d) := by
  refine ⟨ht.total,fun hb => Nat.add_le_add_left (ht.bound hb) _,?_⟩
  intro a b U e i hi h
  cases a with
  | nil =>
    obtain ⟨rfl,_⟩ := List.cons.inj e
    exact (hn i hi h).elim
  | cons V a =>
    obtain ⟨rfl,hl⟩ := List.cons.inj e
    obtain ⟨he,hc⟩ := ht.hit a b U hl i hi h
    rw [toll_cons]
    exact ⟨he,by omega⟩

def shift (n : ℕ) (R : Aim) : Aim := fun p z d => R p z (n+d)

lemma discharge {V : Context} {R : Aim} {n : ℕ}
    (hp : Performs w (shift n R) V n) : Performs w R V 0 :=
  hp.change fun _ _ _ d he => ⟨n+d,(zero_add _).symm.le,he⟩

lemma empty (w : ℕ) (V : Context) (hard : Bool) :
    Performs w (Target hard w []) V 0 := by
  cases hard with
  | true =>
    apply Performs.give V.has_right
    intro p _
    exact ⟨by simp,fun _ => le_rfl,by intros; simp_all⟩
  | false =>
    refine ⟨.euclid, fun p e s hs => ?_⟩
    have h₀ : s 0 = p.1 := (hs 0 (by have := V.size; omega)).trans (congrFun V.first p)
    have h₁ : s 1 = p.2 := (hs 1 V.size).trans (congrFun V.second p)
    refine ⟨_,_,_,.euclid s,(zero_add _).symm.le,?_⟩
    exact ⟨fun _ => by rw [h₀,h₁,answer],by simp,by intros; simp_all⟩

def Allowed (h : ℕ) (S : Finset ℕ) :=
  S ⊆ terms (h+1) ∨ S ⊆ level (h+2)

lemma Allowed.subset {h : ℕ} (hs : Allowed h S) : S ⊆ terms (h+2) := by
  rw [terms_succ]
  exact hs.elim (fun e => e.trans subset_union_left) (fun e => e.trans subset_union_right)

lemma Allowed.generate {V : Context} {h : ℕ} (hs : Allowed h S)
    (hr : V.Ready (terms (h+1))) (ho : V.Ordered h) :
    V.Plan S.card (fun U => U.Ready S) := by
  rcases hs with hs|hs
  · exact Plan.done (fun i hi => hr _ (hs hi))
  exact last hr ho hs

theorem run {V : Context} {h : ℕ} (hr : V.Ready (terms (h+1))) (ho : V.Ordered h)
    (hw : w ≤ 1) (hs : ∀ S ∈ l, Allowed h S) (hard : Bool) :
    Performs w (Target hard w l) V 0 := by
  induction l generalizing V with
  | nil => exact empty w V hard
  | cons S l ih =>
    let r := fee w S
    have hh := hs S List.mem_cons_self
    apply discharge (n:=r)
    have eq : r = S.card+(w*S.card+(2+0)) := by unfold r fee; ring
    refine (show Performs w (shift r (Target hard w (S::l))) V
      (S.card+(w*S.card+(2+0))) from ?_).weaken eq.ge
    apply beforeTask (hh.generate hr ho)
    intro A hA ha
    apply pick hw ha hh.subset
    intro B hB x hx
    apply beforeTask (check hx)
    intro D hD hd
    rcases hd with hd|hd
    · apply Performs.give (hx.has.persist hD)
      intro p ep
      exact Target.success (hd p ep)
    have he := (hA.trans hB).trans hD
    have hp := ih (hr.persist he) (ho.persist he)
      (fun U hu => hs U (List.mem_cons_of_mem S hu))
    exact hp.change fun p ep z d ht => ⟨d,le_rfl,ht.miss (hd p ep)⟩

end Batch

end ShortGCD.Search
