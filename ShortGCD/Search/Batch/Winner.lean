module

public import ShortGCD.Search.Batch.Performance
public import ShortGCD.Search.Programs

@[expose] public section

/-! # Choosing a winner within one batch
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Batch

open Query Function

open Context

variable {V U : Context} {w h k i : ℕ} {R : Aim} {x : Quantity} {S : Finset ℕ}

lemma smaller (hx : V.Best S x) (hi : i ∈ terms h) (hy : V.Has (term i))
    (hp : V.Fact fun p => 0 < term i p)
    (hl : V.Fact fun p => term i p < x p) : V.Best (insert i S) (term i) := by
  refine ⟨hy,hp,fun p _ => multiples (terms_closed _) p i hi,?_⟩
  intro p e j hj he
  rcases mem_insert.mp hj with rfl|hj
  · exact he
  have ha := Nat.le_of_dvd (hp p e) (multiples (terms_closed _) p i hi)
  rw [← hx.wins p e j hj he] at ha
  exact (ha.not_gt (hl p e)).elim

lemma larger (hx : V.Best S x)
    (hl : V.Fact fun p => x p ≤ term i p) : V.Best (insert i S) x := by
  refine ⟨hx.has,hx.positive,hx.multiple,?_⟩
  intro p e j hj he
  rcases mem_insert.mp hj with rfl|hj
  · exact le_antisymm ((hl p e).trans_eq he) (Nat.le_of_dvd (hx.positive p e) (hx.multiple p e))
  exact hx.wins p e j hj he

lemma least (hr : V.Ready S) (hs : S ⊆ terms h)
    (post : ∀ U, V.Extends U → ∀ x, U.Best S x → Performs 0 R U k) :
    Performs 0 R V k := by
  induction S using Finset.induction_on with
  | empty =>
    exact post _ (.refl V) Prod.snd
      ⟨V.has_right,V.pos,fun _ _ => Nat.gcd_dvd_right ..,by simp⟩
  | @insert i S _ ih =>
    have hi := hs (mem_insert_self ..)
    apply ih (fun j hj => hr j (mem_insert_of_mem hj)) ((subset_insert ..).trans hs)
    intro U he x hx
    have hy := (hr _ (mem_insert_self ..)).persist he
    apply Performs.split hy
    · intro A hA ha
      apply post A (he.trans hA) x
      apply (hx.persist hA).keep
      exact fun p e => (ha p e).trans_ne (Nat.gcd_pos_of_pos_right _ (A.pos p e)).ne
    intro A hA ha
    apply Performs.ordered (hy.persist hA) (hx.has.persist hA)
    · intro B hB hb
      have hv := hA.trans hB
      exact post _ (he.trans hv) _
        (smaller (hx.persist hv) hi (hy.persist hv) (ha.persist hB) hb)
    intro B hB hb
    have hv := hA.trans hB
    exact post _ (he.trans hv) _ (larger (hx.persist hv) hb)

/-- The candidate update costs one remainder with only zero tests
and nothing with comparisons. -/
lemma pick (hw : w ≤ 1) (hr : V.Ready S) (hs : S ⊆ terms h)
    (post : ∀ U, V.Extends U → ∀ x, U.Best S x → Performs w R U k) :
    Performs w R V (w*S.card+k) := by
  rcases show w = 0 ∨ w = 1 by omega with rfl|rfl
  · rw [zero_mul,zero_add]
    exact least hr hs post
  rw [one_mul]
  apply beforeTask (select_subset hr hs)
  rintro U hu ⟨x,hx⟩
  exact post U hu x hx

def Miss (V : Context) (S : Finset ℕ) :=
  V.Fact fun p => ∀ i ∈ S, term i p ≠ answer p

lemma failure (hx : V.Best S x) (he : V.Fact fun p => x p ≠ answer p) :
    Miss V S :=
  fun p hp i hi eq => he p hp (hx.wins p hp i hi eq)

lemma check (hx : V.Best S x) :
    V.Plan 2 (fun U => U.Fact (fun p => x p = answer p) ∨ Miss U S) := by
  rw [show 2 = 1+1 from rfl]
  apply (Plan.rem V.has_left hx.has hx.positive).bind
  intro U hu hm
  apply Plan.split hm
  · intro A hA ha
    have hv := hu.trans hA
    have hw := hx.persist hv
    rw [show 1 = 1+0 from rfl]
    apply (Plan.rem A.has_right hw.has hw.positive).bind
    intro B hB hn
    apply Plan.split hn
    · intro D hD hd
      apply Plan.done
      left
      intro p hp
      have h := hB.subset p (hD.subset p hp)
      exact Nat.dvd_antisymm (Nat.dvd_gcd
        (Nat.dvd_of_mod_eq_zero (ha p h)) (Nat.dvd_of_mod_eq_zero (hd p hp)))
        (hw.multiple p h)
    intro D hD hd
    apply Plan.done
    right
    apply failure (hw.persist (hB.trans hD))
    intro p hp he
    have hb : 0 < p.2 % x p := hd p hp
    rw [he,answer,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)] at hb
    exact (lt_irrefl _ hb)
  intro A hA ha
  apply Plan.done
  right
  apply failure (hx.persist (hu.trans hA))
  intro p hp he
  have hb : 0 < p.1 % x p := ha p hp
  rw [he,answer,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)] at hb
  exact (lt_irrefl _ hb)

end Batch

end ShortGCD.Search
