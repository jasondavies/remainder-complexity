module

public import ShortGCD.Pivot.Shears

@[expose] public section

/-! # Euclidean pairs with a multiplier and no change of denominator
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

/-- Reduced remainder with multiplier A. -/
def update (A x y : ℕ) := residue A (x%y) y

/-- A fixed instruction list, with no early exit. -/
inductive Path : List ℕ → State → Prop
  | stop {x} : 1 < x → Path [] (x,1)
  | step {x y A c} : y < x → 1 < y → 0 < A → 0 < update A x y →
      Path c (y,update A x y) → Path (A::c) (x,y)

def Allowed (S : Finset ℕ) (k : ℕ) (c : List ℕ) := c.length ≤ k ∧ ∀ A ∈ c, A ∈ S

def Possible (S : Finset ℕ) (k : ℕ) (p : State) := ∃ c, Allowed S k c ∧ Path c p

def simple (S : Finset ℕ) : Rules where
  stretch := 1
  menu _ := S.image fun A => (A,0)
  read q _ _ v := (v,q.1)

variable {S : Finset ℕ} {p : State} {c : List ℕ} {x y A m k J : ℕ}

lemma simple_fits (hJ : 0 < J) (hs : #S ≤ J) (h : ∀ A ∈ S, 0 < A ∧ A ≤ 2^J) :
    (simple S).Fits J := by
  refine ⟨le_rfl,hJ,fun q => ⟨card_image_le.trans hs,?_⟩⟩
  intro e he
  obtain ⟨A,ha,rfl⟩ := mem_image.mp he
  exact h A ha

lemma simple_step (ha : A ∈ S) (hx : y < x) (hy : 1 < y) (hp : 0 < A)
    (hz : 0 < update A x y) : (simple S).Step (x,y) (y,update A x y) := by
  have hh : 0 < y := by omega
  obtain ⟨hf,hl,he,_⟩ := reduced (v:=x%y) hp hh
  have hg := Nat.gcd_dvd_right x y
  refine ⟨⟨hh,hx⟩,⟨hz,(Nat.le_mul_of_pos_left _ (Nat.pos_of_mem_divisors hf)).trans_lt hl⟩,
    (one_mul y).symm.le,Nat.dvd_gcd hg ?_,⟨A,0⟩,_,mem_image_of_mem _ ha,hf,
    hl,x%y,Nat.mod_lt _ hh,he,rfl⟩
  change x.gcd y ∣ residue A (x%y) y
  rw [← he]
  exact (Nat.dvd_mod_iff hg).mpr
    (dvd_mul_of_dvd_right ((Nat.dvd_mod_iff hg).mpr (Nat.gcd_dvd_left x y)) _)

lemma Path.encode (h : Path c p) (ha : Allowed S k c) : (simple S).Hits k p := by
  induction h generalizing k with
  | stop hx => exact .done ⟨Nat.one_pos,hx⟩ rfl
  | @step x y A c hx hy hp hz _ ih =>
    obtain ⟨hn,hc⟩ := ha
    rw [List.length_cons] at hn
    cases k with
    | zero => omega
    | succ k =>
      exact .step (simple_step (hc _ (by simp)) hx hy hp hz)
        (ih ⟨by omega,fun i hi => hc i (List.mem_cons_of_mem A hi)⟩)

lemma Path.valid (h : Path c p) : Valid p ∧ p.1.Coprime p.2 := by
  have e := h.encode (S:=c.toFinset) (k:=c.length) ⟨le_rfl,fun _ hi => List.mem_toFinset.mpr hi⟩
  exact ⟨e.valid,e.coprime⟩

lemma Possible.encode (h : Possible S k p) : (simple S).Hits k p := by
  obtain ⟨c,hc,h⟩ := h
  exact h.encode hc

lemma Possible.weaken (h : Possible S k p) (hm : k ≤ m) : Possible S m p := by
  obtain ⟨c,⟨hl,hc⟩,h⟩ := h
  exact ⟨c,⟨hl.trans hm,hc⟩,h⟩

lemma Possible.stop (hx : 1 < x) : Possible S k (x,1) :=
  ⟨[],⟨Nat.zero_le _,by simp⟩,.stop hx⟩

lemma Possible.step (ha : A ∈ S) (hx : y < x) (hy : 1 < y) (hp : 0 < A)
    (hz : 0 < update A x y) (h : Possible S k (y,update A x y)) :
    Possible S (k+1) (x,y) := by
  obtain ⟨c,⟨hl,hc⟩,h⟩ := h
  exact ⟨A::c,⟨Nat.succ_le_succ hl, by simpa using And.intro ha hc⟩,.step hx hy hp hz h⟩

lemma ordinary (x y : ℕ) : update 1 x y = x%y := by simp [update,residue]

end ShortGCD.Pivot
