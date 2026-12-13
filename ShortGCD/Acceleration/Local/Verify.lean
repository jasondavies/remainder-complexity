module

public import ShortGCD.Acceleration.Local.Trees

@[expose] public section

/-! # Checking a list of proposed registers

A candidate supplies H pure multiples and H+1 translated multiples.
The range estimates for the two lower rows follow from the expressions
themselves. A short Euclidean run on the pair requires a successful
cleanup. A longer run makes the tests for addition sound.
-/

noncomputable section

namespace ShortGCD.Acceleration.Local

open Deterministic
open TotalGuess (divisions)
open Deterministic.Euclidean (complete value complete_iff complete_value)
open scoped Classical

def arity (H r : ℕ) := Tree.count r (depth H)^(2*H+1)

structure Attempt (H : ℕ) where
  w : Level
  v : ℕ

def mid (w : Level) (g : ℕ) := value w.a g (Deterministic.allowance w.r)
def finish (w : Level) (g : ℕ) := value w.b (mid w g) (Deterministic.allowance w.r)
def clean (w : Level) (g : ℕ) :=
  complete w.a g (Deterministic.allowance w.r) ∧ complete w.b (mid w g) (Deterministic.allowance w.r)

theorem clean_of_cost {w : Level} {g : ℕ}
    (h : divisions w.a g + divisions w.b (Nat.gcd w.a g) ≤ Deterministic.allowance w.r) :
    clean w g := by
  have hm := complete_iff.mpr ((Nat.le_add_right ..).trans h)
  refine ⟨hm,?_⟩
  rw [mid,complete_value hm]
  exact complete_iff.mpr ((Nat.le_add_left ..).trans h)

theorem finish_eq {w : Level} {g : ℕ} (h : clean w g) (hd : Nat.gcd w.a w.b ∣ g) :
    finish w g = Nat.gcd w.a w.b := by
  rw [finish,complete_value h.2,mid,complete_value h.1,← Nat.gcd_assoc,Nat.gcd_comm w.b]
  exact Nat.gcd_eq_left hd

namespace Attempt

variable {H : ℕ} (u : Attempt H)

def fetch (i : ℕ) :=
  Tree.eval u.w (depth H) (Digits.get (Tree.count u.w.r (depth H)) u.v i)

def P (i : ℕ) := u.fetch i
def Q (i : ℕ) := u.fetch (H+i)
def x := u.P 0
def y := u.Q 0
def U (i : ℕ) := u.Q (i+1)
def gcd := Nat.gcd u.x u.y

def early := complete u.x u.y (cutoff u.w.r)
def m := value u.x u.y (cutoff u.w.r)

def base := u.w.z ≤ u.y ∧ 0 < u.y ∧ u.y < u.x

def verifies := SumTest (u.U 0) u.x u.y ∧
  ∀ j < H-1, SumTest (u.U (j+1)) (u.U j) u.x ∧ MulTest u.U j (u.P (j+1)) u.y

def accepts := u.base ∧ (u.early → clean u.w u.m) ∧ (¬u.early → u.verifies)

theorem generated (i : ℕ) : Get (source u.w) (depth H) (u.fetch i) :=
  Tree.generated (Digits.index (Tree.pos ..) _ _)

theorem candidate (h : Ample H u.w) (hb : u.base) :
    Candidate u.w.a u.w.b u.w.z u.w.r u.x u.y :=
  ⟨hb.1,hb.2.1,hb.2.2,h.linear _ (u.generated 0) (hb.1.trans hb.2.2.le),
    h.linear _ (u.generated (H+0)) hb.1⟩

theorem bound (h : Ample H u.w) : u.x ≤ u.w.a := (u.generated 0).le h.upper

theorem divides (h : Ample H u.w) (hb : u.base) : Nat.gcd u.w.a u.w.b ∣ u.gcd :=
  Nat.dvd_gcd (u.candidate h hb).row₁.dvd (u.candidate h hb).row₂.dvd

theorem long (he : ¬u.early) : 2*testBits u.w.r+1 < divisions u.x u.y :=
  lt_of_not_ge (fun h => he (complete_iff.mpr h))

theorem short (h : Ample H u.w) (ha : u.accepts) (he : u.early) :
    finish u.w u.m = Nat.gcd u.w.a u.w.b :=
  finish_eq (ha.2.1 he) (by rw [m,complete_value he]; exact u.divides h ha.1)

theorem later (h : Ample H u.w) (ha : u.accepts) (he : ¬u.early) :
    finish u.w u.gcd = Nat.gcd u.w.a u.w.b :=
  finish_eq (clean_of_cost ((u.candidate h ha.1).cleanup h.pos (u.long he)).2)
    (u.divides h ha.1)

theorem chain (h : Ample H u.w) (hb : u.base) (hv : u.verifies) :
    Chain u.x u.y u.w.z u.w.a u.U (H-1) := by
  refine ⟨hv.1,fun j hj => (hv.2 j hj).1,?_,fun j _ => (u.generated _).le h.upper⟩
  intro j hj
  induction j with
  | zero => exact (hb.1.trans hb.2.2.le).trans hv.1.1.le
  | succ j ih => exact (ih (by omega)).trans (hv.2 j hj).1.1.le

theorem exact_sums (h : Ample H u.w) (ha : u.accepts) (he : ¬u.early) :
    ∀ j ≤ H-1, u.U j = sums u.x u.y j :=
  (u.candidate h ha.1).verify h.small (u.long he) (u.chain h ha.1 (ha.2.2 he))

theorem exact_pure (h : Ample H u.w) (ha : u.accepts) (he : ¬u.early) (j : ℕ) (hj : j < H) :
    u.P j = (j+1)*u.x := by
  cases j with
  | zero => exact (one_mul _).symm
  | succ j =>
    have hs := u.exact_sums h ha he
    exact ((ha.2.2 he).2 j (by omega)).2.sound (hs _ (by omega)) (hs _ (by omega))
      (ha.1.2.1.trans ha.1.2.2)

theorem exact_mixed (h : Ample H u.w) (ha : u.accepts) (he : ¬u.early) (j : ℕ) (hj : j ≤ H) :
    u.Q j = j*u.x+u.y := by
  cases j with
  | zero => simp [y]
  | succ j => exact u.exact_sums h ha he j (by omega)

variable {w : Level} {x y : ℕ}

theorem pack (ha : ∀ j, 0 < j → j ≤ H → Get (source w) (depth H) (j*x))
    (hb : ∀ j ≤ H, Get (source w) (depth H) (y+j*x)) :
    ∃ v < arity H w.r, let t : Attempt H := ⟨w,v⟩
      (∀ j < H, t.P j = (j+1)*x) ∧ (∀ j ≤ H, t.Q j = j*x+y) := by
  let B := Tree.count w.r (depth H)
  let g := fun j => if j < H then (j+1)*x else (j-H)*x+y
  have h (j : ℕ) : ∃ c < B, j < 2*H+1 → Tree.eval w (depth H) c = g j := by
    by_cases hj : j < 2*H+1
    · have hg : Get (source w) (depth H) (g j) := by
        unfold g
        split
        · exact ha _ (by omega) (by omega)
        · rw [add_comm]
          exact hb _ (by omega)
      obtain ⟨c,hc,he⟩ := Tree.represents hg
      exact ⟨_,hc,fun _ => he⟩
    · exact ⟨0,Tree.pos ..,fun he => (hj he).elim⟩
  choose f hf he using h
  obtain ⟨v,hv,hw⟩ := Digits.encode B (Tree.pos ..) (2*H+1) f (fun j _ => hf j)
  let t : Attempt H := ⟨w,v⟩
  have ht (j : ℕ) (hj : j < 2*H+1) : t.fetch j = g j := by
    change Tree.eval w (depth H) (Digits.get B v j) = _
    rw [hw _ hj,he _ hj]
  refine ⟨v,hv,?_,?_⟩
  · intro j hj
    exact (ht j (by omega)).trans (ite_eq_left hj)
  · intro j hj
    rw [Q,ht _ (by omega),show g (H+j) = j*x+y by simp [g]]

theorem success (hH : 0 < H) (h : Ample H w) :
    ∃ v < arity H w.r, (Attempt.mk (H:=H) w v).accepts := by
  obtain ⟨a,b,hz,hb,ho,hg,ha,hu⟩ := h.seeds
  obtain ⟨v,hv,ep,eq⟩ := pack ha hu
  let t : Attempt H := ⟨w,v⟩
  have hx : t.x = a := (ep 0 hH).trans (one_mul _)
  have hy : t.y = b := (eq 0 (Nat.zero_le _)).trans (by simp)
  have he : t.base := by rw [base,hx,hy]; exact ⟨hz,hb,ho⟩
  refine ⟨v,hv,he,?_,?_⟩
  · intro hs
    change clean w t.m
    have hc : t.m = t.gcd := complete_value hs
    have hl : t.gcd ≤ seedBound w.r (Nat.gcd w.a w.b) := by rw [gcd,hx,hy]; exact hg
    have hf := finish_cost h.pos (Nat.gcd_pos_of_pos_left t.y (he.2.1.trans he.2.2))
      (t.divides h he) hl
    rw [hc]
    apply clean_of_cost
    exact hf.2.trans (by unfold Deterministic.allowance; omega)
  · intro _
    have hq (j : ℕ) (hj : j ≤ H-1) : t.U j = sums a b j := eq _ (by omega)
    have hl : sums a b (H-1) ≤ w.a := by
      rw [← hq (H-1) le_rfl]
      exact (t.generated _).le h.upper
    have hh := Chain.complete hb ho (hz.trans ho.le) hl
    change t.verifies
    unfold verifies
    rw [hx,hy,hq 0 (by omega)]
    refine ⟨hh.first,?_⟩
    intro j hj
    unfold MulTest
    rw [hq j hj.le,hq _ hj,ep _ (by omega)]
    exact ⟨hh.step j hj,MulTest.complete j ho⟩

end Attempt

def selected (H : ℕ) (w : Level) : Attempt H :=
  ⟨w,best (arity H w.r) (fun v => (Attempt.mk (H:=H) w v).accepts)⟩

theorem selected_ok {w : Level} {H : ℕ} (hH : 0 < H) (h : Ample H w) :
    (selected H w).accepts := by
  obtain ⟨v,hv,he⟩ := Attempt.success hH h
  exact (best_spec (p:=fun i => (Attempt.mk (H:=H) w i).accepts) hv he).2.1

end ShortGCD.Acceleration.Local
