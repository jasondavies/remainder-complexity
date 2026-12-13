module

public import ShortGCD.Acceleration.Local.Verify

@[expose] public section

/-! # Complete deterministic selection in local time

The number of registers to demonstrate is fixed in advance. The
unary loop ranges over all complete codes. Both Euclidean cutoffs
depend only on the level of the interval.
-/

noncomputable section

namespace ShortGCD.Acceleration.Local

open Deterministic
open scoped Classical

variable {X : Type} {F : Domain X} {H : ℕ} {w : X → Level} {u : X → Attempt H}
  {g : X → ℕ}

namespace Access

variable (h : Access F w)
include h

theorem budget : Counter F (fun x => Deterministic.allowance (w x).r) :=
  (h.bits.times 8).plus 6

theorem cutoff : Counter F (fun x => Deterministic.cutoff (w x).r) :=
  (h.bits.times 2).succ

theorem mid (hg : Value F g) : Value F (fun x => Local.mid (w x) (g x)) :=
  h.a.read hg h.budget

theorem finish (hg : Value F g) : Value F (fun x => Local.finish (w x) (g x)) :=
  h.b.read (h.mid hg) h.budget

theorem clean (hg : Value F g) : Checked F (fun x => Local.clean (w x) (g x)) :=
  (h.a.test hg h.budget).and (h.b.test (h.mid hg) h.budget)

theorem codes (H : ℕ) : Counter F (fun x => arity H (w x).r) :=
  (h.count (depth H)).power (2*H+1)

end Access

structure Reads (F : Domain X) (u : X → Attempt H) : Prop where
  level : Access F (fun x => (u x).w)
  code : Counter F (fun x => (u x).v)

namespace Reads

theorem sum_test {j f g : X → ℕ} (hj : Value F j) (hf : Value F f) (hg : Value F g) :
    Checked F (fun x => SumTest (j x) (f x) (g x)) :=
  (hf.lt hj).and (((hj.mod hf).eq hg).and ((hj.mod hg).eq (hf.mod hg)))

variable (h : Reads F u)
include h

theorem fetch (i : ℕ) : Value F (fun x => (u x).fetch i) := by
  have c := h.level.count (depth H)
  exact h.level.eval (depth H) ((h.code.div (c.power i)).mod c)

theorem x : Value F (fun t => (u t).x) := h.fetch 0
theorem y : Value F (fun t => (u t).y) := h.fetch (H+0)
theorem P (j : ℕ) : Value F (fun t => (u t).P j) := h.fetch j
theorem Q (j : ℕ) : Value F (fun t => (u t).Q j) := h.fetch (H+j)
theorem U (j : ℕ) : Value F (fun t => (u t).U j) := h.Q (j+1)

theorem base : Checked F (fun t => (u t).base) :=
  (h.level.z.le h.y).and (h.y.pos.and (h.y.lt h.x))

theorem early : Checked F (fun t => (u t).early) := h.x.test h.y h.level.cutoff

theorem m : Value F (fun t => (u t).m) := h.x.read h.y h.level.cutoff

theorem verifies : Checked F (fun t => (u t).verifies) := by
  unfold Attempt.verifies
  refine (sum_test (h.U 0) h.x h.y).and (Checked.below ?_)
  intro j _
  exact (sum_test (h.U (j+1)) (h.U j) h.x).and
    (((h.U j).lt (h.P (j+1))).and (((h.U (j+1)).mod (h.P (j+1))).eq h.y))

theorem accepts : Checked F (fun t => (u t).accepts) :=
  h.base.and ((h.early.imp (h.level.clean h.m)).and (h.early.not.imp h.verifies))

end Reads

theorem Access.selected (h : Access F w) (H : ℕ) : Reads F (fun t => selected H (w t)) := by
  have c := h.codes H
  refine ⟨h,Counter.best (p:=fun t i => (Attempt.mk (H:=H) (w t) i).accepts) c ?_⟩
  exact Reads.accepts (H:=H)
    (u:=fun s : Position (fun t => arity H (w t).r) => ⟨w s.x,s.j⟩) ⟨h.pull (F.root _),c.index⟩

end ShortGCD.Acceleration.Local
