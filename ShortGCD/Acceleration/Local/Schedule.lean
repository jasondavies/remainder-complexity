module

public import ShortGCD.Acceleration.Local.Select
public import ShortGCD.Acceleration.Local.Timeout

@[expose] public section

/-! # Budgeting the computation of the initial registers

A fixed divisor converts a level to a speed score. Both the number of
steps reserved for arithmetic setup and the block parameter n of the
resulting program fit within 2^r. The score need not be attained on
a window whose endpoint ratio is too large.
-/

noncomputable section

namespace ShortGCD.Acceleration.Local

open Deterministic GreedyProbe
open Packet (Result)
open scoped Classical

structure Schedule where
  L : ℕ
  C : ℕ
  setup : Packet.Prepares L C

theorem schedule_exists : Nonempty Schedule := by
  obtain ⟨L,C,_,h⟩ := Packet.prepare
  exact ⟨L,C,h⟩

namespace Schedule

variable (s : Schedule) {r p : ℕ} {w : Level}

def H := Packet.size s.L

theorem positive : 0 < s.H := pow_pos (Packet.positive _) _

def divisor := level s.H + 1 + s.C*(2^60+1)
def score (r : ℕ) := r/s.divisor
def speed (r : ℕ) := 2^60*s.score r
def steps (r : ℕ) := Packet.fuel s.C (s.speed r)

theorem divisor_pos : 0 < s.divisor := by unfold divisor; omega

theorem level_le : level s.H ≤ s.divisor := by unfold divisor; omega

theorem score_le (r : ℕ) : s.score r ≤ r := Nat.div_le_self ..

theorem score_speed (r : ℕ) : s.score r ≤ s.speed r :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem score_ge (hr : s.divisor*p ≤ r) : p ≤ s.score r := by
  rw [mul_comm] at hr
  exact (Nat.le_div_iff_mul_le s.divisor_pos).mpr hr

theorem budget : s.divisor*s.score r ≤ r := Nat.mul_div_le ..

theorem speed_ge (hr : 0 < s.score r) : 2^60 ≤ s.speed r :=
  Nat.le_mul_of_pos_right _ hr

theorem steps_le (hr : 0 < s.score r) : s.steps r ≤ 2^r := by
  have h : s.speed r+1 ≤ (2^60+1)*s.score r := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left hr _
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul_left s.C h).trans
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.le_add_left ..)).trans s.budget

theorem ample_at {e : ℕ → ℕ} {i N : ℕ} (seg : Segment e N) (hi : i+span r ≤ N)
    (hp : 0 < p) (hd : p ≤ s.score r) (hs : e i ≤ 4*factor p r*e (i+span r)) :
    Ample s.H (Level.atNode e i r) := by
  apply ample seg hi hs s.positive hp
  exact (Nat.mul_le_mul s.level_le hd).trans s.budget

def needed (w : Level) :=
  0 < s.score w.r ∧ Ample s.H w ∧ ¬(selected s.H w).early

abbrev Input := Subtype s.needed

def trial (u : s.Input) := selected s.H u.val

theorem accepts (u : s.Input) : (s.trial u).accepts := selected_ok s.positive u.property.2.1

def pair (u : s.Input) : Packet.Pair :=
  ⟨(s.trial u).x,(s.trial u).y,(s.accepts u).1.2.2⟩

def domain := context (Subtype.val : s.Input → Level)

theorem reads : Reads s.domain s.trial :=
  (access (Subtype.val : s.Input → Level)).selected s.H

theorem item (i : Packet.Index s.L) :
    Value s.domain (fun u => (s.pair u).item s.L i) := by
  cases i with
  | none =>
    exact (s.reads.Q (Packet.tag s.L)).congr fun u =>
      (s.trial u).exact_mixed u.property.2.1 (s.accepts u) u.property.2.2 _
        (Packet.tag_lt s.L).le
  | some j =>
    exact (s.reads.P j.val).congr fun u =>
      (s.trial u).exact_pure u.property.2.1 (s.accepts u) u.property.2.2 _ j.isLt

theorem run :
    ∃ v : Level → Result, Fast Level.context (Result.view.pull v) ∧
      ∀ u : s.Input, (v u.val).correct (s.pair u) (s.speed u.val.r) (s.steps u.val.r) := by
  let I := fun i : Packet.Index s.L => Encoding.natural (fun u => (s.pair u).item s.L i)
  let d := fun u : s.Input => s.speed u.val.r
  let t := fun u : s.Input => s.steps u.val.r
  let B := (Encoding.vector I).pair ((Encoding.unary d).pair (.unary t))
  have a : Access s.domain Subtype.val := access _
  have hd : Counter s.domain d := (a.r.div (.const _ s.divisor)).times (2^60)
  have ht : Counter s.domain t := (hd.succ.times s.C).exp
    (a.bound.of_le (fun u => s.steps_le u.property.1))
  have f : Fast s.domain B :=
    (Fast.collect (F:=I) s.item).pair (hd.reads.pair ht.reads)
  have hi : Packet.Visible s.L B s.pair := fun i =>
    (Natural.input _).comp ((Maps.component I i).comp (.left _ _))
  have h₁ : Count B d := (Count.unary d).comp ((Maps.left _ _).comp (.right _ _))
  have h₂ : Count B t := (Count.unary t).comp ((Maps.right _ _).comp (.right _ _))
  obtain ⟨y,hy,he⟩ := s.setup hi h₁ h₂ (fun u => s.speed_ge u.property.1)
  obtain ⟨v,hv,hw⟩ := extend (w:=Subtype.val) (v:=y) (f.seq (hd.limit.add ht.limit) hy)
  exact ⟨v,hv,fun u => by rw [hw u]; exact he u⟩

end Schedule

end ShortGCD.Acceleration.Local
