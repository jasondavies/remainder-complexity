module

public import ShortGCD.Deterministic.Arithmetic
public import ShortGCD.Deterministic.Engine

@[expose] public section

/-! # Generating and checking the arithmetic metadata

Only six numbers describe a proposed package. Validation checks the
integer tests for every grid cell. The fixed slot names select formulas,
and every such formula can be evaluated on unary counters.
-/

noncomputable section

namespace ShortGCD.Deterministic

open Words FixedRegister.Pulses FixedRegister.Pulses.Seed

variable {X Y : Type} {F : Domain X} {G : Domain Y} {s : X → Specs} {i k : X → ℕ}

theorem Number.powC (h : Number F i) (n : ℕ) : Number F (fun x => i x^n) :=
  h.pow (.const F n)

theorem Number.times (h : Number F i) (n : ℕ) : Number F (fun x => n*i x) :=
  (Number.const F n).mul h

theorem Number.plus (h : Number F i) (n : ℕ) : Number F (fun x => i x+n) :=
  h.add (.const F n)

structure Metadata (F : Domain X) (s : X → Specs) : Prop where
  d : Number F (fun x => (s x).d)
  n : Number F (fun x => (s x).n)
  r : Number F (fun x => (s x).A.r)
  stride : Number F (fun x => (s x).A.P)
  c : Number F (fun x => (s x).A.c)
  T : Number F (fun x => (s x).A.T)

namespace Metadata

variable (h : Metadata F s)
include h

theorem pull {u : Y → X} (hu : Refines G F u) : Metadata G (fun y => s (u y)) :=
  ⟨h.d.pull hu,h.n.pull hu,h.r.pull hu,h.stride.pull hu,h.c.pull hu,h.T.pull hu⟩

theorem D : Number F (fun x => (s x).D) := (Number.const F 2).pow h.d
theorem B : Number F (fun x => (s x).B) := h.D.pow (h.n.times 8)
theorem K : Number F (fun x => (s x).K) := ((h.D.pow h.n).powC 4).mul (h.B.powC 127)
theorem J : Number F (fun x => (s x).J) := h.B.powC 128
theorem ticks : Number F (fun x => (s x).ticks) := h.n.times (2^30)
theorem index : Number F (fun x => (s x).index) :=
  (Number.const F 1).add (h.ticks.times 64)
theorem middle : Number F (fun x => (s x).middle) :=
  (Number.const F 1).add ((h.ticks.sub (.const F 400)).times 64)

theorem base (b : Bool) : Number F (fun x => (s x).unitScale b) := by
  cases b
  · exact h.K
  · exact h.J

theorem den : Number F (fun x => (s x).A.den) := h.r.times 16
theorem modulus (hi : Number F i) : Number F (fun x => (s x).A.modulus (i x)) :=
  (h.den.add h.c).add (h.stride.mul hi)
theorem entry (hi : Number F i) : Number F (fun x => (s x).entry (i x)) :=
  (h.T.mod (h.modulus hi)).sub (h.r.times 8)

theorem seed : Number F (fun x => (s x).A.seed (s x).B) :=
  ((((((h.B.powC 24).div h.den).mul h.stride).times 2).plus 1).mul h.den).add h.c

theorem factor_number (j : Factor) : Number F (fun x => factor (s x).A (s x).B j) := by
  unfold Factor at j
  fin_cases j
  · exact .const F 0
  · exact h.B
  · exact h.B.powC 8
  · exact h.B.powC 15
  · exact (h.B.powC 15).plus 1
  · exact h.B.powC 16
  · exact (h.B.powC 16).plus 1
  · exact .const F (Nat.fib 63)
  · exact .const F (Nat.fib 64)
  · exact .const F (Nat.fib 65)
  · exact h.r
  · exact h.r.plus 1

theorem label_number (j : Label) : Number F (fun x => label (s x).A (s x).B j) := by
  rcases j with (_|_)|⟨j,a,b⟩
  · exact h.T.mul (.const F 65536)
  · exact h.seed.mul (.const F 65536)
  · exact (((h.factor_number j).mul (.const F a.val)).plus (b.val+1)).mul h.den

theorem clock (j : TrackId) (hk : Number F k) (hi : Number F i) :
    Number F (fun x => SpecTrack (s x) (k x) (i x) j) := by
  cases j with
  | none =>
    exact (((hi.plus 512).fib.times 2).sub ((hi.plus 448).fib.times 16777216)).mul
      (hk.div (.const F 16777216))
  | some j =>
    exact ((h.label_number j).mul (hi.plus 512).fib).mul (hk.div (h.den.times 16777216))

omit h in
theorem center (hk : Number F k) (hi : Number F i) :
    Number F (fun x => Seed.center (k x) (i x)) := (hi.succ.plus 512).fib.mul hk

theorem unit (hk : Number F k) (hi : Number F i) :
    Number F (fun x => quantum (s x).B (k x) (i x)) :=
  (hi.plus 512).fib.mul (hk.div ((h.B.powC 24).times 256))

theorem shift (j : Fin 5) : Number F (fun x => (s x).shift j) := by
  fin_cases j
  · exact .const F 0
  · exact .const F 1
  · exact center h.K h.index
  · exact h.unit h.J h.index
  · exact h.unit h.J h.index.succ

theorem option (j : Fin 9) : Number F (fun x => (s x).option j) := by
  fin_cases j
  · exact .const F 0
  · exact .const F 1
  · exact .const F 64
  · exact .const F 512
  · exact .const F 1024
  · exact h.B.times 1024
  · exact (h.B.times 1024).pred
  · exact (h.B.times 1024).plus 128
  · exact (h.B.times 1024).plus 127

theorem coefficient (q : Coeff) : Number F (fun x => (s x).val q) := by
  rcases q with ⟨b,j,v⟩|⟨b,_|v⟩|v|⟨b,j⟩|⟨a,j⟩|j
  · exact h.clock j (h.base b) (h.index.plus v.toNat)
  · exact center (h.base b) h.index
  · exact h.unit (h.base b) (h.index.plus v.toNat)
  · exact h.unit h.K (h.middle.plus v.toNat)
  · cases b
    · exact h.B.powC j.val
    · exact ((h.index.succ.plus 512).fib.times 1024).mul (h.B.powC j.val)
  · exact ((h.option a).mul (center h.J h.index)).add (h.shift j)
  · fin_cases j
    · exact .const F 1
    · exact h.J
    · exact h.J.div (.const _ 2)
    · exact h.J.div (.const _ 4)
    · exact (h.J.times 3).div (.const _ 4)
    · exact (center h.K h.index).plus 1

theorem word (j : Letter) : Number F (fun x => (s x).word j) := by
  rcases j with i|j|⟨c,j⟩
  · exact .const F i.val
  · fin_cases j
    · exact h.D
    · exact h.D.powC 8
    · exact h.D.powC 12
    · exact h.B
    · exact h.B.div (.const F 2)
  · exact ((h.coefficient c).div (h.B.powC j.val)).mod h.B

theorem initial (j : SlotName) : Number F (fun x => (s x).initial j) := by
  rcases j with ⟨j,v⟩|⟨j,v⟩|(_|_)
  · exact h.coefficient (.clock false j v)
  · exact (h.coefficient (.center false)).add ((h.word j).mul (h.coefficient (.unit false v)))
  · exact (h.coefficient (.center false)).plus 1
  · exact h.coefficient (.center false)


end Metadata

/-- Quantification over a bounded counter, with a domain-independent
body. The latter can use all earlier registers and the counter. -/
theorem Checks.below {p : X → ℕ → Prop} (hi : Number F i)
    (h : ∀ {Y : Type} {G : Domain Y} {u : Y → X} {j : Y → ℕ},
      Refines G F u → Number G j → Checks G (fun y => p (u y) (j y))) :
    Checks F (fun x => ∀ j < i x, p x j) :=
  Checks.all (p:=p) hi (h (F.root i) hi.index)

theorem Checks.some {p : X → ℕ → Prop} (hi : Number F i)
    (h : ∀ {Y : Type} {G : Domain Y} {u : Y → X} {j : Y → ℕ},
      Refines G F u → Number G j → Checks G (fun y => p (u y) (j y))) :
    Checks F (fun x => ∃ j < i x, p x j) :=
  Checks.any (p:=p) hi (h (F.root i) hi.index)

theorem Checks.fixed {I : Type} [Finite I] {p : X → I → Prop}
    (h : ∀ i, Checks F (fun x => p x i)) : Checks F (fun x => ∀ i, p x i) := by
  classical
  let _ := Fintype.ofFinite I
  have a (s : Finset I) : Checks F (fun x => ∀ i ∈ s, p x i) := by
    induction s using Finset.induction_on with
    | empty => exact (Checks.trivial F True).congr (by simp)
    | insert i s _ ih => exact ((h i).and ih).congr (by simp)
  exact (a Finset.univ).congr (by simp)

namespace Metadata

variable (h : Metadata F s)
include h

theorem rows {a b : X → ℕ} (ha : Number F a) (hb : Number F b) (hi : Number F i) :
    Checks F (fun x => Table.Rows (s x).D (a x) (b x)
      ((s x).entry (i x)) ((s x).entry (i x+1)) ((s x).entry (i x+2)) ((s x).entry (i x+3))) := by
  have p := h.entry hi
  have q := h.entry (hi.plus 1)
  have r := h.entry (hi.plus 2)
  have v := h.entry (hi.plus 3)
  have k := h.D.powC 3
  have l := h.D.powC 8
  have A := (q.times 2).mul hb
  have B := (p.times 2).mul ha
  unfold Table.Rows
  exact ((Number.const F 0).lt q).and ((q.le k).and ((p.le k).and ((A.lt (B.add l)).and
    ((B.lt (A.add l)).and ((v.lt q).and ((r.le (p.plus 1)).and
      ((q.mul r).eq ((p.mul v).plus 1))))))))

theorem table : Checks F (fun x => Table.Check (s x).D (s x).entry) := by
  unfold Table.Check
  refine Checks.below (h.D.powC 12) ?_
  intro Y G u a hu ha
  have k := h.pull hu
  refine Checks.below (k.D.powC 12) ?_
  intro Z H v b hv hb
  have t := k.pull hv
  have e := ha.pull hv
  have j := ((e.mul (t.D.powC 12)).add hb).times 5
  exact ((t.D.powC 8).le e).imp ((e.le (t.D.powC 9)).imp ((hb.le (t.D.powC 10)).imp
    (((hb.le e).imp (t.rows e hb j)).and ((t.entry (j.plus 4)).eq (hb.div (e.plus 1))))))

theorem valid : Checks F (fun x => (s x).Valid) := by
  have h₀ : Checks F (fun x => ∃ l ≤ (s x).n, (s x).A.den = 2^l) := by
    have hi := Checks.some (p:=fun x l => (s x).A.den = 2^l) h.n.succ
      (fun hu hj => (h.den.pull hu).eq ((Number.const _ 2).pow hj))
    exact hi.congr fun x => by simp
  unfold Specs.Valid
  refine ((Number.const F (2^60)).le h.d).and (((Number.const F 8).le h.n).and
    (((Number.const F 0).lt h.r).and (h₀.and ((h.stride.le h.den).and ((h.c.le h.den).and
      (((Number.const F 0).lt h.T).and ((h.T.le ((Number.const F 2).pow h.n)).and (Checks.and ?_ h.table))))))))
  refine Checks.below ((h.D.powC 24).times 5) ?_
  intro Y G u j hu hj
  have t := h.pull hu
  have e := t.entry hj
  exact (((t.c.add (t.stride.mul hj)).times 64).le t.den).and
    (((((e.plus 2).powC 2).times 16).le t.r).and (((e.times 65536).le t.den).and
      ((t.T.mod (t.modulus hj)).eq ((t.r.times 8).add e))))

end Metadata
end ShortGCD.Deterministic
