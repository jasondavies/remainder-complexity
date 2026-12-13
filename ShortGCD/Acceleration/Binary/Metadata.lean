module

public import ShortGCD.Acceleration.Binary.Sums
public import ShortGCD.Deterministic.Opening

@[expose] public section

/-! # Computing the initial register coefficients

The loop counts for Fibonacci numbers and variable exponents are
short. The other magnitudes are allowed a singly exponential number
of bits.
-/

noncomputable section

namespace ShortGCD.Acceleration.Binary

open Deterministic.Words FixedRegister.Pulses FixedRegister.Pulses.Seed
open scoped Classical

variable {X : Type} {F : Domain X} {s : X → Specs} {i k : X → ℕ}

theorem Short.succ (h : Short F i) : Short F (fun x => i x+1) := h.plus 1

theorem Word.pred (h : Word F i) : Word F (fun x => i x-1) := h.sub (.const F 1)

structure Metadata (F : Domain X) (s : X → Specs) : Prop where
  d : Short F (fun x => (s x).d)
  n : Short F (fun x => (s x).n)
  r : Word F (fun x => (s x).A.r)
  stride : Word F (fun x => (s x).A.P)
  c : Word F (fun x => (s x).A.c)
  T : Word F (fun x => (s x).A.T)

namespace Metadata

variable (h : Metadata F s)
include h

theorem D : Word F (fun x => (s x).D) := (Word.const F 2).pow h.d
theorem B : Word F (fun x => (s x).B) := h.D.pow (h.n.times 8)
theorem K : Word F (fun x => (s x).K) := ((h.D.pow h.n).powC 4).mul (h.B.powC 127)
theorem J : Word F (fun x => (s x).J) := h.B.powC 128
theorem ticks : Short F (fun x => (s x).ticks) := h.n.times (2^30)
theorem index : Short F (fun x => (s x).index) :=
  (Short.const F 1).add (h.ticks.times 64)
theorem middle : Short F (fun x => (s x).middle) :=
  (Short.const F 1).add ((h.ticks.sub (.const F 400)).times 64)

theorem base (b : Bool) : Word F (fun x => (s x).unitScale b) := by
  cases b
  · exact h.K
  · exact h.J

theorem den : Word F (fun x => (s x).A.den) := h.r.times 16

theorem seed : Word F (fun x => (s x).A.seed (s x).B) :=
  ((((((h.B.powC 24).div h.den).mul h.stride).times 2).plus 1).mul h.den).add h.c

theorem factor_number (j : Factor) : Word F (fun x => factor (s x).A (s x).B j) := by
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

theorem label_number (j : Label) : Word F (fun x => label (s x).A (s x).B j) := by
  rcases j with (_|_)|⟨j,a,b⟩
  · exact h.T.mul (.const F 65536)
  · exact h.seed.mul (.const F 65536)
  · exact (((h.factor_number j).mul (.const F a.val)).plus (b.val+1)).mul h.den

theorem clock (j : TrackId) (hk : Word F k) (hi : Short F i) :
    Word F (fun x => SpecTrack (s x) (k x) (i x) j) := by
  cases j with
  | none =>
    exact (((hi.plus 512).fib.times 2).sub ((hi.plus 448).fib.times 16777216)).mul
      (hk.div (.const F 16777216))
  | some j =>
    exact ((h.label_number j).mul (hi.plus 512).fib).mul (hk.div (h.den.times 16777216))

omit h in
theorem center (hk : Word F k) (hi : Short F i) :
    Word F (fun x => Seed.center (k x) (i x)) := (hi.succ.plus 512).fib.mul hk

theorem unit (hk : Word F k) (hi : Short F i) :
    Word F (fun x => quantum (s x).B (k x) (i x)) :=
  (hi.plus 512).fib.mul (hk.div ((h.B.powC 24).times 256))

theorem shift (j : Fin 5) : Word F (fun x => (s x).shift j) := by
  fin_cases j
  · exact .const F 0
  · exact .const F 1
  · exact center h.K h.index
  · exact h.unit h.J h.index
  · exact h.unit h.J h.index.succ

theorem option (j : Fin 9) : Word F (fun x => (s x).option j) := by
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

theorem coefficient (q : Coeff) : Word F (fun x => (s x).val q) := by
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

theorem word (j : Letter) : Word F (fun x => (s x).word j) := by
  rcases j with i|j|⟨c,j⟩
  · exact .const F i.val
  · fin_cases j
    · exact h.D
    · exact h.D.powC 8
    · exact h.D.powC 12
    · exact h.B
    · exact h.B.div (.const F 2)
  · exact ((h.coefficient c).div (h.B.powC j.val)).mod h.B

theorem initial (j : SlotName) : Word F (fun x => (s x).initial j) := by
  rcases j with ⟨j,v⟩|⟨j,v⟩|(_|_)
  · exact h.coefficient (.clock false j v)
  · exact (h.coefficient (.center false)).add ((h.word j).mul (h.coefficient (.unit false v)))
  · exact (h.coefficient (.center false)).plus 1
  · exact h.coefficient (.center false)


end Metadata

end ShortGCD.Acceleration.Binary
