module

public import ShortGCD.Deterministic.Grid

@[expose] public section

/-! # Keeping and transporting signals

Raw displacements have constant physical size. A word is represented
at two adjacent Fibonacci scales, which change at each tick. In each
case the proof gives uniform availability from the same input encoding.
-/

noncomputable section

namespace ShortGCD.Deterministic.Words

open FixedRegister.Pulses

def weight (s : Site) (b : Bool) := unit s.B (s.lane b)

def delta (p : X → Site) (b : Bool) (f : X → ℝ) := fun x => f x * weight (p x) b

structure Raw (A : Encoding X) (p : X → Site) (f : X → ℝ) : Prop where
  fits : ∀ x, |f x| ≤ (p x).Z
  here : Here A p 16777216 f

structure Word (A : Encoding X) (p : X → Site) (f : X → ℝ) : Prop where
  fits : ∀ x, |f x| ≤ ((p x).B:ℝ)^2
  here : ∀ b, Here A p 16777216 (delta p b f)

/-- A copy of the integer unit lives on every active clock. -/
structure Layer (A : Encoding X) (p : X → Site) : Prop where
  bank : Bank A p
  one : Word A p (fun _ => 1)
  left : ∀ x, 1 ≤ (p x).ticks

variable {X Y : Type} {A : Encoding X} {p : X → Site} {q : Y → X}
  {f g : X → ℝ} {B : Encoding Y} {i j : ℕ}

def rawStore (p : X → Site) (f : X → ℝ) : Encoding X :=
  .scalar (fun x => base (p x).E + f x)

def wordStore (p : X → Site) (f : X → ℝ) : Encoding X :=
  .mkPair (fun b : Bool => fun x => base (p x).E + delta p b f x) (J:=Empty) Empty.elim

theorem Raw.input (h : ∀ x, |f x| ≤ (p x).Z) : Raw (rawStore p f) p f :=
  ⟨h,Datum.scalar _⟩

theorem Word.input (h : ∀ x, |f x| ≤ ((p x).B:ℝ)^2) : Word (wordStore p f) p f :=
  ⟨h,fun b => Read.get (k:=Kind.data) (wordStore p f) b⟩

theorem Raw.maps {q : X → Y} {r : Y → Site} {u : Y → ℝ}
    (h : Raw A (fun x => r (q x)) (fun x => u (q x))) : Maps A (rawStore r u) q :=
  Maps.scalar h.here

theorem Word.maps {q : X → Y} {r : Y → Site} {u : Y → ℝ}
    (h : Word A (fun x => r (q x)) (fun x => u (q x))) : Maps A (wordStore r u) q :=
  Maps.tuple h.here (fun j => j.elim)

theorem Raw.comp (h : Raw A p f) (hq : Maps B A q) :
    Raw B (fun y => p (q y)) (fun y => f (q y)) :=
  ⟨fun _ => h.fits _,Read.comp h.here hq⟩

theorem Word.comp (h : Word A p f) (hq : Maps B A q) :
    Word B (fun y => p (q y)) (fun y => f (q y)) :=
  ⟨fun _ => h.fits _,fun b => Read.comp (h.here b) hq⟩

theorem Layer.comp (h : Layer A p) (hq : Maps B A q) :
    Layer B (fun y => p (q y)) := ⟨h.bank.comp hq,h.one.comp hq,fun _ => h.left _⟩

theorem Raw.congr (h : Raw A p f) (he : ∀ x, f x = g x) : Raw A p g :=
  (funext he : f = g) ▸ h

theorem Word.congr (h : Word A p f) (he : ∀ x, f x = g x) : Word A p g :=
  (funext he : f = g) ▸ h

theorem Raw.small (h : Raw A p f) : Small p f := fun x => (p x).deck.raw_size (h.fits x)

theorem Word.small (h : Word A p f) (b : Bool) : Small p (delta p b f) :=
  fun x => (p x).deck.word_size ((p x).lane_eq b) (h.fits x)

theorem Raw.take (h : Raw A p f) (bk : Bank A p) (hp : ∀ x, 0 ≤ f x) : Datum A f :=
  h.here.take bk h.small hp

theorem Raw.lt (h : Raw A p f) (g' : Raw A p g) : Test A (fun x => f x < g x) :=
  h.here.lt g'.here

theorem Word.lt (h : Word A p f) (g' : Word A p g) : Test A (fun x => f x < g x) :=
  ((h.here true).lt (g'.here true)).congr fun x => mul_lt_mul_iff_left₀ ((p x).unit_pos true)

theorem Raw.le (h : Raw A p f) (g' : Raw A p g) : Test A (fun x => f x ≤ g x) :=
  h.here.le g'.here

theorem Word.le (h : Word A p f) (g' : Word A p g) : Test A (fun x => f x ≤ g x) :=
  ((h.here true).le (g'.here true)).congr fun x => mul_le_mul_iff_left₀ ((p x).unit_pos true)

theorem Raw.eq (h : Raw A p f) (g' : Raw A p g) : Test A (fun x => f x = g x) :=
  ((h.le g').and (g'.le h)).congr fun _ => le_antisymm_iff.symm

theorem Word.eq (h : Word A p f) (g' : Word A p g) : Test A (fun x => f x = g x) :=
  ((h.le g').and (g'.le h)).congr fun _ => le_antisymm_iff.symm

theorem Raw.choose {b : X → Prop} [DecidablePred b] (h : Raw A p f) (g' : Raw A p g)
    (ht : Test A b) : Raw A p (fun x => if b x then f x else g x) := by
  refine ⟨fun x => ?_,?_⟩
  · split <;> [exact h.fits x; exact g'.fits x]
  · exact (ht.choose h.here g'.here).congr (fun x => by by_cases h : b x <;> simp [h])

theorem Word.choose {b : X → Prop} [DecidablePred b] (h : Word A p f) (g' : Word A p g)
    (ht : Test A b) : Word A p (fun x => if b x then f x else g x) := by
  refine ⟨fun x => ?_,fun i => ?_⟩
  · split <;> [exact h.fits x; exact g'.fits x]
  · exact (ht.choose (h.here i) (g'.here i)).congr (fun x => by by_cases h : b x <;> simp [h,delta])

/-- Encode a raw output of a gate on the next center. -/
theorem raw_send (bk : Bank A p) (hl : ∀ x, 1 ≤ (p x).ticks)
    (hf : Here A p 32 f) (hs : ∀ x, |f x| ≤ (p x).Z) : Raw A (drop p 1) f := by
  have hp : Small p f := fun x => (p x).deck.raw_size (hs x)
  exact ⟨hs,(hf.move 2 bk hp (by decide) (by decide) (by decide)).shift bk hl
    (fun x => (drop p 1 x).deck.raw_size (hs x))⟩


private lemma delta_linear (s : Site) (f : ℝ) (h : 1 ≤ s.ticks) :
    f*weight (s.step 1) true = Nat.fib 63*(f*weight s true)-Nat.fib 64*(f*weight s false) ∧
    f*weight (s.step 1) false = Nat.fib 65*(f*weight s false)-Nat.fib 64*(f*weight s true) := by
  have H := s.jump h
  simp only [weight,Site.lane,Bool.false_eq_true,ite_true,ite_false,H.first,H.second]
  change f*unit s.B _ = _ ∧ f*unit s.B _ = _
  unfold unit mark
  -- Avoid evaluating the Fibonacci coefficients.
  generalize (Nat.fib 63:ℝ) = a
  generalize (Nat.fib 64:ℝ) = b
  generalize (Nat.fib 65:ℝ) = c
  constructor <;> ring

theorem word_send (bk : Bank A p) (hl : ∀ x, 1 ≤ (p x).ticks)
    (hf : ∀ b, Here A p 32 (delta p b f)) (hs : ∀ x, |f x| ≤ ((p x).B:ℝ)^2) :
    Word A (drop p 1) f := by
  have he (b : Bool) : Small p (delta p b f) :=
    fun x => (p x).deck.word_size ((p x).lane_eq b) (hs x)
  have hw (b : Bool) (n : ℕ) (hn : n ≤ 65) (x : X) :
      8*|(Nat.fib n:ℝ)*delta p b f x| ≤ (p x).E :=
    (p x).deck.fib_size ((p x).lane_eq b) (hs x) hn
  refine ⟨hs,fun b => Here.shift ?_ bk hl
    (fun x => (drop p 1 x).deck.word_size ((drop p 1 x).lane_eq b) (hs x))⟩
  cases b with
  | true =>
    refine ((hf false).amps (hf true) 8 7 bk (he _) (he _)
      (hw false 64 (by decide)) (hw true 63 (by decide))).congr ?_
    exact fun x => (delta_linear (p x) (f x) (hl x)).1.symm
  | false =>
    refine ((hf true).amps (hf false) 8 9 bk (he _) (he _)
      (hw true 64 (by decide)) (hw false 65 (by decide))).congr ?_
    exact fun x => (delta_linear (p x) (f x) (hl x)).2.symm

theorem Raw.copy (h : Raw A p f) (bk : Bank A p) (hl : ∀ x, 1 ≤ (p x).ticks) :
    Raw A (drop p 1) f :=
  raw_send bk hl (h.here.move 32 bk h.small le_rfl (by decide) (by decide)) h.fits

theorem Word.copy (h : Word A p f) (bk : Bank A p) (hl : ∀ x, 1 ≤ (p x).ticks) :
    Word A (drop p 1) f :=
  word_send bk hl (fun b => (h.here b).move 32 bk (h.small b) le_rfl (by decide)
    (by decide)) h.fits

@[simp] theorem drop_zero (p : X → Site) : drop p 0 = p := funext fun x => Site.step_zero (p x)

theorem drop_add (p : X → Site) (i j : ℕ) : drop (drop p i) j = drop p (i+j) :=
  funext fun x => Site.step_add (p x) i j

theorem Raw.retain (h : Raw A p f) (bk : Bank A p) (i : ℕ) (hl : ∀ x, i ≤ (p x).ticks) :
    Raw A (drop p i) f := by
  induction i with
  | zero => simpa only [drop_zero] using h
  | succ i ih =>
    have h₀ := fun x => Nat.le_of_succ_le (hl x)
    rw [← drop_add]
    exact (ih h₀).copy (bk.advance i h₀) (fun x => by
      change 1 ≤ (p x).ticks-i
      have := hl x
      omega)

theorem Word.retain (h : Word A p f) (bk : Bank A p) (i : ℕ) (hl : ∀ x, i ≤ (p x).ticks) :
    Word A (drop p i) f := by
  induction i with
  | zero => simpa only [drop_zero] using h
  | succ i ih =>
    have h₀ := fun x => Nat.le_of_succ_le (hl x)
    rw [← drop_add]
    exact (ih h₀).copy (bk.advance i h₀) (fun x => by
      change 1 ≤ (p x).ticks-i
      have := hl x
      omega)


theorem Raw.add (h : Raw A p f) (hg : Raw A p g) (L : Layer A p)
    (hs : ∀ x, |f x+g x| ≤ (p x).Z) : Raw A (drop p 1) (fun x => f x+g x) :=
  raw_send L.bank L.left (h.here.add hg.here L.bank h.small hg.small) hs

theorem Raw.sub (h : Raw A p f) (hg : Raw A p g) (L : Layer A p)
    (hs : ∀ x, |f x-g x| ≤ (p x).Z) : Raw A (drop p 1) (fun x => f x-g x) :=
  raw_send L.bank L.left (h.here.sub hg.here L.bank h.small hg.small) hs

theorem Word.add (h : Word A p f) (hg : Word A p g) (L : Layer A p)
    (hs : ∀ x, |f x+g x| ≤ ((p x).B:ℝ)^2) : Word A (drop p 1) (fun x => f x+g x) :=
  word_send L.bank L.left (fun b =>
    ((h.here b).add (hg.here b) L.bank (h.small b) (hg.small b)).congr
      fun _ => (add_mul ..).symm) hs

theorem Word.sub (h : Word A p f) (hg : Word A p g) (L : Layer A p)
    (hs : ∀ x, |f x-g x| ≤ ((p x).B:ℝ)^2) : Word A (drop p 1) (fun x => f x-g x) :=
  word_send L.bank L.left (fun b =>
    ((h.here b).sub (hg.here b) L.bank (h.small b) (hg.small b)).congr
      fun _ => (sub_mul ..).symm) hs

theorem Raw.times (h : Raw A p f) (L : Layer A p) (hs : ∀ x, |(p x).B*f x| ≤ (p x).Z) :
    Raw A (drop p 1) (fun x => (p x).B*f x) :=
  raw_send L.bank L.left (h.here.times 1 L.bank h.small (fun x => (p x).deck.raw_size (hs x))) hs

theorem Bank.zero (bk : Bank A p) : Raw A p (fun _ => 0) := by
  refine ⟨fun x => by simpa using (p x).cfg.pos.le,?_⟩
  exact (bk.plain 16777216 (by decide) (by decide)).congr fun x => (add_zero _).symm

end ShortGCD.Deterministic.Words
