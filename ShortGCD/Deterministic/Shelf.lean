module

public import ShortGCD.Deterministic.Parameters

@[expose] public section

/-! # A fixed array of words available throughout a stage

The clock and word slots are named independently of their contents.
Several signals can be computed in parallel. Reusing a signal at a
later tick calls the copy circuit once per intervening tick.
-/

noncomputable section

namespace ShortGCD.Deterministic.Words

structure Stage where
  P : Package
  Z : ℝ
  pos : 0 < Z
  ticks : ℕ

variable {X Y : Type} {A : Encoding X} {B : Encoding Y}
  {p : X → Stage} {q : Y → X} {d i j : ℕ} {f g : X → ℝ} {u v : X → ℕ}

def Stage.advance (s : Stage) (n : ℕ) : Stage := {s with ticks := s.ticks-n}
def Stage.site (s : Stage) (n : ℕ) : Site := s.P.site s.Z s.pos (s.ticks-n)

@[simp] theorem Stage.advance_zero (s : Stage) : s.advance 0 = s := by simp [Stage.advance]
@[simp] theorem Stage.advance_add (s : Stage) (i j : ℕ) :
    (s.advance i).advance j = s.advance (i+j) := by simp [Stage.advance,Nat.sub_sub]

def sites (p : X → Stage) (i : ℕ) := fun x => (p x).site i

theorem next_sites (p : X → Stage) (i : ℕ) : drop (sites p i) 1 = sites p (i+1) := by
  funext x
  unfold drop sites Site.step Stage.site Package.site
  simp [Nat.sub_sub]

theorem later_sites (p : X → Stage) (i j : ℕ) : drop (sites p i) j = sites p (i+j) := by
  funext x
  unfold drop sites Site.step Stage.site Package.site
  simp [Nat.sub_sub]

abbrev W (A : Encoding X) (p : X → Stage) (i : ℕ) (f : X → ℝ) := Word A (sites p i) f
abbrev R (A : Encoding X) (p : X → Stage) (i : ℕ) (f : X → ℝ) := Raw A (sites p i) f
abbrev N (A : Encoding X) (p : X → Stage) (i : ℕ) (u : X → ℕ) :=
  W A p i (fun x => (u x:ℝ))
abbrev Data (A : Encoding X) (p : X → Stage) (i : ℕ) (u : X → ℕ) :=
  R A p i (fun x => (u x:ℝ))

def letterValue (p : X → Stage) (i : ℕ) (j : Letter) (b : Bool) (x : X) :=
  FixedRegister.Pulses.base (sites p i x).E + (p x).P.word j * weight (sites p i x) b

def letters (p : X → Stage) (i : ℕ) : Encoding X :=
  .mkPair (fun j : Letter × Bool => letterValue p i j.1 j.2) (J:=Empty) Empty.elim

def shelf (p : X → Stage) (i : ℕ) := (clockStore (sites p i)).pair (letters p i)

structure Shelf (A : Encoding X) (p : X → Stage) (i : ℕ) : Prop where
  bank : Bank A (sites p i)
  letter : ∀ j : Letter, N A p i (fun x => (p x).P.word j)

theorem Shelf.input (p : X → Stage) (i : ℕ) : Shelf (shelf p i) p i where
  bank := (Bank.input (sites p i)).comp (.left _ _)
  letter := by
    intro j
    refine ⟨?_,?_⟩
    · intro x
      rw [Nat.abs_cast]
      change ((p x).P.word j:ℝ) ≤ ((p x).P.B:ℝ)^2
      exact_mod_cast ((p x).P.word_size j).trans
        (Nat.le_self_pow (by decide : 2 ≠ 0) (p x).P.B)
    · intro b
      exact (Read.get (k:=Kind.data) (letters p i) (j,b)).comp (.right _ _)

theorem Shelf.comp (h : Shelf A p i) (hq : Maps B A q) :
    Shelf B (fun y => p (q y)) i := ⟨h.bank.comp hq,fun j => (h.letter j).comp hq⟩

theorem Shelf.maps {p : Y → Stage} {f : X → Y} (h : Shelf A (fun x => p (f x)) i) :
    Maps A (shelf p i) f :=
  Maps.both (Bank.maps h.bank) (Maps.tuple (fun ⟨j,b⟩ => (h.letter j).here b) (fun t => t.elim))

theorem Shelf.later (h : Shelf A p 0) (j : ℕ) (hj : ∀ x, j ≤ (p x).ticks) :
    Shelf A p j := by
  have ht : ∀ x, j ≤ (sites p 0 x).ticks := hj
  refine ⟨?_,fun i => ?_⟩
  · simpa only [later_sites,Nat.zero_add] using h.bank.advance j ht
  · simpa only [later_sites,Nat.zero_add] using (h.letter i).retain h.bank j ht

/-- `Power A p d` gives the current shelf and at least `d` remaining ticks. -/
structure Power (A : Encoding X) (p : X → Stage) (d : ℕ) : Prop extends Shelf A p 0 where
  time : ∀ x, d ≤ (p x).ticks

theorem Power.comp (H : Power A p d) (hq : Maps B A q) :
    Power B (fun y => p (q y)) d := ⟨H.toShelf.comp hq,fun y => H.time (q y)⟩

theorem Power.atTime (H : Power A p d) (i : ℕ) (hi : i ≤ d) :
    Shelf A p i := H.later i (fun x => hi.trans (H.time x))

theorem Power.layer (H : Power A p d) (i : ℕ) (hi : i < d) : Layer A (sites p i) := by
  have h := H.atTime i hi.le
  refine ⟨h.bank,?_,?_⟩
  · exact (h.letter (.inl 1)).congr (fun _ => Nat.cast_one)
  · intro x
    change 1 ≤ (p x).ticks-i
    have := H.time x
    omega

theorem Power.zero (H : Power A p d) (i : ℕ) (hi : i ≤ d) : R A p i (fun _ => 0) :=
  (H.atTime i hi).bank.zero

theorem Power.digit (H : Power A p d) (i : ℕ) (hi : i ≤ d) (j : ℕ) (hj : j < 6) :
    N A p i (fun _ => j) := (H.atTime i hi).letter (.inl ⟨j,hj⟩)

theorem Power.radix (H : Power A p d) (i : ℕ) (hi : i ≤ d) :
    N A p i (fun x => (p x).P.D) := (H.atTime i hi).letter (.inr (.inl 0))

theorem Power.big (H : Power A p d) (i : ℕ) (hi : i ≤ d) :
    N A p i (fun x => (p x).P.B) := (H.atTime i hi).letter (.inr (.inl 3))

theorem Power.half (H : Power A p d) (i : ℕ) (hi : i ≤ d) :
    N A p i (fun x => (p x).P.B/2) := (H.atTime i hi).letter (.inr (.inl 4))


theorem Power.space (H : Power A p d) (i j : ℕ) (h : i+j ≤ d) :
    ∀ x, j ≤ (sites p i x).ticks := by
  intro x
  change j ≤ (p x).ticks-i
  have := H.time x
  omega

theorem Raw.delay (h : R A p i f) (H : Power A p d) (j : ℕ) (hi : i ≤ j) (hj : j ≤ d) :
    R A p j f := by
  have hs := h.retain (H.atTime i (hi.trans hj)).bank (j-i) (H.space _ _ (by omega))
  rwa [later_sites,Nat.add_sub_of_le hi] at hs

theorem Word.delay (h : W A p i f) (H : Power A p d) (j : ℕ) (hi : i ≤ j) (hj : j ≤ d) :
    W A p j f := by
  have hs := h.retain (H.atTime i (hi.trans hj)).bank (j-i) (H.space _ _ (by omega))
  rwa [later_sites,Nat.add_sub_of_le hi] at hs

theorem Raw.plus (h : R A p i f) (hg : R A p i g) (H : Power A p d) (hi : i < d)
    (hs : ∀ x, |f x+g x| ≤ (p x).Z) : R A p (i+1) (fun x => f x+g x) := by
  rw [R,← next_sites]
  exact h.add hg (H.layer i hi) hs

theorem Raw.minus (h : R A p i f) (hg : R A p i g) (H : Power A p d) (hi : i < d)
    (hs : ∀ x, |f x-g x| ≤ (p x).Z) : R A p (i+1) (fun x => f x-g x) := by
  rw [R,← next_sites]
  exact h.sub hg (H.layer i hi) hs

theorem Word.plus (h : W A p i f) (hg : W A p i g) (H : Power A p d) (hi : i < d)
    (hs : ∀ x, |f x+g x| ≤ ((p x).P.B:ℝ)^2) : W A p (i+1) (fun x => f x+g x) := by
  rw [W,← next_sites]
  exact h.add hg (H.layer i hi) hs

theorem Word.minus (h : W A p i f) (hg : W A p i g) (H : Power A p d) (hi : i < d)
    (hs : ∀ x, |f x-g x| ≤ ((p x).P.B:ℝ)^2) : W A p (i+1) (fun x => f x-g x) := by
  rw [W,← next_sites]
  exact h.sub hg (H.layer i hi) hs

theorem Word.timesW (h : N A p i u) (hg : W A p i g) (H : Power A p d) (hi : i < d)
    (hs : ∀ x, |(u x:ℝ)*g x| ≤ ((p x).P.B:ℝ)^2) :
    W A p (i+1) (fun x => (u x:ℝ)*g x) := by
  rw [W,← next_sites]
  exact h.mul hg (H.layer i hi) hs

theorem Word.timesR (h : N A p i u) (hg : R A p i g) (H : Power A p d) (hi : i < d)
    (ht : ∀ x, 2*((p x).P.B:ℝ)^16*|g x| ≤ (p x).Z)
    (hs : ∀ x, |(u x:ℝ)*g x| ≤ (p x).Z) :
    R A p (i+1) (fun x => (u x:ℝ)*g x) := by
  rw [R,← next_sites]
  exact h.mulR hg (H.layer i hi) ht hs

theorem Raw.timesB (h : R A p i f) (H : Power A p d) (hi : i < d)
    (hs : ∀ x, |(p x).P.B*f x| ≤ (p x).Z) :
    R A p (i+1) (fun x => (p x).P.B*f x) := by
  rw [R,← next_sites]
  exact h.times (H.layer i hi) hs

theorem Word.addN (h : N A p i u) (hg : N A p i v) (H : Power A p d) (hi : i < d)
    (hs : ∀ x, u x+v x ≤ (p x).P.B^2) : N A p (i+1) (fun x => u x+v x) := by
  refine (h.plus hg H hi ?_).congr (fun x => (Nat.cast_add ..).symm)
  intro x
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast hs x

theorem Word.mulN (h : N A p i u) (hg : N A p i v) (H : Power A p d) (hi : i < d)
    (hs : ∀ x, u x*v x ≤ (p x).P.B^2) : N A p (i+1) (fun x => u x*v x) := by
  refine (h.timesW hg H hi ?_).congr (fun x => (Nat.cast_mul ..).symm)
  intro x
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast hs x

theorem Word.subN (h : N A p i u) (hg : N A p i v) (H : Power A p d) (hi : i < d)
    (hle : ∀ x, v x ≤ u x) : N A p (i+1) (fun x => u x-v x) := by
  refine (h.minus hg H hi ?_).congr (fun x => (Nat.cast_sub (hle x)).symm)
  intro x
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hle x)))]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (abs_le.mp (h.fits x)).2

theorem Word.readLabel (h : N A p i u) (H : Power A p d) (hi : i < d)
    (hn : ∀ x, u x < Table.cap (p x).P.D)
    (hs : ∀ x, (p x).P.entry (u x) ≤ (p x).P.B^2) :
    N A p (i+1) (fun x => (p x).P.entry (u x)) := by
  rw [N,W,← next_sites]
  exact h.lookup (H.layer i hi) hn hs


theorem Word.trim (h : W A p i f) (H : Power A p d) (hi : i < d) (b : Bool)
    (hf : ∀ x, 0 ≤ f x) :
    N A p (i+1) (fun x => ⌊f x/scale (sites p i x) b⌋₊) := by
  have hs : N A p i (fun x => scale (sites p i x) b) := by
    cases b
    · exact H.digit i hi.le 1 (by decide)
    · exact H.big i hi.le
  rw [N,W,← next_sites]
  exact h.floor (H.layer i hi) hf b hs

theorem Raw.distance (h : R A p i f) (hg : R A p i g) (H : Power A p d) (hi : i < d)
    (hs : ∀ x, |f x-g x| ≤ (p x).Z) :
    R A p (i+1) (fun x => |f x-g x|) := by
  have h₁ := h.minus hg H hi hs
  have h₂ := hg.minus h H hi (fun x => by rw [abs_sub_comm]; exact hs x)
  refine (h₁.choose h₂ (hg.le h)).congr ?_
  intro x
  by_cases he : g x ≤ f x
  · simp [he,abs_of_nonneg (sub_nonneg.mpr he)]
  · simp [he,abs_of_neg (sub_neg.mpr (lt_of_not_ge he))]

theorem Word.distance (h : W A p i f) (hg : W A p i g) (H : Power A p d) (hi : i < d)
    (hs : ∀ x, |f x-g x| ≤ ((p x).P.B:ℝ)^2) :
    W A p (i+1) (fun x => |f x-g x|) := by
  have h₁ := h.minus hg H hi hs
  have h₂ := hg.minus h H hi (fun x => by rw [abs_sub_comm]; exact hs x)
  refine (h₁.choose h₂ (hg.le h)).congr ?_
  intro x
  by_cases he : g x ≤ f x
  · simp [he,abs_of_nonneg (sub_nonneg.mpr he)]
  · simp [he,abs_of_neg (sub_neg.mpr (lt_of_not_ge he))]

theorem Raw.bare (h : Data A p i u) (H : Power A p d) (hi : i ≤ d) :
    Natural A u := h.take (H.atTime i hi).bank (fun _ => Nat.cast_nonneg _)

theorem Raw.leN (h : Data A p i u) (g : Data A p i v) : Test A (fun x => u x ≤ v x) :=
  (h.le g).congr (fun _ => Nat.cast_le)

theorem Raw.ltN (h : Data A p i u) (g : Data A p i v) : Test A (fun x => u x < v x) :=
  (h.lt g).congr (fun _ => Nat.cast_lt)

theorem Word.leN (h : N A p i u) (g : N A p i v) : Test A (fun x => u x ≤ v x) :=
  (h.le g).congr (fun _ => Nat.cast_le)

theorem Word.ltN (h : N A p i u) (g : N A p i v) : Test A (fun x => u x < v x) :=
  (h.lt g).congr (fun _ => Nat.cast_lt)

/-- Constant words and masks transported to the start of another subroutine. -/
theorem Shelf.advanced (h : Shelf A p i) : Shelf A (fun x => (p x).advance i) 0 :=
  ⟨h.bank,h.letter⟩

end ShortGCD.Deterministic.Words
