module

public import ShortGCD.Deterministic.Grid

@[expose] public section

/-! # Deterministic measurement

Compare a residual with two clock registers to choose a dividend.
An offset is selected by one comparison of displacements. It can thus
be used in several probes without observing the quotient as an integer.
-/

noncomputable section

namespace ShortGCD.Deterministic.Words

open FixedRegister.Pulses

variable {X : Type} {A : Encoding X} {p : X → Site} {a d z : X → ℝ}
  {q c m : X → ℕ}

def Offset (A : Encoding X) (p : X → Site) (c : X → ℕ) : Prop :=
  Datum A (fun x => mark (p x).E (c x*192+96))

abbrev coeff (p : X → Site) (i : Factor) (x : X) := factor (p x).A (p x).B i

theorem Bank.offset (bk : Bank A p) (i : Factor) : Offset A p (coeff p i) :=
  bk.mask i 192 96 (by decide) (by decide) (by decide)

theorem Offset.select {d : X → ℕ} {q : X → Prop} [DecidablePred q]
    (h : Offset A p c) (h' : Offset A p d) (t : Test A q) :
    Offset A p (fun x => if q x then c x else d x) :=
  (t.choose h h').congr fun x => by by_cases h : q x <;> simp [h]

structure Sample (A : Encoding X) (p : X → Site) (a d : X → ℝ) (q : X → ℕ) : Prop where
  bank : Bank A p
  dividend : Datum A a
  high : Datum A (fun x => a x + mark (p x).E 64)
  divisor : Datum A d
  lo : ∀ x, 512*(p x).E ≤ a x - q x*d x
  hi : ∀ x, a x - q x*d x + 256*(p x).E ≤ d x

theorem Sample.probe (h : Sample A p a d q) (hc : Offset A p c) (hq : ∀ x, q x = c x+m x)
    (hd : Datum A (fun x => d x+z x)) (hz : Here A p 16777216 z) (hs : Small p z)
    (ht : ∀ x, |(q x:ℝ)*z x| ≤ (p x).E) :
    Here A p 32 (fun x => (m x:ℝ)*z x) := by
  have hc' (x : X) : |(c x:ℝ)*z x| ≤ (p x).E := by
    have h₀ := ht x
    rw [abs_mul,Nat.abs_cast] at h₀ ⊢
    exact (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show c x ≤ q x by rw [hq]; omega)) (abs_nonneg _)).trans h₀
  have h₁ : Here A p 96 (fun x => -((c x:ℝ)*z x)) := by
    refine Datum.rem hc (hz.move 192 h.bank hs le_rfl (by decide) (by decide)) c
      ?_ ?_ ?_ <;> intro x
    · unfold mark; push_cast; ring
    all_goals
      have h₀ := abs_le.mp (hc' x)
      have h₁ := abs_le.mp (hs x)
      norm_num [mark]
      linarith [(p x).pos]
  let u := fun x => a x - q x*d x
  have h₂ : Datum A u := by
    refine h.dividend.rem h.divisor q (fun _ => rfl) ?_ ?_ <;> intro x <;>
      unfold u <;> linarith [h.lo x,h.hi x,(p x).pos]
  have h₃ : Datum A (fun x => u x + mark (p x).E 64 - q x*z x) := by
    refine h.high.rem hd q ?_ ?_ ?_ <;> intro x
    · unfold u; ring
    all_goals
      have hx := abs_le.mp (ht x)
      have hy := abs_le.mp (hs x)
      norm_num [u,mark]
      linarith [h.lo x,h.hi x,(p x).pos]
  have h₄ : Datum A (fun x => mark (p x).E 64 - q x*z x) := by
    refine h₃.diff h₂ (fun x => by ring) ?_ ?_ <;> intro x <;>
      norm_num [u,mark] <;> linarith [abs_le.mp (ht x),h.lo x,(p x).pos]
  have he (x : X) : mark (p x).E 32 + (m x:ℝ)*z x =
      mark (p x).E 96 + -((c x:ℝ)*z x) - (mark (p x).E 64-q x*z x) := by
    rw [hq]
    norm_num [mark]
    ring
  refine Datum.diff h₁ h₄ he ?_ ?_ <;> intro x <;> rw [he] <;>
    norm_num [mark] <;> linarith [abs_le.mp (ht x),abs_le.mp (hc' x),(p x).pos]


/-- The scale may be greater than one when reading a quotient digit. -/
structure Probe (A : Encoding X) (p : X → Site) where
  i : Factor
  j : ℕ
  u : X → ℝ
  s : X → ℕ
  gap : X → ℝ
  low : 512 ≤ j
  high : j ≤ 8192
  bank : Bank A p
  divisor : Datum A (fun x => mark (p x).E (8*j) - gap x)
  positive : ∀ x, 0 < s x
  nn : ∀ x, 0 ≤ u x
  bound : ∀ x, 16*(u x+2)^2 ≤ (coeff p i x:ℝ)*s x
  eq : ∀ x, (coeff p i x:ℝ)*s x*gap x = u x*mark (p x).E (8*j)
  size : ∀ x, (coeff p i x:ℝ) ≤ ((p x).B:ℝ)^16
  fits : ∀ x, u x ≤ ((p x).B:ℝ)^2

namespace Probe

open Control

variable (H : Probe A p)

def amp (x : X) := mark (p x).E (8*H.j)
def den (x : X) := H.amp x - H.gap x
def dividend (x : X) := pick (coeff p H.i x) (H.amp x) (H.gap x)
def quotient (x : X) := ⌊H.dividend x / H.den x⌋₊
def estimate (x : X) := H.quotient x - coeff p H.i x
def exactValue (x : X) := ⌊H.u x / H.s x⌋₊
def residual (x : X) := H.dividend x - H.quotient x*H.den x

theorem controlled (x : X) :
    H.amp x/8 ≤ H.residual x ∧ H.residual x + H.amp x/16 ≤ H.den x ∧
    H.quotient x = coeff p H.i x + H.estimate x ∧
    H.exactValue x ≤ H.estimate x ∧ H.estimate x ≤ H.exactValue x+1 ∧
    correct (H.u x) (H.s x) (H.estimate x) = H.exactValue x ∧
    (∀ k : ℕ, H.u x ≤ k*(H.s x:ℝ) → H.estimate x ≤ k) := by
  have hj : 0 < H.j := Nat.lt_of_lt_of_le (by decide) H.low
  have hp := (p x).pos
  exact controlled_floor (by unfold amp mark; positivity) (H.positive x) (H.nn x) (H.bound x) (H.eq x)

def cold (x : X) := ((coeff p H.i x:ℝ)+1/4)*H.amp x

def useFirst (x : X) : Prop :=
  H.amp x/8 ≤ Control.residual (H.cold x) (H.den x) ∧
    Control.residual (H.cold x) (H.den x) ≤ 7*H.amp x/8

theorem first (k : ℕ) (hk : k ≤ 64) :
    Datum A (fun x => H.cold x+mark (p x).E k) := by
  have hl := H.low
  have hu := H.high
  refine (H.bank.mask H.i (8*H.j) (2*H.j+k) (by omega) (by omega) (by omega)).congr ?_
  intro x
  unfold cold amp coeff mark
  push_cast
  ring

theorem second (k : ℕ) (hk : k ≤ 64) :
    Datum A (fun x => H.cold x+H.amp x/2+mark (p x).E k) := by
  have hl := H.low
  have hu := H.high
  refine (H.bank.mask H.i (8*H.j) (6*H.j+k) (by omega) (by omega) (by omega)).congr ?_
  intro x
  unfold cold amp coeff mark
  push_cast
  ring

theorem test : Test A H.useFirst := by
  have hl := H.low
  have hu := H.high
  have h₁ : Datum A (fun x => H.amp x/8) :=
    (H.bank.plain H.j (by omega) (by omega)).congr (fun x => by unfold amp mark; push_cast; ring)
  have h₂ : Datum A (fun x => 7*H.amp x/8) :=
    (H.bank.plain (7*H.j) (by omega) (by omega)).congr
      (fun x => by unfold amp mark; push_cast; ring)
  have hc : Datum A H.cold := (H.first 0 (by decide)).congr fun _ => by simp [mark]
  have hr := hc.mod H.divisor
  exact (h₁.le hr).and (hr.le h₂)


theorem sample : Sample A p H.dividend H.den H.quotient := by
  have h (k : ℕ) (hk : k ≤ 64) : Datum A (fun x => H.dividend x+mark (p x).E k) := by
    classical
    refine (H.test.choose (H.first k hk) (H.second k hk)).congr ?_
    intro x
    have he : H.dividend x = if H.useFirst x then H.cold x else H.cold x+H.amp x/2 := by
      unfold dividend pick chooseDividend useFirst cold den
      split <;> simp_all
    rw [he]
    split <;> rfl
  refine ⟨H.bank,(h 0 (by decide)).congr (fun _ => by simp [mark]),h 64 (by decide),H.divisor,
    ?_,?_⟩
  · intro x
    change 512*(p x).E ≤ H.residual x
    refine le_trans ?_ (H.controlled x).1
    have hj : (512:ℝ) ≤ H.j := by exact_mod_cast H.low
    unfold amp mark
    push_cast
    linarith [mul_le_mul_of_nonneg_right hj (p x).pos.le]
  · intro x
    change H.residual x + 256*(p x).E ≤ H.den x
    refine le_trans (add_le_add_right ?_ _) (H.controlled x).2.1
    have hj : (512:ℝ) ≤ H.j := by exact_mod_cast H.low
    unfold amp mark
    push_cast
    linarith [mul_le_mul_of_nonneg_right hj (p x).pos.le]

theorem raw (hc : Offset A p c) (hq : ∀ x, H.quotient x = c x+m x)
    (hd : Datum A (fun x => H.den x+z x)) (hz : Here A p 16777216 z)
    (hs : Small p z) (ht : ∀ x, 2*((p x).B:ℝ)^16*|z x| ≤ (p x).E) :
    Here A p 32 (fun x => (m x:ℝ)*z x) := by
  refine H.sample.probe hc hq hd hz hs ?_
  intro x
  have hm : (H.estimate x:ℝ) ≤ H.u x+1 := by
    have hv : (H.exactValue x:ℝ) ≤ H.u x :=
      (Nat.floor_le (div_nonneg (H.nn x) (Nat.cast_nonneg _))).trans
        (div_le_self (H.nn x) (by exact_mod_cast H.positive x))
    exact le_trans (by exact_mod_cast (H.controlled x).2.2.2.2.1 :
      (H.estimate x:ℝ) ≤ (H.exactValue x:ℝ)+1) (by linarith)
  rw [abs_mul,Nat.abs_cast,(H.controlled x).2.2.1,Nat.cast_add]
  exact (mul_le_mul_of_nonneg_right (by linarith :
    (coeff p H.i x:ℝ)+H.estimate x ≤ coeff p H.i x+H.u x+2) (abs_nonneg _)).trans
      ((p x).deck.probe_bound (H.size x) (H.fits x) (ht x))

theorem integer {v : X → ℕ} (hu : ∀ x, H.u x = v x) (hs : ∀ x, H.s x = 1)
    (hd : Datum A (fun x => H.den x+z x)) (hz : Here A p 16777216 z)
    (h : Small p z) (ht : ∀ x, 2*((p x).B:ℝ)^16*|z x| ≤ (p x).E) :
    Here A p 32 (fun x => (v x:ℝ)*z x) := by
  refine H.raw (H.bank.offset H.i) ?_ hd hz h ht
  intro x
  obtain ⟨_,_,hq,h₁,_,_,h₂⟩ := H.controlled x
  have hv := h₂ (v x) (by simp [hu,hs])
  rw [exactValue,hu,hs] at h₁
  simp only [Nat.cast_one,div_one,Nat.floor_natCast] at h₁
  rw [hq,hv.antisymm h₁]


def excess (x : X) : Prop := H.u x < H.estimate x*(H.s x:ℝ)

theorem floor (j : Factor) (hj : ∀ x, coeff p j x = coeff p H.i x + 1)
    (he : Test A H.excess) (hd : Datum A (fun x => H.den x+z x))
    (hz : Here A p 16777216 z) (h : Small p z)
    (ht : ∀ x, 2*((p x).B:ℝ)^16*|z x| ≤ (p x).E) :
    Here A p 32 (fun x => (H.exactValue x:ℝ)*z x) := by
  classical
  have ho := (H.bank.offset j).select (H.bank.offset H.i) he
  refine H.raw ho ?_ hd hz h ht
  intro x
  obtain ⟨_,_,hq,h₁,h₂,hc,_⟩ := H.controlled x
  by_cases hx : H.excess x
  · rw [ite_eq_left hx,hj]
    unfold excess at hx
    rw [correct,ite_eq_left hx] at hc
    have hn : H.estimate x ≠ 0 := by
      intro hz
      rw [hz,Nat.cast_zero,zero_mul] at hx
      exact (H.nn x).not_gt hx
    omega
  · rw [ite_eq_right hx]
    unfold excess at hx
    rw [correct,ite_eq_right hx] at hc
    rw [hq,hc]

end Probe

end ShortGCD.Deterministic.Words
