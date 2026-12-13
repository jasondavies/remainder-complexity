module

public import ShortGCD.Deterministic.Signals
public import ShortGCD.Deterministic.Probe

@[expose] public section

/-! # Multiplication, integer part and table access

Each operation below advances the same clock by one tick. At a floor
operation the probe offset is chosen using a word comparison at the
current tick, so both output scales use the same correction.
-/

noncomputable section

namespace ShortGCD.Deterministic.Words

open FixedRegister.Pulses

variable {X : Type} {A : Encoding X} {p : X → Site}
  {f g z : X → ℝ} {n : X → ℕ}

def scale (s : Site) (b : Bool) : ℕ := if b then s.B else 1
def offset (b : Bool) : Factor := if b then 3 else 5
def nextOffset (b : Bool) : Factor := if b then 4 else 6

lemma next_offset (b : Bool) (x : X) :
    coeff p (nextOffset b) x = coeff p (offset b) x + 1 := by cases b <;> rfl

lemma scale_pos (s : Site) (b : Bool) : 0 < scale s b := by
  unfold scale
  split
  · exact s.bpos
  · decide

lemma scale_eq (s : Site) (b : Bool) :
    factor s.A s.B (offset b)*scale s b = s.B^16 := by
  cases b
  · exact Nat.mul_one _
  · exact (pow_succ s.B 15).symm

def gap (p : X → Site) (f : X → ℝ) := mult p 2 (delta p true f)

lemma Word.gap_small (h : Word A p f) : Small p (gap p f) := by
  intro x
  change |((p x).B^8:ℕ)*delta p true f x| ≤ (p x).E
  rw [abs_mul,Nat.abs_cast,Nat.cast_pow]
  exact (p x).deck.amp_size ((p x).lane_eq true) (h.fits x)
    (pow_le_pow_right₀ (p x).deck.one_le (by decide : 8 ≤ 20))

lemma Word.negative (h : Word A p f) (L : Layer A p) (a : ℕ)
    (ha : 3 ≤ a) (ha' : a ≤ 1048576) : Here A p a (fun x => -gap p f x) :=
  ((h.here true).move (2*a) L.bank (h.small true) le_rfl (by omega) (by omega)).amplify 2
    L.bank ha ha' (h.small true) h.gap_small

def Word.probe (h : Word A p f) (L : Layer A p) (hf : ∀ x, 0 ≤ f x) (b : Bool) :
    Probe A p where
  i := offset b
  j := 8192
  u := f
  s := fun x => scale (p x) b
  gap := gap p f
  low := by decide
  high := by decide
  bank := L.bank
  divisor := h.negative L 65536 (by decide) (by decide)
  positive := fun x => scale_pos _ _
  nn := hf
  bound := by
    intro x
    have he : (coeff p (offset b) x:ℝ)*scale (p x) b = ((p x).B:ℝ)^16 :=
      by exact_mod_cast scale_eq (p x) b
    rw [he]
    exact (p x).deck.div_small (abs_le.mp (h.fits x)).2 (hf x)
  eq := by
    intro x
    have he : (coeff p (offset b) x:ℝ)*scale (p x) b = ((p x).B:ℝ)^16 :=
      by exact_mod_cast scale_eq (p x) b
    rw [he]
    change ((p x).B:ℝ)^16*(((p x).B^8:ℕ)*(f x * unit (p x).B (p x).E)) =
      f x * mark (p x).E 65536
    have hp := (p x).deck.pos
    rw [Nat.cast_pow]
    unfold unit
    field_simp
  size := by
    intro x
    exact_mod_cast (Nat.le_mul_of_pos_right _ (scale_pos (p x) b)).trans (scale_eq _ b).le
  fits := fun x => (abs_le.mp (h.fits x)).2

lemma Word.shifted (h : Word A p f) (L : Layer A p) (hf : ∀ x, 0 ≤ f x) (b : Bool)
    (hz : Here A p 16777216 z) (hs : Small p z) :
    Datum A (fun x => (h.probe L hf b).den x+z x) := by
  have h₁ := h.negative L 196608 (by decide) (by decide)
  have h₂ := hz.flip 131072 L.bank hs le_rfl (by decide) (by decide)
  change Datum A (fun x => mark (p x).E 65536-gap p f x+z x)
  refine Datum.diff h₁ h₂ ?_ ?_ ?_ <;> intro x <;>
    norm_num [mark] <;> linarith [abs_le.mp (h.gap_small x),abs_le.mp (hs x),(p x).pos]

lemma Word.probe_size (h : Word A p f) (b : Bool) :
    ∀ x, 2*((p x).B:ℝ)^16*|delta p b f x| ≤ (p x).E :=
  fun x => (p x).deck.probe_size ((p x).lane_eq b) (h.fits x)

lemma Word.detect (h : Word A p f) (L : Layer A p) (hf : ∀ x, 0 ≤ f x) (b : Bool)
    (s : Word A p (fun x => scale (p x) b)) : Test A (h.probe L hf b).excess := by
  let H := h.probe L hf b
  have h₁ : Here A p 32 (fun x => (H.estimate x:ℝ)*delta p true (fun x => scale (p x) b) x) :=
    H.raw (L.bank.offset H.i) (fun x => (H.controlled x).2.2.1)
      (h.shifted L hf b (s.here true) (s.small true)) (s.here true) (s.small true)
      (s.probe_size true)
  have h₂ := (h.here true).move 32 L.bank (h.small true) le_rfl (by decide) (by decide)
  apply (h₂.lt h₁).congr
  intro x
  unfold delta
  rw [← mul_assoc]
  exact mul_lt_mul_iff_left₀ ((p x).unit_pos true)

theorem Word.floor (h : Word A p f) (L : Layer A p) (hf : ∀ x, 0 ≤ f x) (b : Bool)
    (s : Word A p (fun x => scale (p x) b)) :
    Word A (drop p 1) (fun x => (⌊f x/scale (p x) b⌋₊:ℕ)) := by
  refine word_send L.bank L.left ?_ ?_
  · intro v
    have h₁ := (h.probe L hf b).floor (nextOffset b) (next_offset b) (h.detect L hf b s)
      (h.shifted L hf b (L.one.here v) (L.one.small v)) (L.one.here v) (L.one.small v)
      (L.one.probe_size v)
    exact h₁.congr (fun x => by unfold delta; rw [one_mul]; rfl)
  · intro x
    rw [Nat.abs_cast]
    exact (Nat.floor_le (div_nonneg (hf x) (Nat.cast_nonneg _))).trans
      ((div_le_self (hf x) (by exact_mod_cast scale_pos (p x) b)).trans (abs_le.mp (h.fits x)).2)


theorem Word.multiply (h : Word A p (fun x => n x)) (L : Layer A p)
    (hz : Here A p 16777216 z) (hs : Small p z)
    (ht : ∀ x, 2*((p x).B:ℝ)^16*|z x| ≤ (p x).E) :
    Here A p 32 (fun x => (n x:ℝ)*z x) := by
  have hn : ∀ x, 0 ≤ (n x:ℝ) := fun _ => Nat.cast_nonneg _
  exact (h.probe L hn false).integer (fun _ => rfl) (fun _ => rfl)
    (h.shifted L hn false hz hs) hz hs ht

theorem Word.mul (h : Word A p (fun x => n x)) (hg : Word A p g) (L : Layer A p)
    (hs : ∀ x, |(n x:ℝ)*g x| ≤ ((p x).B:ℝ)^2) :
    Word A (drop p 1) (fun x => (n x:ℝ)*g x) := by
  refine word_send L.bank L.left (fun b => ?_) hs
  exact (h.multiply L (hg.here b) (hg.small b) (hg.probe_size b)).congr
    fun _ => (mul_assoc ..).symm

theorem Word.mulR (h : Word A p (fun x => n x)) (hg : Raw A p g) (L : Layer A p)
    (ht : ∀ x, 2*((p x).B:ℝ)^16*|g x| ≤ (p x).Z)
    (hs : ∀ x, |(n x:ℝ)*g x| ≤ (p x).Z) :
    Raw A (drop p 1) (fun x => (n x:ℝ)*g x) := by
  refine raw_send L.bank L.left (h.multiply L hg.here hg.small (fun x => (ht x).trans ?_)) hs
  linarith [(p x).deck.room,(p x).cfg.pos]


/-! ## Reading a common table at a variable address -/

def spacing (s : Site) := s.A.spacing s.E

lemma Word.modulus (h : Word A p (fun x => n x)) (L : Layer A p)
    (hn : ∀ x, n x < (p x).M.cap) :
    Datum A (fun x => ((p x).A.modulus (n x):ℝ)*spacing (p x)) := by
  have hb := L.bank.special true
  have hd := (h.here true).flip 131072 L.bank (h.small true) le_rfl (by decide) (by decide)
  refine hb.rem hd (fun x => (p x).A.factor (p x).B) ?_ ?_ ?_ <;> intro x
  · let s := p x
    have hden := s.cfg.stores.spacing_eq s.E
    have hv := s.cfg.stores.factor_unit s.cfg.sized s.E
    change (s.A.modulus (n x):ℝ)*s.A.spacing s.E = (s.A.seed s.B:ℝ)*s.A.spacing s.E -
      (s.A.factor s.B:ℝ)*(mark s.E 131072 + - ((n x:ℝ)*unit s.B s.E))
    unfold Archive.modulus Archive.seed
    push_cast
    rw [show mark s.E 131072 = 2*mark s.E 65536 by norm_num [mark]; ring,← hden]
    linear_combination -(n x:ℝ)*hv
  · exact mul_nonneg (Nat.cast_nonneg _) ((p x).cfg.stores.spacing_pos (p x).pos).le
  · have hp := (p x).cfg.stores.spacing_pos (p x).pos
    have hden := (p x).cfg.stores.spacing_eq (p x).E
    have hh : 64*(((p x).A.c:ℝ)+(p x).A.P*n x) ≤ (p x).A.den :=
      by exact_mod_cast (p x).cfg.stores.address (n x) (hn x)
    have ht := mul_le_mul_of_nonneg_right hh hp.le
    have hs := (abs_le.mp (h.small true x)).2
    unfold Archive.modulus spacing
    push_cast
    norm_num [mark] at hden ⊢
    linarith [(p x).pos]

def response (p : X → Site) (n : X → ℕ) (x : X) :=
  ((p x).M.table (n x):ℝ)*spacing (p x)

lemma Word.response (h : Word A p (fun x => n x)) (L : Layer A p)
    (hn : ∀ x, n x < (p x).M.cap) : Here A p 32768 (response p n) := by
  have he (x : X) : mark (p x).E 32768 + Words.response p n x =
      (((p x).A.T%(p x).A.modulus (n x):ℕ):ℝ)*spacing (p x) := by
    rw [(p x).cfg.stores.crt _ (hn x)]
    have hden := (p x).cfg.stores.spacing_eq (p x).E
    norm_num [mark,Archive.den,Words.response,spacing] at hden ⊢
    linarith
  have ht := L.bank.special false
  refine ht.rem (h.modulus L hn) (fun x => (p x).A.T/(p x).A.modulus (n x)) ?_ ?_ ?_ <;>
    intro x <;> rw [he]
  · have hh := congrArg (fun i : ℕ => (i:ℝ)) (Nat.mod_add_div (p x).A.T ((p x).A.modulus (n x)))
    push_cast at hh
    simp only [Bool.false_eq_true,ite_false,spacing]
    linear_combination (p x).A.spacing (p x).E*hh
  · exact mul_nonneg (Nat.cast_nonneg _) ((p x).cfg.stores.spacing_pos (p x).pos).le
  · exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.mod_lt _ (by
      unfold Archive.modulus; have := (p x).cfg.stores.den_pos; omega)))
      ((p x).cfg.stores.spacing_pos (p x).pos)


theorem Word.lookup (h : Word A p (fun x => n x)) (L : Layer A p)
    (hn : ∀ x, n x < (p x).M.cap)
    (hs : ∀ x, (p x).M.table (n x) ≤ (p x).B^2) :
    Word A (drop p 1) (fun x => (p x).M.table (n x)) := by
  have hsize (x : X) : |((p x).M.table (n x):ℝ)| ≤ ((p x).B:ℝ)^2 := by
    rw [Nat.abs_cast]
    exact_mod_cast hs x
  have hresp := h.response L hn
  have ht : Small p (Words.response p n) := fun x => (p x).deck.div_shift (hn x)
  let H : Probe A p := {
    i := 10
    j := 512
    u := fun x => (p x).M.table (n x)
    s := fun _ => 1
    gap := Words.response p n
    low := le_rfl
    high := by decide
    bank := L.bank
    divisor := hresp.flip 4096 L.bank ht (by decide) (by decide) (by decide)
    positive := fun _ => Nat.one_pos
    nn := fun _ => Nat.cast_nonneg _
    bound := by
      intro x
      rw [Nat.cast_one,mul_one]
      change 16*(_+2)^2 ≤ ((p x).A.r:ℝ)
      exact_mod_cast (p x).cfg.stores.small (n x) (hn x)
    eq := by
      intro x
      have hden := (p x).cfg.stores.spacing_eq (p x).E
      change ((p x).A.r:ℝ)*↑(1:ℕ) * (((p x).M.table (n x):ℝ)*(p x).A.spacing (p x).E) =
        _ * mark (p x).E 4096
      norm_num [mark,Archive.den] at hden ⊢
      linear_combination ((p x).M.table (n x):ℝ)/16 * hden
    size := by
      intro x
      have hd := (p x).cfg.sized.den_le
      unfold Archive.den at hd
      change ((p x).A.r:ℝ) ≤ _
      refine le_trans (b:=((p x).B:ℝ)) (by exact_mod_cast (show (p x).A.r ≤ (p x).B by
        change 16*(p x).A.r ≤ (p x).B at hd; omega)) ?_
      simpa using (p x).deck.scale_down 1 (by decide)
    fits := fun x => (abs_le.mp (hsize x)).2 }
  refine word_send L.bank L.left (fun b => ?_) hsize
  have hb := (L.one.here b).flip 6144 L.bank (L.one.small b) le_rfl (by decide) (by decide)
  have ha := hresp.flip 10240 L.bank ht (by decide) (by decide) (by decide)
  have he : Datum A (fun x => H.den x + delta p b (fun _ => 1) x) := by
    change Datum A (fun x => mark (p x).E 4096-Words.response p n x+delta p b (fun _ => 1) x)
    refine Datum.diff ha hb ?_ ?_ ?_ <;> intro x <;>
      norm_num [mark] <;> linarith [abs_le.mp (ht x),abs_le.mp (L.one.small b x),(p x).pos]
  exact (H.integer (v:=fun x => (p x).M.table (n x)) (fun _ => rfl) (fun _ => rfl)
    he (L.one.here b) (L.one.small b) (L.one.probe_size b)).congr
      (fun _ => by unfold delta; rw [one_mul])

end ShortGCD.Deterministic.Words
