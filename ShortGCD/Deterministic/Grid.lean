module

public import ShortGCD.Deterministic.Process
public import ShortGCD.WordMachine
public import ShortGCD.ProbeControl

@[expose] public section

/-! # Uniform access to a moving arithmetic grid

An index in the clock store identifies the same formula for every
choice of parameters. The two entries for each index follow the
Fibonacci recurrence, so a fixed remainder circuit moves them through
any fixed number of ticks.
-/

noncomputable section

namespace ShortGCD.Deterministic.Words

open FixedRegister.Pulses FixedRegister.Pulses.Clock Finset

/-- `ticks` counts whole layers still available. Each consumes 64
positions of the underlying Fibonacci sequence. The final index is
`offset + 1`, allowing any positive endpoint. -/
structure Site where
  M : Device
  A : Archive
  cfg : Config M A
  ticks : ℕ
  offset : ℕ

namespace Site

abbrev B (s : Site) := s.M.B
abbrev Z (s : Site) := s.M.Z
def idx (s : Site) := s.offset+1+64*s.ticks
def E (s : Site) := level s.Z (s.idx+1)
def J (s : Site) := level s.Z s.idx
def lane (s : Site) (b : Bool) := if b then s.E else s.J
def step (s : Site) (n : ℕ) : Site := {s with ticks := s.ticks-n}

@[simp] theorem step_zero (s : Site) : s.step 0 = s := by simp [step]
@[simp] theorem step_add (s : Site) (i j : ℕ) : (s.step i).step j = s.step (i+j) := by
  simp [step,Nat.sub_sub]

theorem index (s : Site) (h : 1 ≤ s.ticks) : (s.step 1).idx + 64 = s.idx := by
  unfold idx step
  dsimp
  omega

theorem lane_eq (s : Site) (b : Bool) : s.lane b = s.E ∨ s.lane b = s.J := by
  cases b <;> simp [lane]

theorem deck (s : Site) :
    Deck s.M s.A (memory s.M s.A s.idx ∅) s.E s.J (factors s.A s.B) :=
  s.cfg.equipped

theorem jump (s : Site) (h : 1 ≤ s.ticks) :
    Jump s.M s.A (memory s.M s.A s.idx ∅) (memory s.M s.A (s.step 1).idx ∅)
      s.E s.J (s.step 1).E (s.step 1).J (factors s.A s.B) := by
  have h₀ := s.cfg.jump (i:=(s.step 1).idx) (U:=∅) (V:=∅)
  rw [s.index h] at h₀
  exact h₀

theorem pos (s : Site) : 0 < s.E := s.deck.clean.pos
theorem bpos (s : Site) : 0 < s.B := s.cfg.sized.pos
theorem unit_pos (s : Site) (b : Bool) : 0 < unit s.B (s.lane b) :=
  FixedRegister.Pulses.unit_pos s.bpos (s.deck.lane (s.lane_eq b)).1

end Site

abbrev Factor := Fin 12
abbrev Mask := Factor × Fin 67108865 × Fin 67108864
abbrev Label := Bool ⊕ Mask
abbrev TrackId := Option Label

/-- The two neighbors of a factor occupy distinct named positions. -/
def factor (A : Archive) (B : ℕ) : Factor → ℕ :=
  ![0,B,B^8,B^15,B^15+1,B^16,B^16+1,Nat.fib 63,Nat.fib 64,Nat.fib 65,A.r,A.r+1]

def label (A : Archive) (B : ℕ) : Label → ℕ
  | .inl false => A.T*65536
  | .inl true => A.seed B*65536
  | .inr (i,a,b) => (factor A B i*a.val+(b.val+1))*A.den

theorem factor_mem (A : Archive) (B : ℕ) (i : Factor) : factor A B i ∈ factors A B := by
  unfold Factor at i
  fin_cases i <;> simp [factor,factors,held_eq,regular]

theorem label_mem (A : Archive) (B : ℕ) (i : Label) : label A B i ∈ labels A B := by
  rcases i with (_|_)|⟨i,a,b⟩
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (mem_insert_self ..)
  · exact mask_mem (factor_mem _ _ _) (by omega) (by omega) (by omega)

def track (s : Site) : TrackId → ℕ → ℝ
  | none => blend s.Z
  | some i => line s.Z s.A.den (label s.A s.B i)

theorem is_track (s : Site) (i : TrackId) : Track (track s i) := by
  cases i with
  | none => exact blend_track s.cfg.pos
  | some i => exact line_track s.cfg.pos s.cfg.stores.den_pos (s.cfg.label_size (label_mem _ _ i)).1

def clock (s : Site) (i : TrackId) (b : Bool) := track s i (s.idx + b.toNat)

variable {X Y : Type} {A : Encoding X} {p : X → Site} {q : Y → X}

abbrev drop (p : X → Site) (n : ℕ) := fun x => (p x).step n

def Bank (A : Encoding X) (p : X → Site) : Prop :=
  ∀ i b, Datum A (fun x => clock (p x) i b)

def clockStore (p : X → Site) : Encoding X :=
  .mkPair (fun j : TrackId × Bool => fun x => clock (p x) j.1 j.2) (J:=Empty) Empty.elim

theorem Bank.input (p : X → Site) : Bank (clockStore p) p :=
  fun i b => Read.get (k:=Kind.data) (clockStore p) (i,b)

theorem Bank.maps {p : Y → Site} {f : X → Y}
    (h : Bank A (fun x => p (f x))) : Maps A (clockStore p) f :=
  Maps.tuple (fun ⟨i,b⟩ => h i b) (fun j => j.elim)

theorem Bank.comp {B : Encoding Y} (h : Bank A p) (f : Maps B A q) :
    Bank B (fun x => p (q x)) := fun i b => (h i b).comp f

theorem Bank.pull (h : Bank A p) (q : Y → X) : Bank (A.pull q) (fun x => p (q x)) :=
  h.comp (.pull A q)


private theorem jump_track (u : X → ℕ → ℝ) (hu : ∀ x, Track (u x)) (j : X → ℕ)
    (hj : ∀ x, 0 < j x) (n : ℕ)
    (h : ∀ b : Bool, Datum A (fun x => u x (j x+n+b.toNat))) :
    ∀ b : Bool, Datum A (fun x => u x (j x+b.toNat)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    intro b
    cases b with
    | true => exact h false
    | false =>
      apply (h true).diff (h false)
      · intro x
        change u x (j x+n) = u x (j x+n+2) - u x (j x+n+1)
        rw [(hu x).step,add_sub_cancel_right]
      · exact fun x => ((hu x).pos _).le
      · intro x
        change u x (j x+n) < u x (j x+n+1)
        have h := hj x
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j x+n ≠ 0)
        rw [hk,(hu x).step k]
        exact lt_add_of_pos_left _ ((hu x).pos _)

theorem Bank.advance (h : Bank A p) (n : ℕ) (hl : ∀ x, n ≤ (p x).ticks) :
    Bank A (drop p n) := by
  intro i
  have ht (x : X) : track ((p x).step n) i = track (p x) i := by cases i <;> rfl
  have hi (x : X) : ((p x).step n).idx+64*n = (p x).idx := by
    simp only [Site.idx,Site.step]
    have := hl x
    omega
  intro b
  unfold clock drop
  simp only [ht]
  refine jump_track (fun x => track (p x) i) (fun x => is_track _ _)
    (fun x => ((p x).step n).idx) (fun _ => by unfold Site.idx; omega) (64*n) ?_ b
  intro c
  simp only [hi]
  exact h i c

theorem Bank.mask (h : Bank A p) (i : Factor) (a b : ℕ)
    (ha : a ≤ 67108864) (hb : 0 < b) (hb' : b ≤ 67108864) :
    Datum A (fun x => mark (p x).E (factor (p x).A (p x).B i*a+b)) := by
  let j : Mask := (i,⟨a,by omega⟩,⟨b-1,by omega⟩)
  apply (h (some (.inr j)) true).congr
  intro x
  have hd := (p x).cfg.stores.den_pos
  simp only [clock,track,label,j,Bool.toNat_true,line,Site.E,mark,
    Nat.sub_add_cancel hb,Nat.cast_mul]
  field_simp

theorem Bank.plain (h : Bank A p) (b : ℕ) (hb : 0 < b) (hb' : b ≤ 67108864) :
    Datum A (fun x => mark (p x).E b) := by
  refine (h.mask 0 0 b (by decide) hb hb').congr ?_
  intro x
  rw [Nat.mul_zero,Nat.zero_add]

theorem Bank.mixed (h : Bank A p) (hl : ∀ x, 1 ≤ (p x).ticks) :
    Datum A (fun x => mark (p x).E 2 - base (drop p 1 x).E) := by
  apply (h none true).congr
  intro x
  simp only [clock,track,Bool.toNat_true,blend,Site.E,drop,level]
  rw [show (p x).idx+1+448 = ((p x).step 1).idx+1+512 by have := (p x).index (hl x); omega]
  rfl

theorem Bank.special (h : Bank A p) (b : Bool) :
    Datum A (fun x => ((if b then (p x).A.seed (p x).B else (p x).A.T : ℕ):ℝ) *
       (p x).A.spacing (p x).E) := by
  apply (h (some (.inl b)) true).congr
  intro x
  cases b <;> simp [clock,track,label,line,Archive.spacing,mark,Site.E] <;> ring


/-! ## Moving a displacement -/

variable {f g : X → ℝ} {a b : ℕ}

def Small (p : X → Site) (f : X → ℝ) : Prop := ∀ x, |f x| ≤ (p x).E

def Here (A : Encoding X) (p : X → Site) (a : ℕ) (f : X → ℝ) :=
  Datum A (fun x => mark (p x).E a + f x)

theorem Here.move (h : Here A p a f) (b : ℕ) (bank : Bank A p) (hs : Small p f)
    (ha : a ≤ 16777216) (hb : 2 ≤ b) (h₃ : 3*b ≤ a) : Here A p b f := by
  refine Datum.diff h (bank.plain (a-b) (by omega) (by omega)) ?_ ?_ ?_ <;> intro x
  · unfold mark
    rw [Nat.cast_sub (by omega)]
    ring
  all_goals
    have hp := (p x).pos
    obtain ⟨hl,hu⟩ := abs_le.mp (hs x)
    have h₁ := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ b by exact_mod_cast hb) hp.le
    have h₂ := mul_le_mul_of_nonneg_right (show (3:ℝ)*b ≤ a by exact_mod_cast h₃) hp.le
    unfold mark
  · linarith
  · rw [Nat.cast_sub (by omega)]
    linarith

theorem Here.flip (h : Here A p a f) (b : ℕ) (bank : Bank A p) (hs : Small p f)
    (ha : a ≤ 16777216) (hb : 2 ≤ b) (h₃ : 3*b ≤ a) :
    Here A p b (fun x => - f x) := by
  refine (bank.plain (a+b) (by omega) (by omega)).diff h ?_ ?_ ?_ <;> intro x
  · unfold mark
    rw [Nat.cast_add]
    ring
  all_goals
    have hp := (p x).pos
    obtain ⟨hl,hu⟩ := abs_le.mp (hs x)
    have h₁ := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ b by exact_mod_cast hb) hp.le
    have h₂ := mul_le_mul_of_nonneg_right (show (3:ℝ)*b ≤ a by exact_mod_cast h₃) hp.le
    unfold mark
    linarith

abbrev mult (p : X → Site) (i : Factor) (f : X → ℝ) (x : X) :=
  (factor (p x).A (p x).B i:ℝ)*f x

theorem Here.amplify (h : Here A p (2*b) f) (i : Factor) (bank : Bank A p)
    (hb : 3 ≤ b) (hb' : b ≤ 1048576) (hs : Small p f) (ht : Small p (mult p i f)) :
    Here A p b (fun x => - mult p i f x) := by
  refine (bank.mask i (2*b) b (by omega) (by omega) (by omega)).rem h
    (fun x => factor (p x).A (p x).B i) ?_ ?_ ?_ <;> intro x
  · unfold mark mult
    push_cast
    ring
  all_goals
    have hp := (p x).pos
    have h₁ := mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ b by exact_mod_cast hb) hp.le
    obtain ⟨hl,hu⟩ := abs_le.mp (hs x)
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp (ht x)
    unfold mark
    push_cast
    linarith

theorem Here.add (hf : Here A p 16777216 f) (hg : Here A p 16777216 g)
    (bank : Bank A p) (hs : Small p f) (ht : Small p g) :
    Here A p 32 (fun x => f x+g x) := by
  have h₁ := hf.move 96 bank hs le_rfl (by decide) (by decide)
  have h₂ := hg.flip 64 bank ht le_rfl (by decide) (by decide)
  refine Datum.diff h₁ h₂ ?_ ?_ ?_ <;> intro x <;>
    have hp := (p x).pos <;> have hx := abs_le.mp (hs x) <;> have hy := abs_le.mp (ht x) <;>
    norm_num [mark] <;> linarith

theorem Here.sub (hf : Here A p 16777216 f) (hg : Here A p 16777216 g)
    (bank : Bank A p) (hs : Small p f) (ht : Small p g) :
    Here A p 32 (fun x => f x-g x) := by
  have h₁ := hf.move 96 bank hs le_rfl (by decide) (by decide)
  have h₂ := hg.move 64 bank ht le_rfl (by decide) (by decide)
  refine Datum.diff h₁ h₂ ?_ ?_ ?_ <;> intro x <;>
    have hp := (p x).pos <;> have hx := abs_le.mp (hs x) <;> have hy := abs_le.mp (ht x) <;>
    norm_num [mark] <;> linarith


theorem Here.times (hf : Here A p 16777216 f) (i : Factor) (bank : Bank A p)
    (hs : Small p f) (ht : Small p (mult p i f)) : Here A p 32 (mult p i f) := by
  have h := hf.flip 64 bank hs le_rfl (by decide) (by decide)
  have h₁ : Small p (fun x => -f x) := fun x => by rw [abs_neg]; exact hs x
  have h₂ : Small p (mult p i (fun x => -f x)) := fun x => by
    unfold mult
    rw [mul_neg,abs_neg]
    exact ht x
  have h₃ := h.amplify (b:=32) i bank (by decide) (by decide) h₁ h₂
  simpa only [mult,mul_neg,neg_neg] using h₃

theorem Here.take (hf : Here A p 16777216 f) (bank : Bank A p) (hs : Small p f)
    (hp : ∀ x, 0 ≤ f x) : Datum A f := by
  refine Datum.diff hf (bank.plain 16777216 (by decide) (by decide)) (by simp) hp ?_
  intro x
  have he := (p x).pos
  norm_num [mark]
  linarith [le_abs_self (f x),hs x]

theorem Here.amps (hf : Here A p 32 f) (hg : Here A p 32 g) (i j : Factor)
    (bank : Bank A p) (hs : Small p f) (ht : Small p g)
    (hi : ∀ x, 8*|mult p i f x| ≤ (p x).E) (hj : ∀ x, 8*|mult p j g x| ≤ (p x).E) :
    Here A p 2 (fun x => mult p j g x - mult p i f x) := by
  have h₁ := (hf.move 10 bank hs (by decide) (by decide) (by decide)).amplify (b:=5)
    i bank (by decide) (by decide) hs (fun x => by linarith [hi x,(p x).pos])
  have h₂ := (hg.move 6 bank ht (by decide) (by decide) (by decide)).amplify (b:=3)
    j bank (by decide) (by decide) ht (fun x => by linarith [hj x,(p x).pos])
  refine Datum.diff h₁ h₂ ?_ ?_ ?_ <;> intro x
  · norm_num [mark]; ring
  all_goals
    have h₃ := abs_le.mp (show |mult p i f x| ≤ (p x).E/8 by linarith [hi x])
    have h₄ := abs_le.mp (show |mult p j g x| ≤ (p x).E/8 by linarith [hj x])
    norm_num [mark]
    linarith [(p x).pos]

theorem Here.shift (hf : Here A p 2 f) (bank : Bank A p) (hl : ∀ x, 1 ≤ (p x).ticks)
    (hs : Small (drop p 1) f) : Here A (drop p 1) 16777216 f := by
  refine Datum.diff hf (bank.mixed hl) ?_ ?_ ?_ <;> intro x
  · unfold base; ring
  all_goals
    have hx := abs_le.mp (hs x)
    have hp := (drop p 1 x).pos
    have hj : 256*base (drop p 1 x).E ≤ (p x).E := ((p x).jump (hl x)).shrink
    norm_num [base,mark] at hj ⊢
    linarith

theorem Here.congr (hf : Here A p a f) (he : ∀ x, f x = g x) : Here A p a g :=
  (funext he : f = g) ▸ hf

theorem Here.lt (hf : Here A p a f) (hg : Here A p a g) : Test A (fun x => f x < g x) :=
  (Datum.lt hf hg).congr fun _ => add_lt_add_iff_left _

theorem Here.le (hf : Here A p a f) (hg : Here A p a g) : Test A (fun x => f x ≤ g x) :=
  (Datum.le hf hg).congr fun _ => add_le_add_iff_left _

end ShortGCD.Deterministic.Words
