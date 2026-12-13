module

public import ShortGCD.Deterministic.Array

@[expose] public section

/-! # Division on two different scales

The same routine processes a normalized pair in the main stage and
a sampled quotient in the reader. The proof uses all the quotients
of the successive prefixes. Registers hold only the residual, two
products with the current quotient and a marker for the final step.
-/

noncomputable section

namespace ShortGCD.Deterministic.Words

open FixedRegister.Pulses

/-- The quotient times `a` will be required as a raw signal, the
quotient times `c` as a word. Two extra raw signals are retained. -/
structure Division (b : Bool) where
  s : Stage
  x : ℝ
  y : ℝ
  h : ℕ
  m : ℝ
  a : ℝ
  c : ℝ
  u : ℝ
  v : ℝ
  valid : Grid.Quot s.P.D (x/divisorScale id b s) (y/divisorScale id b s)
  mark : 0 < m
  target : (s.P.D:ℝ)^h*m ≤ (s.P.B:ℝ)^2
  raw : 2*(s.P.B:ℝ)^16*|a| ≤ s.Z
  word : |c| ≤ (s.P.B:ℝ)^2
  racc : 2*(s.P.B:ℝ)^16*|(⌊(s.P.D:ℝ)^h*y/x⌋₊:ℝ)*a| ≤ s.Z
  wacc : |(⌊(s.P.D:ℝ)^h*y/x⌋₊:ℝ)*c| ≤ (s.P.B:ℝ)^2
  first : |u| ≤ s.Z
  second : |v| ≤ s.Z
  time : 16*(h+1) ≤ s.ticks

namespace Division

variable {b : Bool} (d : Division b) {i j : ℕ}

def scaleAt (j : ℕ) := (d.s.P.D:ℝ)^j
def Q (j : ℕ) := ⌊d.scaleAt j*d.y/d.x⌋₊
def remAt (j : ℕ) := residue (d.scaleAt j*d.y) d.x
def marker (j : ℕ) := d.scaleAt j*d.m
def nextDividend (j : ℕ) := d.s.P.D*d.remAt j
def after (j : ℕ) := d.s.advance (16*(j+1))

theorem base_pos : (0:ℝ) < divisorScale id b d.s := (scale_bounds (p:=id) b d.s).1
theorem base_le : divisorScale id b d.s ≤ (d.s.P.B:ℝ) := (scale_bounds (p:=id) b d.s).2
theorem xpos : 0 < d.x := (digit_bounds d.base_pos d.base_le d.valid).1
theorem ypos : 0 ≤ d.y := (digit_bounds d.base_pos d.base_le d.valid).2.1
theorem xmax : d.x ≤ d.s.P.D*divisorScale id b d.s := (div_le_iff₀ d.base_pos).mp d.valid.2.1

theorem xbound : |d.x| ≤ (d.s.P.B:ℝ)^2 := by
  rw [abs_of_pos d.xpos]
  have ht := (digit_bounds d.base_pos d.base_le d.valid).2.2.2
  exact (le_mul_of_one_le_left d.xpos.le (by linarith [sq_nonneg (d.s.P.D:ℝ)])).trans ht

theorem ybound : |d.y| ≤ (d.s.P.B:ℝ)^2 := by
  rw [abs_of_nonneg d.ypos,sq]
  exact ((div_le_iff₀ d.base_pos).mp d.valid.2.2.2).trans
    (mul_le_mul (d.s.P.pow_le _ (by decide)) d.base_le d.base_pos.le (by positivity))

theorem scale_pos (j : ℕ) : 0 < d.scaleAt j := pow_pos d.s.P.real_pos _

theorem scale_mono (h : i ≤ j) : d.scaleAt i ≤ d.scaleAt j :=
  pow_le_pow_right₀ d.s.P.realD.le h

theorem Q_mono (h : i ≤ j) : d.Q i ≤ d.Q j :=
  Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (d.scale_mono h) d.ypos) d.xpos.le)

theorem marker_size (h : j ≤ d.h) : |d.marker j| ≤ (d.s.P.B:ℝ)^2 := by
  rw [marker,abs_of_pos (mul_pos (d.scale_pos j) d.mark)]
  exact (mul_le_mul_of_nonneg_right (d.scale_mono h) d.mark.le).trans d.target

theorem final_iff : d.marker j = d.marker d.h ↔ j = d.h := by
  unfold marker scaleAt
  rw [mul_left_inj' d.mark.ne']
  exact (pow_right_strictMono₀ d.s.P.realD).injective.eq_iff

theorem residual (j : ℕ) : 0 ≤ d.remAt j ∧ d.remAt j < d.x :=
  residue_bounds d.xpos (mul_nonneg (d.scale_pos j).le d.ypos)

theorem rem_size (j : ℕ) : |d.remAt j| ≤ (d.s.P.B:ℝ)^2 := by
  rw [abs_of_nonneg (d.residual j).1]
  exact (d.residual j).2.le.trans (abs_le.mp d.xbound).2

theorem next_valid (j : ℕ) :
    Grid.Quot d.s.P.D (d.x/divisorScale id b d.s) (d.nextDividend j/divisorScale id b d.s) := by
  refine ⟨d.valid.1,d.valid.2.1,div_nonneg
    (mul_nonneg d.s.P.real_pos.le (d.residual j).1) d.base_pos.le,?_⟩
  rw [div_le_iff₀ d.base_pos,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((d.residual j).2.le.trans d.xmax) d.s.P.real_pos.le

theorem next_size (j : ℕ) : |d.nextDividend j| ≤ (d.s.P.B:ℝ)^2 := by
  rw [nextDividend,abs_of_nonneg (mul_nonneg d.s.P.real_pos.le (d.residual j).1),sq]
  exact ((div_le_iff₀ d.base_pos).mp (d.next_valid j).2.2.2).trans
    (mul_le_mul (d.s.P.pow_le _ (by decide)) d.base_le d.base_pos.le (by positivity))

theorem remainder_step (j : ℕ) :
    residue (d.nextDividend j) d.x =
      d.scaleAt (j+1)*d.y - ↑(d.s.P.D*d.Q j + ⌊d.nextDividend j/d.x⌋₊)*d.x := by
  rw [residue,show d.nextDividend j =
      d.s.P.D*(d.scaleAt j*d.y - d.Q j*d.x) from rfl]
  push_cast
  rw [show d.scaleAt (j+1) = d.s.P.D*d.scaleAt j from pow_succ' ..]
  ring

theorem advance (j : ℕ) :
    d.s.P.D*d.Q j + ⌊d.nextDividend j/d.x⌋₊ = d.Q (j+1) ∧
    residue (d.nextDividend j) d.x = d.remAt (j+1) := by
  have hr := residue_bounds d.xpos (mul_nonneg d.s.P.real_pos.le (d.residual j).1)
  exact ⟨(quotient_eq _ d.xpos (mul_nonneg (d.scale_pos _).le d.ypos)
    (d.remainder_step j) hr.1 hr.2).symm,
    (residue_eq _ (d.remainder_step j) hr.1 hr.2).symm⟩

theorem abs_prod_mono {u v : ℕ} (a : ℝ) (h : u ≤ v) : |(u:ℝ)*a| ≤ |(v:ℝ)*a| := by
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (abs_nonneg _)

theorem raw_size {u : ℕ} (h : u ≤ d.Q d.h) : 2*(d.s.P.B:ℝ)^16*|(u:ℝ)*d.a| ≤ d.s.Z :=
  (mul_le_mul_of_nonneg_left (abs_prod_mono _ h) (by positivity)).trans d.racc

theorem word_size {u : ℕ} (h : u ≤ d.Q d.h) : |(u:ℝ)*d.c| ≤ (d.s.P.B:ℝ)^2 :=
  (abs_prod_mono _ h).trans d.wacc


abbrev Step (b : Bool) := Position (@Division.h b)
abbrev More (b : Bool) := Position.Active (@Division.h b)

def input (b : Bool) : Encoding (Division b) :=
  tray Division.s ![Division.a,Division.u,Division.v]
    ![Division.x,Division.y,Division.c,fun d => d.marker 0,fun d => d.marker d.h]

def stage (z : Step b) := z.x.after z.j

def track (b : Bool) : Encoding (Step b) :=
  tray stage ![fun z => z.x.a,fun z => z.x.u,fun z => z.x.v,fun z => z.x.Q z.j*z.x.a]
    ![fun z => z.x.x,fun z => z.x.remAt z.j,fun z => z.x.c,fun z => z.x.marker z.j,
      fun z => z.x.marker z.x.h,fun z => z.x.Q z.j*z.x.c]

def output (b : Bool) := (track b).pull (Position.last Division.h)

variable {X : Type} {A : Encoding X} {l : X → Division b} {p : X → Stage} {z : X → Step b}

theorem in_maps (hs : Shelf A (fun x => (l x).s) 0)
    (ha : R A (fun x => (l x).s) 0 (fun x => (l x).a))
    (hu : R A (fun x => (l x).s) 0 (fun x => (l x).u))
    (hv : R A (fun x => (l x).s) 0 (fun x => (l x).v))
    (hx : W A (fun x => (l x).s) 0 (fun x => (l x).x))
    (hy : W A (fun x => (l x).s) 0 (fun x => (l x).y))
    (hc : W A (fun x => (l x).s) 0 (fun x => (l x).c))
    (hm : W A (fun x => (l x).s) 0 (fun x => (l x).m))
    (ht : W A (fun x => (l x).s) 0 (fun x => (l x).marker (l x).h)) :
    Maps A (input b) l := by
  refine tray_maps hs ?_ ?_
  · intro i
    fin_cases i
    · exact ha
    · exact hu
    · exact hv
  · intro j
    fin_cases j
    · exact hx
    · exact hy
    · exact hc
    · exact hm.congr fun x => (show (l x).marker 0 = (l x).m by simp [marker,scaleAt]).symm
    · exact ht



def pre (z : Step b) := z.x.s.advance (16*z.j)
theorem tick (z : Step b) : (pre z).advance 16 = stage z := by
  unfold pre stage after
  rw [Stage.advance_add,Nat.mul_succ]

theorem left (z : Step b) : 16 ≤ (pre z).ticks := by
  change 16 ≤ z.x.s.ticks - 16*z.j
  have := z.le
  have := z.x.time
  omega

theorem key {g : X → ℝ} {k : X → ℕ} (hs : Shelf A (fun x => pre (z x)) 0)
    (hx : W A (fun x => pre (z x)) 0 (fun x => (z x).x.x))
    (hg : W A (fun x => pre (z x)) 1 g)
    (hb : ∀ x, Grid.Quot (z x).x.s.P.D ((z x).x.x/divisorScale id b (z x).x.s)
      (g x/divisorScale id b (z x).x.s))
    (ha : R A (fun x => pre (z x)) 0 (fun x => (z x).x.a))
    (hc : W A (fun x => pre (z x)) 0 (fun x => (z x).x.c))
    (hr : R A (fun x => pre (z x)) 0 (fun x => (k x:ℝ)*(z x).x.a))
    (hw : W A (fun x => pre (z x)) 0 (fun x => (k x:ℝ)*(z x).x.c))
    (hk : ∀ x, (z x).x.s.P.D*k x + ⌊g x/(z x).x.x⌋₊ = (z x).x.Q (z x).j)
    (he : ∀ x, residue (g x) (z x).x.x = (z x).x.remAt (z x).j)
    (hm : W A (fun x => pre (z x)) 1 (fun x => (z x).x.marker (z x).j))
    (ht : W A (fun x => pre (z x)) 0 (fun x => (z x).x.marker (z x).x.h))
    (hu : R A (fun x => pre (z x)) 0 (fun x => (z x).x.u))
    (hv : R A (fun x => pre (z x)) 0 (fun x => (z x).x.v)) :
    Maps A (track b) z := by
  let p := fun x => pre (z x)
  have H : Power A p 16 := ⟨hs,fun x => left (z x)⟩
  let q := fun x => ⌊g x/(z x).x.x⌋₊
  have hem (x : X) := tick (z x)
  have hnorm : ∀ x, Grid.Quot (p x).P.D (scaled p b (fun t => (z t).x.x) x) (scaled p b g x) := hb
  have hq : N A p 10 q := (hx.delay H 1 (by decide) (by decide)).quotient hg H
    (by decide) b hnorm
  have hy := (hx.delay H 1 (by decide) (by decide)).residual hg H (by decide) b hnorm
  have hhigh (x : X) : (p x).P.D*k x ≤ (z x).x.Q (z x).x.h :=
    (Nat.le_add_right _ _).trans ((hk x).le.trans ((z x).x.Q_mono (z x).le))
  have hlow (x : X) : q x ≤ (z x).x.Q (z x).x.h :=
    (Nat.le_add_left _ _).trans ((hk x).le.trans ((z x).x.Q_mono (z x).le))
  have hprev (x : X) : k x ≤ (z x).x.Q (z x).x.h :=
    (Nat.le_mul_of_pos_left _ (p x).P.d_positive).trans (hhigh x)
  have h₁ := (H.radix 0 (by decide)).timesR hr H (by decide)
    (fun x => (z x).x.raw_size (hprev x)) (fun x => by
      rw [← mul_assoc,← Nat.cast_mul]
      exact raw_fits ((z x).x.raw_size (hhigh x)))
  have h₂ := hq.timesR (ha.delay H 10 (by decide) (by decide)) H (by decide)
    (fun x => (z x).x.raw) (fun x => raw_fits ((z x).x.raw_size (hlow x)))
  have h₃ := (H.radix 0 (by decide)).timesW hw H (by decide) (fun x => by
    rw [← mul_assoc,← Nat.cast_mul]
    exact (z x).x.word_size (hhigh x))
  have h₄ := hq.timesW (hc.delay H 10 (by decide) (by decide)) H (by decide)
    (fun x => (z x).x.word_size (hlow x))
  have hadd (x : X) (w : ℝ) :
      (p x).P.D*((k x:ℝ)*w)+(q x:ℝ)*w = (z x).x.Q (z x).j*w := by
    rw [← mul_assoc,← add_mul,← Nat.cast_mul,← Nat.cast_add]
    exact congrArg (fun n : ℕ => (n:ℝ)*w) (hk x)
  have h₅ := (h₁.delay H 11 (by decide) (by decide)).plus h₂ H (by decide)
    (fun x => by rw [hadd]; exact raw_fits ((z x).x.raw_size ((z x).x.Q_mono (z x).le)))
  have h₆ := (h₃.delay H 11 (by decide) (by decide)).plus h₄ H (by decide)
    (fun x => by rw [hadd]; exact (z x).x.word_size ((z x).x.Q_mono (z x).le))
  refine tray_maps ((H.atTime 16 le_rfl).change hem) ?_ ?_
  · intro i
    fin_cases i
    · exact (ha.delay H 16 (by decide) le_rfl).change hem
    · exact (hu.delay H 16 (by decide) le_rfl).change hem
    · exact (hv.delay H 16 (by decide) le_rfl).change hem
    · exact ((h₅.delay H 16 (by decide) le_rfl).change hem).congr fun x => hadd x _
  · intro i
    fin_cases i
    · exact (hx.delay H 16 (by decide) le_rfl).change hem
    · exact ((hy.delay H 16 (by decide) le_rfl).change hem).congr he
    · exact (hc.delay H 16 (by decide) le_rfl).change hem
    · exact (hm.delay H 16 (by decide) le_rfl).change hem
    · exact (ht.delay H 16 (by decide) le_rfl).change hem
    · exact ((h₆.delay H 16 (by decide) le_rfl).change hem).congr fun x => hadd x _


theorem begin_step (b : Bool) :
    Maps (input b) (track b) (Position.start Division.h) := by
  have e := Maps.id (input b)
  have H := tray_power e 16 (fun d => by
    change 16 ≤ d.s.ticks
    have := d.time
    omega)
  refine key (k:=fun _ => 0) (g:=Division.y) H.toShelf
    (tray_word e 0 (fun d => d.xbound))
    ((tray_word e 1 (fun d => d.ybound)).delay H 1 (by decide) (by decide))
    (fun d => d.valid) (tray_raw e 0 (fun d => raw_fits d.raw))
    (tray_word e 2 (fun d => d.word)) ?_ ?_ ?_ ?_
    ((tray_word e 3 (fun d => d.marker_size (Nat.zero_le _))).delay H 1 (by decide) (by decide))
    (tray_word e 4 (fun d => d.marker_size le_rfl))
    (tray_raw e 1 (fun d => d.first)) (tray_raw e 2 (fun d => d.second))
  · exact (H.zero 0 (by decide)).congr fun d => by simp
  · exact (Word.zero H 0 (by decide)).congr fun d => by simp
  · intro d
    simp [Position.start,Q,scaleAt]
  · intro d
    simp [Position.start,remAt,scaleAt]

theorem guard (b : Bool) : Test (track b) Position.stop := by
  have e := Maps.id (track b)
  have a := tray_word e 3 (fun z => z.x.marker_size z.le)
  have b' := tray_word e 4 (fun z => z.x.marker_size le_rfl)
  exact (a.eq b').congr (fun z => z.x.final_iff)

theorem continue_step (b : Bool) :
    Maps ((track b).restrict (fun s => ¬Position.stop s)) (track b) Position.next := by
  have e : Maps ((track b).restrict (fun s => ¬Position.stop s)) (track b) Subtype.val :=
    Maps.pull _ _
  have H := tray_power e 16 (fun z => left (Position.next z))
  have hr := tray_word e 1 (fun z => z.val.x.rem_size z.val.j)
  have hm := tray_word e 3 (fun z => z.val.x.marker_size z.val.le)
  have hd := H.radix 0 (by decide)
  have ha := hd.timesW hr H (by decide) (fun z => z.val.x.next_size z.val.j)
  have he (z : More b) : (z.val.x.s.P.D:ℝ)*z.val.x.marker z.val.j =
      z.val.x.marker (z.val.j+1) := by
    unfold marker scaleAt
    rw [pow_succ',mul_assoc]
  have ht := hd.timesW hm H (by decide) (fun z => by
    change |(z.val.x.s.P.D:ℝ)*z.val.x.marker z.val.j| ≤ (z.val.x.s.P.B:ℝ)^2
    rw [he]
    exact z.val.x.marker_size (Position.lt z))
  exact key (k:=fun z => z.val.x.Q z.val.j) (g:=fun z => z.val.x.nextDividend z.val.j)
    H.toShelf (tray_word e 0 (fun z => z.val.x.xbound)) ha
    (fun z => z.val.x.next_valid z.val.j) (tray_raw e 0 (fun z => raw_fits z.val.x.raw))
    (tray_word e 2 (fun z => z.val.x.word))
    (tray_raw e 3 (fun z => raw_fits (z.val.x.raw_size (z.val.x.Q_mono z.val.le))))
    (tray_word e 5 (fun z => z.val.x.word_size (z.val.x.Q_mono z.val.le)))
    (fun z => (z.val.x.advance z.val.j).1) (fun z => (z.val.x.advance z.val.j).2)
    (ht.congr he) (tray_word e 4 (fun z => z.val.x.marker_size le_rfl))
    (tray_raw e 1 (fun z => z.val.x.first)) (tray_raw e 2 (fun z => z.val.x.second))

/-- One initial digit and one loop transition per extra digit.
The test uses only the two word registers containing the markers. -/
theorem compute (b : Bool) : Computed (input b) Division.h (output b) :=
  Computed.loop (track b) (begin_step b) (guard b) (continue_step b) (Maps.id _)

theorem calculate (h : Maps A (input b) l) :
    Computed A (fun x => (l x).h) ((output b).pull l) :=
  ((compute b).pull l).before h

def final (d : Division b) := d.after d.h

theorem at_last (h : Maps A (output b) l) :
    Maps A (track b) (fun x => Position.last Division.h (l x)) := h

theorem out_shelf (h : Maps A (output b) l) : Shelf A (fun x => (l x).final) 0 := by
  have e := tray_shelf (at_last h)
  exact e

theorem out_a (h : Maps A (output b) l) : R A (fun x => (l x).final) 0 (fun x => (l x).a) := by
  have e := tray_raw (at_last h) 0
    (fun x => raw_fits (l x).raw)
  exact e

theorem out_u (h : Maps A (output b) l) : R A (fun x => (l x).final) 0 (fun x => (l x).u) := by
  have e := tray_raw (at_last h) 1
    (fun x => (l x).first)
  exact e

theorem out_v (h : Maps A (output b) l) : R A (fun x => (l x).final) 0 (fun x => (l x).v) := by
  have e := tray_raw (at_last h) 2
    (fun x => (l x).second)
  exact e

theorem out_raw (h : Maps A (output b) l) :
    R A (fun x => (l x).final) 0 (fun x => (l x).Q (l x).h*(l x).a) := by
  have e := tray_raw (at_last h) 3
    (fun x => raw_fits ((l x).raw_size le_rfl))
  exact e

theorem out_divisor (h : Maps A (output b) l) :
    W A (fun x => (l x).final) 0 (fun x => (l x).x) := by
  have e := tray_word (at_last h) 0
    (fun x => (l x).xbound)
  exact e

theorem out_residue (h : Maps A (output b) l) :
    W A (fun x => (l x).final) 0 (fun x => (l x).remAt (l x).h) := by
  have e := tray_word (at_last h) 1
    (fun x => (l x).rem_size (l x).h)
  exact e

theorem out_word (h : Maps A (output b) l) :
    W A (fun x => (l x).final) 0 (fun x => (l x).Q (l x).h*(l x).c) := by
  have e := tray_word (at_last h) 5
    (fun x => (l x).word_size le_rfl)
  exact e

end Division
end ShortGCD.Deterministic.Words
