module

public import ShortGCD.Deterministic.Sample

@[expose] public section

/-! # Recovering the digits of the reader

Dividing the square of the block radix by a quotient sample gives
an estimate with at most one unit of excess. The comparison resolving
that excess uses the actual remainder, including equality.
-/

noncomputable section

namespace ShortGCD.Deterministic.Words.Relay

open FixedRegister.Pulses FixedRegister.Pulses.Reader

variable (r : Relay) (j : Fin 128)

def estimate := ⌊(r.P.B:ℝ)^2/r.q j⌋₊
def correct := ⌊(r.P.B:ℝ)*r.interior j⌋₊
def actual := digit r.P.B r.t j.val
def tooHigh := r.observed j < ↑(r.P.B^127*(r.estimate j*r.w))

theorem near : r.correct j ≤ r.estimate j ∧ r.estimate j ≤ r.correct j+1 ∧ r.correct j ≤ r.P.B :=
  reciprocal_bounds r.P.bpos r.nonneg j.val

theorem estimate_size : r.estimate j ≤ r.P.B := by
  have hp : (0:ℝ) < r.q j := by exact_mod_cast r.P.bpos.trans_le (r.q_bounds j).1
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ hp,sq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (r.q_bounds j).1) (by positivity)

theorem estimate_pos : 1 ≤ r.estimate j := by
  apply le_trans _ (r.near j).1
  apply Nat.le_floor
  rw [Nat.cast_one]
  have hl : (4:ℝ) ≤ r.P.B := by exact_mod_cast (show 4 ≤ r.P.B by have := r.P.big; omega)
  nlinarith [r.interior_bounds j]

theorem over_iff : r.tooHigh j ↔ r.correct j < r.estimate j := by
  have hp : 0 < (r.P.B:ℝ)^127*r.w := mul_pos (pow_pos (by exact_mod_cast r.P.bpos) _) r.wpos
  unfold tooHigh observed correct
  rw [Nat.floor_lt (mul_nonneg (by positivity) (r.inside j).le),r.Z_eq]
  push_cast
  rw [show r.interior j*((r.P.B:ℝ)^128*r.w) =
      (r.P.B*r.interior j)*((r.P.B:ℝ)^127*r.w) by rw [show (128:ℕ) = 127+1 by decide,pow_succ]; ring,
    show (r.P.B:ℝ)^127*((r.estimate j:ℝ)*r.w) = (r.estimate j:ℝ)*((r.P.B:ℝ)^127*r.w) by ring]
  exact mul_lt_mul_iff_left₀ hp

open scoped Classical

theorem rectify :
    (if r.tooHigh j then ((r.estimate j-1:ℕ):ℝ) else (r.estimate j:ℝ)) = r.correct j := by
  rw [over_iff]
  have := r.near j
  split
  · exact_mod_cast (show r.estimate j-1 = r.correct j by omega)
  · exact_mod_cast (show r.estimate j = r.correct j by omega)

theorem digit_zero (hj : j.val = 0) : r.actual j = r.correct j := by
  change ⌊(r.P.B:ℝ)*frac (place r.P.B (window r.t) j.val)⌋₊ =
    ⌊(r.P.B:ℝ)*window (place r.P.B r.t j.val)⌋₊
  rw [hj]
  simp only [place,pow_zero,one_mul,frac,Nat.floor_eq_zero.mpr
    (show window r.t < 1 by linarith [inner r.nonneg]),Nat.cast_zero,sub_zero]

theorem digit_after (hj : 0 < j.val) :
    r.actual j = ⌊(r.P.B:ℝ)*frac (r.atPlace j)⌋₊ := by
  rw [actual,digit,no_carry r.P.even r.nonneg hj]
  rfl

theorem half_floor {x y : ℝ} (hy : 0 ≤ y) (he : x = y+1/2) :
    ⌊(r.P.B:ℝ)*x⌋₊ = ⌊(r.P.B:ℝ)*y⌋₊+r.P.B/2 := by
  have hb : ((r.P.B/2:ℕ):ℝ) = (r.P.B:ℝ)/2 := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast Nat.div_mul_cancel r.P.even
  rw [show (r.P.B:ℝ)*x = r.P.B*y+↑(r.P.B/2:ℕ) by rw [he,hb]; ring,
    Nat.floor_add_natCast (by positivity)]

theorem restore (hj : 0 < j.val) :
    (if r.low j then (r.correct j:ℝ)-↑(r.P.B/2:ℕ)
      else if r.upper j then (r.correct j:ℝ)+↑(r.P.B/2:ℕ)
      else (r.correct j:ℝ)) = (r.actual j:ℝ) := by
  rw [r.digit_after j hj,correct]
  by_cases hl : r.low j
  · rw [ite_eq_left hl,r.half_floor (frac_bounds (r.place_pos j)).1
      (by rw [r.cases_interior j,ite_eq_left hl]),Nat.cast_add,add_sub_cancel_right]
  · rw [ite_eq_right hl]
    by_cases hu : r.upper j
    · have he : frac (r.atPlace j) = r.interior j + 1/2 := by
        rw [r.cases_interior j,ite_eq_right hl,ite_eq_left hu]
        ring
      rw [ite_eq_left hu,r.half_floor (r.inside j).le he,Nat.cast_add]
    · rw [ite_eq_right hu,r.cases_interior j,ite_eq_right hl,ite_eq_right hu]

def length := 8*r.P.n

theorem room : 16*(r.length+1)+512 ≤ r.reader.ticks := by
  change 16*(8*r.P.n+1)+512 ≤ 2^30*r.P.n
  have := r.P.length
  omega

theorem full : (r.P.D:ℝ)^r.length = r.P.B := by
  change _ = ((r.P.D^(8*r.P.n):ℕ):ℝ)
  rw [Nat.cast_pow]
  rfl

theorem division_box : Grid.Quot r.P.D ((r.q j:ℝ)/r.P.B) ((r.P.B:ℝ)/r.P.B) := by
  have hp : (0:ℝ) < r.P.B := by exact_mod_cast r.P.bpos
  rw [div_self hp.ne']
  refine ⟨(one_le_div hp).mpr (by exact_mod_cast (r.q_bounds j).1),?_,
    zero_le_one,one_le_pow₀ r.P.realD.le⟩
  rw [div_le_iff₀ hp]
  exact_mod_cast (r.q_bounds j).2.trans
    (Nat.mul_le_mul_right _ (by have := r.P.radix; omega : 5 ≤ r.P.D))

def task : Division true where
  s := r.reader
  x := r.q j
  y := r.P.B
  h := r.length
  m := 1
  a := 0
  c := 1
  u := r.w
  v := r.star
  valid := r.division_box j
  mark := zero_lt_one
  target := by
    change (r.P.D:ℝ)^r.length*1 ≤ (r.P.B:ℝ)^2
    rw [r.full,mul_one]
    exact r.P.word_limit
  raw := by simpa using r.reader.pos.le
  word := by rw [abs_one]; exact r.P.word_one
  racc := by simpa using r.reader.pos.le
  wacc := by
    change |(⌊(r.P.D:ℝ)^r.length*r.P.B/r.q j⌋₊:ℝ)*1| ≤ (r.P.B:ℝ)^2
    rw [r.full,← sq,mul_one,Nat.abs_cast]
    change (r.estimate j:ℝ) ≤ _
    exact_mod_cast (r.estimate_size j).trans r.P.square
  first := reader_w.sized r
  second := reader_star.sized r
  time := (Nat.le_add_right _ _).trans r.room

theorem estimate_eq : (r.task j).Q r.length = r.estimate j := by
  change ⌊(r.P.D:ℝ)^r.length*r.P.B/r.q j⌋₊ = _
  rw [r.full,← sq]
  rfl

def later := r.reader.advance (16*(r.length+1))

theorem remaining : 512 ≤ r.later.ticks := by
  change 512 ≤ r.reader.ticks-16*(r.length+1)
  have := r.room
  omega


def output (j : Fin 128) := (Division.output true).pull (fun r : Relay => r.task j)
def gathered := input.pair (.vector output)

theorem ready : Maps input (Division.input true) (fun r => r.task j) := by
  have H : Power input reader 0 := ⟨renew true,fun _ => Nat.zero_le _⟩
  refine Division.in_maps H.toShelf (H.zero 0 le_rfl) reader_w reader_star
    (capture j) (H.big 0 le_rfl) (Word.one H 0 le_rfl) (Word.one H 0 le_rfl) ?_
  refine (H.big 0 le_rfl).congr ?_
  intro r
  change (r.P.B:ℝ) = (r.P.D:ℝ)^r.length*1
  rw [r.full,mul_one]

theorem decoded : Computed input length gathered :=
  ((Maps.id input).computed length).pair (.collect (fun j => Division.calculate (ready j)))

theorem track : Maps gathered (Division.output true) (fun r => r.task j) :=
  (Maps.component output j).comp (Maps.right input (.vector output))

theorem kept : Maps gathered input id := .left _ _

theorem service : Power gathered later 512 :=
  ⟨Division.out_shelf (track 0),remaining⟩

theorem w_after : Data gathered later 0 w := Division.out_u (track 0)
theorem star_after : Data gathered later 0 star := Division.out_v (track 0)

theorem get_estimate : N gathered later 0 (fun r => r.estimate j) := by
  refine (Division.out_word (track j)).congr ?_
  intro r
  change ((r.task j).Q r.length:ℝ)*1 = _
  rw [mul_one,r.estimate_eq]

theorem tiny_w : 2*(r.P.B:ℝ)^16*|(r.w:ℝ)| ≤ r.Z := by
  rw [Nat.abs_cast]
  change _ ≤ (r.P.J:ℝ)*r.w
  have hs : 2*r.P.B^16 ≤ r.P.J := (Nat.mul_le_mul_right _ r.P.twice).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right r.P.bpos (by decide))
  exact_mod_cast Nat.mul_le_mul_right _ hs

theorem compare_size : ((r.P.B^127*(r.estimate j*r.w):ℕ):ℝ) ≤ r.Z := by
  change _ ≤ (r.P.J:ℝ)*r.w
  rw [← Nat.mul_assoc]
  have hs : r.P.B^127*r.estimate j ≤ r.P.J :=
    (Nat.mul_le_mul_left _ (r.estimate_size j)).trans (pow_succ _ _).ge
  exact_mod_cast Nat.mul_le_mul_right _ hs

theorem get_over : Test gathered (fun r => r.tooHigh j) := by
  have h₁ := (get_estimate j).timesR w_after service (by decide) tiny_w (fun r => by
    rw [← Nat.cast_mul,Nat.abs_cast]
    exact (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _
      (pow_pos r.P.bpos 127))).trans (r.compare_size j))
  have h₂ : Data gathered later 1 (fun r => r.estimate j*r.w) :=
    h₁.asNat (fun _ => (Nat.cast_mul ..).symm)
  have h₃ := (h₂.powerB service 127 (by decide) (fun r => r.compare_size j)).bare service (by decide)
  exact Datum.lt ((get_observed j).comp kept) h₃

theorem get_correct : N gathered later 1 (fun r => r.correct j) := by
  have h := get_estimate j
  have hm := h.subN (service.digit 0 (by decide) 1 (by decide)) service (by decide)
    (fun r => r.estimate_pos j)
  exact (hm.choose (h.delay service 1 (by decide) (by decide)) (get_over j)).congr
    (fun r => r.rectify j)

theorem get_actual : N gathered later 2 (fun r => r.actual j) := by
  have h := get_correct j
  have ha := h.delay service 2 (by decide) (by decide)
  by_cases hj : j.val = 0
  · exact ha.congr fun r => congrArg Nat.cast (r.digit_zero j hj).symm
  have hs (r : Relay) : (r.correct j:ℝ)+↑(r.P.B/2:ℕ) ≤ (r.P.B:ℝ)^2 := by
    have h₁ := (r.near j).2.2
    have h₂ : 2*r.P.B ≤ r.P.B^2 := by rw [sq]; exact Nat.mul_le_mul_right _ r.P.twice
    exact_mod_cast (show r.correct j + r.P.B/2 ≤ r.P.B^2 by omega)
  have hp := h.plus (service.half 1 (by decide)) service (by decide) (fun r => by
    rw [abs_of_nonneg (by positivity)]; exact hs r)
  have hm := h.minus (service.half 1 (by decide)) service (by decide) (fun r => by
    apply (abs_sub _ _).trans
    rw [Nat.abs_cast,Nat.abs_cast]
    exact hs r)
  have hi := (get_high j).comp kept
  have hl := (get_low j).comp kept
  exact (hm.choose (hp.choose ha hi) hl).congr fun r => r.restore j (Nat.pos_of_ne_zero hj)


/-! ## Reassembling the remainder on the new center -/

def mantissa := part r.P.B r.t 128
def y := r.c % r.w

theorem y_small : r.y < r.w := Nat.mod_lt _ r.pos

theorem mantissa_size : r.mantissa < r.P.B^128 := by
  refine (Nat.floor_lt (place_nonneg _ (window_pos r.nonneg).le _)).mpr ?_
  rw [place,Nat.cast_pow]
  have hp : (0:ℝ) < r.P.B := by exact_mod_cast r.P.bpos
  exact mul_lt_of_lt_one_right (by positivity) (by linarith [inner r.nonneg])

theorem drop_digits {l : ℕ} (hl : l ≤ 128) :
    r.mantissa/r.P.B^l = part r.P.B r.t (128-l) := by
  unfold mantissa part place
  rw [← Nat.floor_div_natCast,Nat.cast_pow]
  have hp : (0:ℝ) < r.P.B := by exact_mod_cast r.P.bpos
  have he : (r.P.B:ℝ)^128 = (r.P.B:ℝ)^(128-l)*r.P.B^l := by
    rw [← pow_add,Nat.sub_add_cancel hl]
  rw [he,mul_right_comm,mul_div_cancel_right₀ _ (pow_pos hp _).ne']

theorem digit_lt (j : ℕ) : digit r.P.B r.t j < r.P.B := by
  have h := frac_bounds (place_nonneg r.P.B (window_pos r.nonneg).le j)
  exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) h.1)).mpr
    (mul_lt_of_lt_one_right (by exact_mod_cast r.P.bpos) h.2)

theorem slot_digit {l : ℕ} (hl : l < 128) :
    r.mantissa/r.P.B^l%r.P.B = r.actual ⟨127-l,by omega⟩ := by
  rw [r.drop_digits hl.le,show 128-l=127-l+1 by omega,recurrence _ r.nonneg,
    Nat.mul_add_mod,Nat.mod_eq_of_lt (r.digit_lt _)]
  rfl

def reading := r.later.advance 2

theorem readPower : Power gathered reading 300 := by
  refine ⟨(service.atTime 2 (by decide)).advanced,fun r => ?_⟩
  change 300 ≤ r.later.ticks - 2
  have := r.remaining
  omega

theorem multiply_back : Data gathered reading 256 (fun r => r.mantissa*r.w) := by
  refine horner (w_after.delay service 2 (by decide) (by decide)).advanced readPower 128
    (by decide) mantissa_size tiny_w ?_ ?_
  · intro r
    change _ ≤ r.Z
    rw [r.Z_eq,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast r.mantissa_size.le) r.wpos.le
  · intro l hl
    refine (get_actual ⟨127-l,by omega⟩).advanced.asNat ?_
    exact fun r => congrArg Nat.cast (r.slot_digit hl).symm

theorem place_end : place r.P.B r.t 128 = (r.c:ℝ)/r.w := by
  have hp : (0:ℝ) < r.P.B := by exact_mod_cast r.P.bpos
  rw [place,t,r.Z_eq,← mul_div_assoc]
  exact mul_div_mul_left _ _ (pow_pos hp 128).ne'

theorem shifted_remainder : r.observed 0 - (r.mantissa:ℝ)*r.w = r.y := by
  have he := no_carry r.P.even r.nonneg (show 0 < 128 by decide)
  rw [r.place_end] at he
  have hw := congrArg (fun a : ℝ => a*r.w) he
  have hy : frac ((r.c:ℝ)/r.w)*r.w = r.y := by
    rw [frac,sub_mul,div_mul_cancel₀ _ r.wpos.ne']
    exact residue_nat r.c r.w
  change frac (place r.P.B (window r.t) 128)*r.w = _ at hw
  rw [hy,frac,sub_mul] at hw
  change place r.P.B (window r.t) 128*r.w - r.mantissa*r.w = _ at hw
  have h₀ : r.observed 0 = place r.P.B (window r.t) 128*r.w := by
    rw [observed,interior,atPlace,r.Z_eq]
    simp only [place,Fin.val_zero,pow_zero,one_mul]
    ring
  rw [h₀,hw]

theorem central : r.Z/4 ≤ r.observed 0 := by
  linarith [mul_le_mul_of_nonneg_right (r.interior_bounds 0).1 r.Z_pos.le,
    show r.observed 0 = r.interior 0*r.Z from rfl]

theorem last_gap :
    (r.star:ℝ)+r.y < (r.mantissa:ℝ)*r.w-r.star := by
  have ht : (r.y:ℝ) < r.w := by exact_mod_cast r.y_small
  linarith [r.central,r.shifted_remainder,r.high_star,r.high_w,r.wpos]

theorem sub_fit : |((r.mantissa*r.w:ℕ):ℝ)-r.star| ≤ r.Z := by
  have h := r.last_gap
  rw [Nat.cast_mul,abs_of_nonneg (by linarith [r.star_pos,Nat.cast_nonneg (α:=ℝ) r.y])]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by
    rw [r.Z_eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast r.mantissa_size.le) r.wpos.le)

theorem next_y : Data gathered main 0 y := by
  have hs : Data gathered reading 256 star :=
    (star_after.delay service 2 (by decide) (by decide)).advanced.delay readPower 256
      (by decide) (by decide)
  have h₀ := multiply_back.minus hs readPower (by decide) sub_fit
  have hh := h₀.take (readPower.atTime 257 (by decide)).bank (fun r => by
    rw [Nat.cast_mul]
    linarith [r.last_gap,r.star_pos,Nat.cast_nonneg (α:=ℝ) r.y])
  refine ⟨fun r => ?_,Datum.diff ((get_observed 0).comp kept) hh ?_ ?_ ?_⟩
  · rw [Nat.abs_cast]
    exact r.P.within (by have := r.y_small; omega : r.y ≤ 2*r.w)
  · intro r
    change base (r.main.site 0).E+(r.y:ℝ) =
      r.observed 0-(((r.mantissa*r.w:ℕ):ℝ)-r.star)
    rw [r.star_value,Nat.cast_mul]
    linarith [r.shifted_remainder]
  · intro r
    change 0 ≤ base (r.main.site 0).E+(r.y:ℝ)
    rw [r.star_value]
    positivity
  · intro r
    change base (r.main.site 0).E+(r.y:ℝ) < ((r.mantissa*r.w:ℕ):ℝ)-r.star
    rw [r.star_value,Nat.cast_mul]
    exact r.last_gap

def next : Start := ⟨r.P,r.w,r.y,r.pos,r.y_small.le⟩

theorem reset : Maps gathered Start.input next := by
  refine tray_maps ((renew false).comp kept) ?_ (fun i => i.elim)
  intro i
  fin_cases i
  · exact main_w.comp kept
  · exact next_y

theorem return_main : Computed input (fun r => r.P.n) (Start.input.pull next) :=
  (decoded.after reset).scale 8 (fun _ => le_rfl)


end ShortGCD.Deterministic.Words.Relay
