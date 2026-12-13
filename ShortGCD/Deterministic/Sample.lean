module

public import ShortGCD.Deterministic.Transfer

@[expose] public section

/-! # Sampling the reader positions

All choices for near-boundary remainders are made by comparisons.
The same comparisons also determine how to undo the shift after
the reciprocal calculation. Exact boundary values are included.
-/

noncomputable section

namespace ShortGCD.Deterministic.Words.Relay

open FixedRegister.Pulses FixedRegister.Pulses.Reader

variable (r : Relay) (j : Fin 128)

def t := (r.c:ℝ)/r.Z
def atPlace := place r.P.B r.t j.val
def q := sample r.P.B r.t j.val
def low := frac (r.atPlace j) < 1/4
def upper := 3/4 < frac (r.atPlace j)
def shift := r.low j ∨ r.upper j
def interior := window (r.atPlace j)
def observed := r.interior j*r.Z
def L := 1024*r.H
def V := r.interior j*r.L

theorem nonneg : 0 ≤ r.t := div_nonneg (by positivity) r.Z_pos.le
theorem place_pos : 0 ≤ r.atPlace j := place_nonneg _ r.nonneg _
theorem interior_bounds : 1/4 ≤ r.interior j ∧ r.interior j ≤ 3/4 := inner (r.place_pos j)
theorem inside : 0 < r.interior j := window_pos (r.place_pos j)
theorem L_pos : 0 < r.L := mul_pos (by norm_num) r.H_pos
theorem V_pos : 0 < r.V j := mul_pos (r.inside j) r.L_pos

theorem q_bounds : r.P.B ≤ r.q j ∧ r.q j ≤ 5*r.P.B := sample_bounds _ r.nonneg _

theorem q_size : |(r.q j:ℝ)| ≤ (r.P.B:ℝ)^2 := by
  rw [Nat.abs_cast]
  exact_mod_cast (r.q_bounds j).2.trans
    ((Nat.mul_le_mul_right _ (show 5 ≤ r.P.B by have := r.P.big; omega)).trans (sq _).ge)

theorem Z_data : Datum input Z := by
  refine (plain 1).congr ?_
  intro r
  rw [Nat.cast_mul]
  rfl

theorem four : 4 ∣ r.P.J := by
  have hv : 4 ∣ r.P.B := dvd_trans (by decide : 4 ∣ 2^128) r.P.bits
  exact hv.trans (dvd_pow_self _ (by decide))

theorem quarter {x : ℕ} (h : 4 ∣ x) : ((x/4:ℕ):ℝ) = (x:ℝ)/4 := by
  rw [eq_div_iff (by norm_num)]
  exact_mod_cast Nat.div_mul_cancel h

theorem Z_low : Datum input (fun r => r.Z/4) := by
  refine (plain 3).congr ?_
  intro r
  rw [Nat.cast_mul]
  change ((r.P.J/4:ℕ):ℝ)*r.w = (r.P.J:ℝ)*r.w/4
  rw [quarter r.four]
  ring

theorem Z_high : Datum input (fun r => 3*r.Z/4) := by
  refine (plain 4).congr ?_
  intro r
  rw [Nat.cast_mul]
  change ((3*r.P.J/4:ℕ):ℝ)*r.w = 3*((r.P.J:ℝ)*r.w)/4
  rw [quarter (dvd_mul_of_dvd_right r.four _),Nat.cast_mul]
  push_cast
  ring

theorem at_Z : r.atPlace j*r.Z = (r.P.B:ℝ)^j.val*r.c := by
  unfold atPlace place t
  rw [mul_assoc,div_mul_cancel₀ _ r.Z_pos.ne']

theorem get_Z : Datum input (fun r => r.atPlace j*r.Z) := by
  refine ((timesC false j).bare power (by decide)).congr ?_
  intro r
  rw [r.at_Z]
  change ((r.P.B^j.val*r.c:ℕ):ℝ) = _
  push_cast
  rfl

theorem residue_Z : Datum input (fun r => frac (r.atPlace j)*r.Z) := by
  refine (get_Z j).rem Z_data (fun r => ⌊r.atPlace j⌋₊) ?_ ?_ ?_
  · intro r
    rw [frac,sub_mul]
  · exact fun r => mul_nonneg (frac_bounds (r.place_pos j)).1 r.Z_pos.le
  · exact fun r => mul_lt_of_lt_one_left r.Z_pos (frac_bounds (r.place_pos j)).2

theorem get_low : Test input (fun r => r.low j) := by
  refine ((residue_Z j).lt Z_low).congr ?_
  intro r
  rw [show r.Z/4 = 1/4*r.Z by ring,mul_lt_mul_iff_left₀ r.Z_pos]
  rfl

theorem get_high : Test input (fun r => r.upper j) := by
  refine (Z_high.lt (residue_Z j)).congr ?_
  intro r
  rw [show 3*r.Z/4 = 3/4*r.Z by ring,mul_lt_mul_iff_left₀ r.Z_pos]
  rfl

theorem get_shift : Test input (fun r => r.shift j) := (get_low j).or (get_high j)

open scoped Classical in
theorem cases_interior : r.interior j = if r.low j then frac (r.atPlace j)+1/2
    else if r.upper j then frac (r.atPlace j)-1/2 else frac (r.atPlace j) := by
  unfold interior window low upper
  split_ifs <;> rfl

open scoped Classical in
theorem windowed (U δ : Relay → ℝ)
    (hU : Datum input U) (hp : ∀ r, 0 < U r) (hd : ∀ r, 0 ≤ δ r) (hs : ∀ r, δ r ≤ U r/8)
    (a : Datum input (fun r => r.atPlace j*U r+δ r))
    (b : Datum input (fun r => r.atPlace j*U r+(U r/2+δ r))) :
    Datum input (fun r => r.interior j*U r+δ r) := by
  refine Datum.rem ((get_shift j).choose b a) hU
    (fun r => if r.upper j then ⌊r.atPlace j⌋₊+1 else ⌊r.atPlace j⌋₊) ?_ ?_ ?_
  · intro r
    by_cases ht : r.upper j
    · have hl : ¬r.low j := by unfold low upper at *; linarith
      have he : r.shift j := Or.inr ht
      rw [ite_eq_left he,ite_eq_left ht,cases_interior,ite_eq_right hl,ite_eq_left ht,frac]
      push_cast
      ring
    · rw [ite_eq_right ht,cases_interior]
      by_cases hl : r.low j
      · rw [ite_eq_left (show r.shift j from Or.inl hl),ite_eq_left hl,frac]
        ring
      · rw [ite_eq_right (show ¬r.shift j from not_or.mpr ⟨hl,ht⟩),ite_eq_right hl,ite_eq_right ht,frac]
        ring
  · exact fun r => add_nonneg (mul_pos (r.inside j) (hp r)).le (hd r)
  · intro r
    linarith [mul_le_mul_of_nonneg_right (r.interior_bounds j).2 (hp r).le,hp r,hs r]

theorem get_observed : Datum input (fun r => r.observed j) := by
  have h := windowed j Z (fun _ => 0) Z_data Z_pos (fun _ => le_rfl)
    (fun r => by have := r.Z_pos; positivity)
    ((get_Z j).congr (fun _ => (add_zero _).symm))
    ((unscaled_term j 2).congr (fun r => by
      rw [r.at_Z,add_zero]
      change _ + ((r.P.J/2:ℕ):ℝ)*r.w = _ + (r.P.J:ℝ)*r.w/2
      have he : ((r.P.J/2:ℕ):ℝ) = (r.P.J:ℝ)/2 := by
        rw [eq_div_iff (by norm_num)]
        exact_mod_cast Nat.div_mul_cancel (show 2 ∣ r.P.J from dvd_trans (by decide) r.four)
      rw [he]
      ring))
  exact h.congr fun r => add_zero _


theorem at_L : r.atPlace j*r.L = (Forms.coeff r.P.B r.P.index j.val:ℝ)*r.c := by
  rw [L,r.high,Forms.coeff]
  push_cast
  rw [mul_assoc (1024*(Forms.freq r.P.index:ℝ)) _ (r.c:ℝ),← r.at_Z j]
  ring

theorem plain_option (i : Fin 9) : Datum input (fun r => (r.P.option i:ℝ)*r.H) :=
  (mixed i 0).congr fun r => by rw [r.delta_zero,add_zero]

theorem L_data : Datum input L := by
  refine (plain_option 4).congr ?_
  intro r
  change (↑(1024:ℕ):ℝ)*r.H = 1024*r.H
  norm_num

theorem V_add (i : Fin 5) (hd : ∀ r : Relay, r.deltaAt i ≤ r.H) :
    Datum input (fun r => r.V j+r.deltaAt i) := by
  refine windowed j L (fun r => r.deltaAt i) L_data L_pos
    (fun r => by unfold deltaAt; positivity)
    (fun r => by unfold L; linarith [r.H_pos,hd r]) ?_ ?_
  · refine (sample_term j 0 i).congr ?_
    intro r
    rw [r.at_L]
    change _ + ((↑(0:ℕ):ℝ)*r.H+_) = _
    simp
  · refine (sample_term j 3 i).congr ?_
    intro r
    rw [r.at_L]
    change _ + ((↑(512:ℕ):ℝ)*r.H+_) = _+(1024*r.H/2+_)
    push_cast
    ring

theorem V_data : Datum input (fun r => r.V j) :=
  (V_add j 0 (fun r => by rw [r.delta_zero]; exact r.H_pos.le)).congr
    (fun r => by rw [r.delta_zero,add_zero])



/-! ## Taking a quotient sample with an observable choice of dividend -/

open scoped Classical

def firstBeam := (r.P.B:ℝ)*r.L
def enough := 64*r.H ≤ residue r.firstBeam (r.V j)
def tuned := if r.enough j then r.firstBeam else r.firstBeam+128*r.H

theorem beam_floor : ⌊r.firstBeam/r.V j⌋₊ = r.q j := by
  rw [firstBeam,V,mul_div_mul_right _ _ r.L_pos.ne']
  rfl

theorem plain_beam : Datum input firstBeam := by
  refine (plain_option 5).congr ?_
  intro r
  change ((1024*r.P.B:ℕ):ℝ)*r.H = (r.P.B:ℝ)*(1024*r.H)
  push_cast
  ring

theorem beam_test : Test input (fun r => r.enough j) := by
  have h : Datum input (fun r => 64*r.H) := by
    refine (plain_option 2).congr ?_
    intro r
    change (↑(64:ℕ):ℝ)*r.H = _
    norm_num
  exact h.le (plain_beam.mod (V_data j))

theorem get_tuned : Datum input (fun r => r.tuned j) := by
  have h : Datum input (fun r => r.firstBeam+128*r.H) := by
    refine (plain_option 7).congr ?_
    intro r
    change ((1024*r.P.B+128:ℕ):ℝ)*r.H = (r.P.B:ℝ)*(1024*r.H)+128*r.H
    push_cast
    ring
  exact (beam_test j).choose plain_beam h

theorem get_reduced : Datum input (fun r => r.tuned j-r.H) := by
  have hp (r : Relay) : 1 ≤ 1024*r.P.B := Nat.mul_pos (by decide) r.P.bpos
  have h₀ : Datum input (fun r => r.firstBeam-r.H) := by
    refine (plain_option 6).congr ?_
    intro r
    change ((1024*r.P.B-1:ℕ):ℝ)*r.H = (r.P.B:ℝ)*(1024*r.H)-r.H
    rw [Nat.cast_sub (hp r)]
    push_cast
    ring
  have h₁ : Datum input (fun r => r.firstBeam+128*r.H-r.H) := by
    refine (plain_option 8).congr ?_
    intro r
    change ((1024*r.P.B+127:ℕ):ℝ)*r.H = (r.P.B:ℝ)*(1024*r.H)+128*r.H-r.H
    push_cast
    ring
  exact ((beam_test j).choose h₀ h₁).congr fun r => by unfold tuned; split <;> rfl

theorem tuned_bounds :
    64*r.H ≤ r.tuned j-r.q j*r.V j ∧ r.tuned j-r.q j*r.V j < r.V j := by
  have h := residue_bounds (r.V_pos j) (show 0 ≤ r.firstBeam from
    mul_nonneg (Nat.cast_nonneg _) r.L_pos.le)
  have hv : 256*r.H ≤ r.V j := by
    have h₁ := mul_le_mul_of_nonneg_right (r.interior_bounds j).1 r.L_pos.le
    change 256*r.H ≤ r.interior j*(1024*r.H)
    unfold L at h₁
    linarith
  unfold tuned
  split
  · rename_i ht
    rw [enough,residue,r.beam_floor] at ht
    rw [residue,r.beam_floor] at h
    exact ⟨ht,h.2⟩
  · rename_i ht
    rw [enough,residue,r.beam_floor] at ht
    rw [residue,r.beam_floor] at h
    constructor <;> linarith [r.H_pos]

theorem unit_pos (v : Bool) : 0 < r.unitAt v := (r.reader.site 0).unit_pos v

theorem unit_le (v : Bool) : r.unitAt v ≤ r.H :=
  ((le_abs_self _).trans ((r.reader.site 0).deck.unit_size
    ((r.reader.site 0).lane_eq v)).1).trans (E_le _)

theorem sample_le (v : Bool) : (r.q j:ℝ)*r.unitAt v ≤ r.H :=
  ((le_abs_self _).trans ((r.reader.site 0).deck.word_size
    ((r.reader.site 0).lane_eq v) (r.q_size j))).trans (E_le _)

theorem get_displaced (v : Bool) :
    Datum input (fun r => r.V j+r.unitAt v) :=
  (V_add j (offset v) (fun r => (r.delta_unit v).le.trans (r.unit_le v))).congr
    (fun r => by rw [r.delta_unit])

theorem get_sample (v : Bool) :
    Datum input (fun r => r.H+(r.q j:ℝ)*r.unitAt v) := by
  have hnn (r : Relay) : 0 ≤ (r.q j:ℝ)*r.unitAt v :=
    mul_nonneg (Nat.cast_nonneg _) (r.unit_pos v).le
  have h₀ : Datum input (fun r => r.tuned j-r.q j*r.V j) :=
    (get_tuned j).rem (V_data j) (fun r => r.q j) (fun _ => rfl)
      (fun r => by linarith [r.H_pos,r.tuned_bounds j]) (fun r => (r.tuned_bounds j).2)
  have h₁ : Datum input (fun r => r.tuned j-r.H-r.q j*(r.V j+r.unitAt v)) :=
    (get_reduced j).rem (get_displaced j v) (fun r => r.q j) (fun _ => rfl)
      (fun r => by linarith [r.H_pos,r.tuned_bounds j,r.sample_le j v])
      (fun r => by linarith [r.H_pos,r.tuned_bounds j,hnn r,r.unit_pos v])
  exact h₀.diff h₁ (fun r => by ring)
    (fun r => add_nonneg r.H_pos.le (hnn r))
    (fun r => by linarith [r.H_pos,r.tuned_bounds j,r.sample_le j v])

theorem capture : N input reader 0 (fun r => r.q j) :=
  ⟨fun r => r.q_size j,fun v => get_sample j v⟩

end ShortGCD.Deterministic.Words.Relay
