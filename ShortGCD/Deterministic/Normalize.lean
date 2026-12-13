module

public import ShortGCD.Deterministic.Round

@[expose] public section

/-! # Normalization and division within a block

Multiplying a word until it reaches one determines the length of
the next long division. The loop is controlled by that comparison.
The normalization exponent is used only in the time proof.
-/

noncomputable section

namespace ShortGCD.Deterministic.Words

open FixedRegister.Pulses

structure Continue extends Round where
  again : ¬ toRound.stop

namespace Continue

variable (r : Continue) {i j : ℕ}

theorem large : r.x ≤ r.P.B^64*r.z := le_of_not_gt r.again

theorem positive : 0 < r.z := by
  by_contra! h
  have := r.large
  rw [Nat.eq_zero_of_le_zero h,mul_zero] at this
  exact r.xpos.not_ge this

theorem pz : 0 < r.Vz := mul_pos r.pos (by exact_mod_cast r.positive)

def factor (i : ℕ) := (r.P.D:ℝ)^i*r.Vz

theorem factor_pos (i : ℕ) : 0 < r.factor i := mul_pos (pow_pos r.P.real_pos _) r.pz

theorem factor_eq (j : ℕ) : r.factor j = (r.P.D:ℝ)^(r.e+j)/r.x*r.z := by
  unfold factor Round.Vz Round.a
  rw [pow_add]
  ring

theorem factor_bound : 1 ≤ r.factor (512*r.P.n-r.e) := by
  rw [r.factor_eq,Nat.add_sub_of_le r.el,div_mul_eq_mul_div,le_div_iff₀
    (show (0:ℝ) < r.x by exact_mod_cast r.xpos),one_mul]
  exact_mod_cast (show r.x ≤ r.P.D^(512*r.P.n)*r.z by
    have h := r.large
    unfold Specs.B at h
    rw [← pow_mul,show 8*r.P.n*64 = 512*r.P.n by omega] at h
    exact h)

theorem exists_factor : ∃ j, 1 ≤ r.factor j := ⟨_,r.factor_bound⟩

def h : ℕ := Nat.find r.exists_factor

theorem normalized : 1 ≤ r.factor r.h := Nat.find_spec r.exists_factor

theorem reached : r.h ≤ 512*r.P.n-r.e := Nat.find_min' r.exists_factor r.factor_bound

theorem gained : r.e+r.h ≤ 512*r.P.n := by have := r.el; have := r.reached; omega

theorem prior (hj : j < r.h) : r.factor j < 1 := lt_of_not_ge (Nat.find_min r.exists_factor hj)

theorem progress : 1 ≤ r.h := by
  by_contra! h
  have hn := r.normalized
  rw [show r.h = 0 by omega,factor,pow_zero,one_mul] at hn
  exact r.lower.not_ge hn

theorem factor_next (j : ℕ) : (r.P.D:ℝ)*r.factor j = r.factor (j+1) := by
  rw [factor,factor,pow_succ',mul_assoc]

theorem upper : r.factor r.h ≤ r.P.D := by
  have hp := r.progress
  have ht := mul_le_mul_of_nonneg_left (r.prior (show r.h-1 < r.h by omega)).le r.P.real_pos.le
  rwa [factor_next,Nat.sub_add_cancel hp,mul_one] at ht

theorem bounded (hj : j ≤ r.h) : |r.factor j| ≤ (r.P.B:ℝ)^2 := by
  rw [abs_of_pos (r.factor_pos _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r.P.realD.le hj) r.vzpos).trans
    (r.upper.trans r.P.word_radix)

theorem sufficient : 128+r.h+16*(r.h+1)+1+512+256*(512*r.P.n+1-(r.e+r.h)) ≤ r.ticks := by
  have := r.progress
  have := r.gained
  have := r.left
  omega

theorem after_normalize : 16*(r.h+1)+1 ≤ (r.nextSite.advance r.h).ticks := by
  change 16*(r.h+1)+1 ≤ r.ticks-128-r.h
  have := r.sufficient
  omega

def multiplier := (r.P.D:ℝ)^r.h*r.a

theorem mp : 0 < r.multiplier := mul_pos (pow_pos r.P.real_pos _) r.pos

theorem divisor : r.factor r.h = r.multiplier*r.z := (mul_assoc ..).symm
theorem dividend : (r.P.D:ℝ)^r.h*r.Vc = r.multiplier*r.c := (mul_assoc ..).symm

theorem multiple : r.multiplier = (r.P.D:ℝ)^(r.e+r.h)/r.x := by
  unfold multiplier Round.a
  rw [pow_add]
  ring

theorem division_quotient :
    ⌊(r.P.D:ℝ)^r.h*r.Vc/r.factor r.h⌋₊ = r.c/r.z := by
  rw [r.dividend,r.divisor,mul_div_mul_left _ _ r.mp.ne']
  exact Nat.floor_div_eq_div (K:=ℝ) _ _

theorem division_residual :
    residue ((r.P.D:ℝ)^r.h*r.Vc) (r.factor r.h) = r.multiplier*(r.c%r.z:ℕ) := by
  rw [residue,r.division_quotient,r.dividend,r.divisor,sub_eq_iff_eq_add,mul_left_comm
    ((r.c/r.z:ℕ):ℝ),← mul_add,← Nat.cast_mul,← Nat.cast_add]
  rw [Nat.mul_comm (r.c/r.z),Nat.mod_add_div]

theorem division_box : Grid.Quot r.P.D (r.factor r.h) r.Vc :=
  ⟨r.normalized,r.upper,r.vcpos,r.word_c.trans (by nlinarith [r.P.real_large])⟩

theorem racc : 2*(r.P.B:ℝ)^16*|(⌊(r.P.D:ℝ)^r.h*r.Vc/r.factor r.h⌋₊:ℝ)*r.z| ≤ r.s.Z := by
  rw [r.division_quotient,← Nat.cast_mul]
  exact r.room ((Nat.div_mul_le_self _ _).trans r.csize)

def task : Division false where
  s := r.nextSite.advance r.h
  x := r.factor r.h
  y := r.Vc
  h := r.h
  m := r.Vz
  a := r.z
  c := 0
  u := r.x
  v := r.c
  valid := by
    change Grid.Quot r.P.D (r.factor r.h/↑(1:ℕ)) (r.Vc/↑(1:ℕ))
    simpa using r.division_box
  mark := r.pz
  target := (abs_le.mp (r.bounded le_rfl)).2
  raw := r.room r.zsize
  word := by simp
  racc := r.racc
  wacc := by simp
  first := r.size (by omega)
  second := r.size r.csize
  time := (Nat.le_succ _).trans r.after_normalize

theorem quotient : r.task.Q r.h = r.c/r.z := r.division_quotient
theorem residual : r.task.remAt r.h = r.multiplier*(r.c%r.z:ℕ) := r.division_residual

def nextRound : Round where
  P := r.P
  x := r.x
  u := r.z
  v := r.c%r.z
  e := r.e+r.h
  ticks := r.task.final.ticks-1
  up := r.positive
  vl := (Nat.mod_lt _ r.positive).le
  ul := r.decrease.le.trans r.ul
  el := r.gained
  lo := (r.normalized.trans (r.factor_eq r.h).le)
  hi := (r.factor_eq r.h).ge.trans r.upper
  left := by
    change _ ≤ r.ticks-128-r.h-16*(r.h+1)-1
    have := r.sufficient
    omega

theorem sameGcd : r.nextRound.u.gcd r.nextRound.v = r.u.gcd r.v := r.reduce
theorem top : r.nextRound.top = r.task.x := (r.factor_eq r.h).symm
theorem bot : r.nextRound.bot = r.task.remAt r.task.h := by
  change (r.P.D:ℝ)^(r.e+r.h)/r.x*((r.c%r.z:ℕ):ℝ) = r.task.remAt r.h
  rw [r.residual,r.multiple]



abbrev Step := Position Continue.h
abbrev More := Position.Active Continue.h

def stage (z : Step) := z.x.nextSite.advance z.j
def track : Encoding Step :=
  tray stage ![fun z => z.x.x,fun z => z.x.z,fun z => z.x.c]
    ![fun z => z.x.Vz,fun z => z.x.Vc,fun z => z.x.factor z.j]

def input := Round.input.pull toRound
def start := Round.rows.pull toRound

theorem setup : Maps input start id := by
  exact Round.apply_rows.comp (Maps.pull Round.input toRound)

theorem initial : Maps start track (Position.start Continue.h) := by
  have hm := Maps.pull Round.rows toRound
  have hs := tray_shelf hm
  have hx := tray_raw hm 0 fun r => r.size (by omega : r.x ≤ 2*r.x)
  have hz := tray_raw hm 1 fun r => r.size r.zsize
  have hc := tray_raw hm 2 fun r => r.size r.csize
  have h := tray_word hm 0 fun r => r.vz_size
  have hw := tray_word hm 1 fun r => r.vc_size
  refine tray_maps ?_ ?_ ?_
  all_goals simp only [Position.start,stage,Stage.advance_zero]
  · exact hs
  · intro j
    fin_cases j
    · exact hx
    · exact hz
    · exact hc
  · intro j
    fin_cases j
    · exact h
    · exact hw
    · exact h.congr fun r => (show r.factor 0 = r.Vz by simp [factor]).symm

theorem trace_time (z : Step) : 1 ≤ (stage z).ticks := by
  change 1 ≤ z.x.ticks-128-z.j
  have := z.x.sufficient
  have := z.le
  omega

theorem guard : Test track Position.stop := by
  have h := Maps.id track
  have w := tray_word h 2 (fun z => z.x.bounded z.le)
  have e := Word.one (tray_power h 1 trace_time) 0 (by decide)
  refine (e.le w).congr fun z => ?_
  change 1 ≤ z.x.factor z.j ↔ z.j = z.x.h
  exact ⟨fun h => z.le.eq_of_not_lt (fun hl => (z.x.prior hl).not_ge h),
    fun h => h.symm ▸ z.x.normalized⟩

theorem advance : Maps (track.restrict (fun z => ¬Position.stop z)) track Position.next := by
  have hm : Maps (track.restrict (fun z => ¬Position.stop z)) track Subtype.val :=
    Maps.pull _ _
  have H := tray_power hm 1 (fun z => trace_time z.val)
  have he (z : More) : (stage z.val).advance 1 = stage (Position.next z) :=
    Stage.advance_add ..
  have h := tray_word hm 2 (fun z => z.val.x.bounded z.val.le)
  have w := (H.radix 0 (by decide)).timesW h H (by decide) (fun z => by
    change |(z.val.x.P.D:ℝ)*z.val.x.factor z.val.j| ≤ _
    rw [factor_next]
    exact z.val.x.bounded (Position.lt z))
  refine tray_maps ((H.atTime 1 le_rfl).change he) ?_ ?_
  · intro j
    fin_cases j
    · have h := tray_raw hm 0 fun z => z.val.x.size (by omega : z.val.x.x ≤ 2*z.val.x.x)
      exact (h.delay H 1 (by decide) le_rfl).change he
    · have h := tray_raw hm 1 fun z => z.val.x.size z.val.x.zsize
      exact (h.delay H 1 (by decide) le_rfl).change he
    · have h := tray_raw hm 2 fun z => z.val.x.size z.val.x.csize
      exact (h.delay H 1 (by decide) le_rfl).change he
  · intro j
    fin_cases j
    · have h := tray_word hm 0 fun z => z.val.x.vz_size
      exact (h.delay H 1 (by decide) le_rfl).change he
    · have h := tray_word hm 1 fun z => z.val.x.vc_size
      exact (h.delay H 1 (by decide) le_rfl).change he
    · exact (w.change he).congr fun z => z.val.x.factor_next z.val.j


def normalizedView := track.pull (Position.last Continue.h)

theorem ready : Maps normalizedView (Division.input false) task := by
  have h := Maps.pull track (Position.last Continue.h)
  have H := tray_power h 1 (fun r => trace_time (Position.last Continue.h r))
  have ha := tray_raw h 1 (fun r => r.size r.zsize)
  have hu := tray_raw h 0 (fun r => r.size (by omega : r.x ≤ 2*r.x))
  have hv := tray_raw h 2 (fun r => r.size r.csize)
  have hm := tray_word h 0 (fun r => r.vz_size)
  have hy := tray_word h 1 (fun r => r.vc_size)
  have hx := tray_word h 2 (fun r => r.bounded le_rfl)
  exact Division.in_maps H.toShelf ha hu hv hx hy (Word.zero H 0 (by decide)) hm hx

theorem normalize : Computed input Continue.h normalizedView :=
  Computed.loop track (initial.comp setup) guard advance (Maps.id _)

theorem minus : (r.c:ℝ)-(r.task.Q r.task.h:ℝ)*r.z = ↑(r.c%r.z) := by
  change (r.c:ℝ)-(r.task.Q r.h:ℝ)*r.z = _
  rw [r.quotient,sub_eq_iff_eq_add,← Nat.cast_mul,← Nat.cast_add,Nat.mul_comm _ r.z,
    Nat.mod_add_div]

def post := (Division.output false).pull task

theorem finish : Maps post Round.input nextRound := by
  have h := Maps.pull (Division.output false) task
  have H : Power post (fun r => r.task.final) 1 := by
    refine ⟨Division.out_shelf h,fun r => ?_⟩
    change 1 ≤ (r.nextSite.advance r.h).ticks-16*(r.h+1)
    have := r.after_normalize
    omega
  have hv := (Division.out_v h).minus (Division.out_raw h) H (by decide) (fun r => by
    change |(r.c:ℝ)-(r.task.Q r.task.h:ℝ)*r.z| ≤ _
    rw [r.minus]
    exact r.size ((Nat.mod_le _ _).trans r.csize))
  refine Round.in_maps (H.atTime 1 le_rfl).advanced
    ((Division.out_u h).delay H 1 (by decide) le_rfl).advanced
    ((Division.out_a h).delay H 1 (by decide) le_rfl).advanced
    (hv.advanced.asNat Continue.minus) ?_ ?_
  · exact ((Division.out_divisor h).delay H 1 (by decide) le_rfl).advanced.congr fun r =>
      r.top.symm
  · exact ((Division.out_residue h).delay H 1 (by decide) le_rfl).advanced.congr fun r =>
      r.bot.symm

theorem compute : Computed input Continue.h (Round.input.pull nextRound) :=
  normalize.seq ((Division.calculate ready).after finish)

end Continue

/-! ## Joining the normalizations over the block -/
namespace Round

def move (r : Round) (n : ℕ) (u : Round) :=
  ∃ v : Continue, v.toRound = r ∧ v.h = n ∧ v.nextRound = u

theorem body : Implements input input move := by
  obtain ⟨m,K,hK,hm⟩ := Continue.compute.run
  refine ⟨m,K,hK,?_⟩
  rintro _ _ _ ⟨v,rfl,rfl,rfl⟩
  exact hm v

def leftCost (r : Round) := 2*(512*r.P.n-r.e)

def ends (r u : Round) :=
  u.stop ∧ u.P = r.P ∧ u.x = r.x ∧ u.u.gcd u.v = r.u.gcd r.v ∧
    ∃ j ≤ r.leftCost, Until stop move r j u

theorem terminate (r : Round) : ∃ u, r.ends u := by
  by_cases h : r.stop
  · exact ⟨r,h,rfl,rfl,rfl,0,Nat.zero_le _,.stop h⟩
  let v : Continue := ⟨r,h⟩
  have hp : 1 ≤ v.h := v.progress
  have hg : r.e+v.h ≤ 512*r.P.n := v.gained
  obtain ⟨u,hu,hp',hx,hg',j,hj,he⟩ := terminate v.nextRound
  refine ⟨u,hu,hp',hx,hg'.trans v.sameGcd,v.h+1+j,?_,
    .more h ⟨v,rfl,rfl,rfl⟩ he⟩
  change j ≤ 2*(512*r.P.n-(r.e+v.h)) at hj
  unfold leftCost
  omega
termination_by r.leftCost
decreasing_by
  change 2*(512*r.P.n-(r.e+v.h)) < 2*(512*r.P.n-r.e)
  omega

def endRound (r : Round) := (terminate r).choose

theorem ended (r : Round) : r.ends r.endRound := (terminate r).choose_spec

/-- Each nonfinal round spends at most twice its increase in
the exponent, counting the back edge of the main loop too. -/
theorem block : Computed input (fun r => r.P.n) (rows.pull endRound) := by
  obtain ⟨m,K,hK,hm⟩ := (body.loop guard)
  have he : Computed input leftCost (input.pull endRound) := by
    refine .of_run m K hK (fun r => ?_)
    obtain ⟨j,hj,h⟩ := r.ended.2.2.2.2
    exact (hm h).mono (Nat.mul_le_mul_left _ hj)
  have hr : Maps (input.pull endRound) (rows.pull endRound) id :=
    apply_rows.comp (Maps.pull _ _)
  exact (he.after hr).scale 1024 (by intro r; unfold leftCost; omega)

end Round


end ShortGCD.Deterministic.Words
