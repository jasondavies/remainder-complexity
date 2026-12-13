module

public import ShortGCD.Deterministic.Opening

@[expose] public section

/-! # Crossing between clocks

The block has reached a positive `w` with `B^64*w < x`. Its last
clock has room to prepare both fresh clocks, the constant words
and the linear forms needed to recover the second coordinate.
-/

noncomputable section

namespace ShortGCD.Deterministic.Words

open FixedRegister.Pulses FixedRegister.Pulses.Seed

namespace Package

variable (P : Package)

theorem p4 : 4096 ≤ P.D^P.n :=
  (show 4096 ≤ P.D by have := P.large; omega).trans
    (by simpa using Nat.pow_le_pow_right P.d_positive P.npos)

theorem margin : 4*Forms.limit P.B P.index ≤ P.K := by
  unfold Forms.limit Specs.K
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul P.p4 P.freq).trans (by
    rw [← sq]; exact Nat.pow_le_pow_right (pow_pos P.d_positive _) (by decide))

theorem limit_large : P.B^127 ≤ Forms.limit P.B P.index := by
  unfold Forms.limit Forms.freq
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.fib_pos.mpr (by omega)))

theorem power_limit (b : Bool) (j : Fin 128) :
    P.val (Coeff.power b j) ≤ Forms.limit P.B P.index := by
  have hj := Nat.pow_le_pow_right P.bpos (show j.val ≤ 127 by omega)
  cases b
  · exact hj.trans P.limit_large
  · exact Nat.mul_le_mul_left _ hj

theorem power_bound (b : Bool) (j : Fin 128) :
    P.val (Coeff.power b j) ≤ P.B^160 :=
  (P.power_limit b j).trans ((Nat.le_of_mul_le_mul_left
    (P.margin.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))) (by decide)).trans P.base160)

theorem option_bound (i : Fin 9) : P.option i ≤ P.B^2 := by
  have hb : 2048 ≤ P.B := by have := P.big; omega
  have hh : 2048*P.B ≤ P.B^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hb
  fin_cases i <;> simp only [Specs.option] <;> norm_num <;> omega

theorem shift_bound (j : Fin 5) : P.shift j ≤ P.B^156 := by
  fin_cases j
  · exact Nat.zero_le _
  · exact pow_pos P.bpos _
  · exact P.center_bound false
  · exact P.unit_bound true false
  · exact P.unit_bound true true

theorem combine_bound {m n k : ℕ} (hm : m ≤ P.B^2) (hn : n ≤ P.B^156)
    (hk : k ≤ P.B^156) : m*n+k ≤ P.B^160 := by
  have ht := Nat.mul_le_mul hm hn
  rw [← pow_add] at ht
  have hu : P.B^156 ≤ P.B^158 := Nat.pow_le_pow_right P.bpos (by decide)
  have hs : 2*P.B^158 ≤ P.B^160 :=
    (Nat.mul_le_mul_right _ P.twice).trans (by
      rw [← pow_succ']; exact Nat.pow_le_pow_right P.bpos (by decide))
  change m*n ≤ P.B^158 at ht
  omega

theorem mix_bound (i : Fin 9) (j : Fin 5) : P.val (Coeff.mix i j) ≤ P.B^160 :=
  P.combine_bound (P.option_bound i) (P.center_bound true) (P.shift_bound j)

theorem bare_bound (i : Fin 6) : P.val (Coeff.bare i) ≤ P.B^160 := by
  have hj : P.J ≤ P.B^160 := Nat.pow_le_pow_right P.bpos (by decide)
  fin_cases i
  · exact pow_pos P.bpos _
  · exact hj
  · exact (Nat.div_le_self ..).trans hj
  · exact (Nat.div_le_self ..).trans hj
  · exact le_trans (show 3*P.J/4 ≤ P.J by omega) hj
  · have h := P.combine_bound (show 1 ≤ P.B^2 from pow_pos P.bpos _)
      (P.center_bound false) (show 1 ≤ P.B^156 from pow_pos P.bpos _)
    rw [one_mul] at h
    exact h

theorem sized_coeff {m : ℕ} (hm : m ≤ P.B^156) : m ≤ P.B^160 :=
  hm.trans (Nat.pow_le_pow_right P.bpos (by decide))

end Package

structure Relay where
  P : Package
  x : ℕ
  w : ℕ
  c : ℕ
  ticks : ℕ
  pos : 0 < w
  gap : P.B^64*w < x
  cap : c ≤ 2*x
  time : 400 ≤ ticks

namespace Relay

variable (r : Relay)

theorem less : r.w < r.x :=
  (Nat.le_mul_of_pos_left _ (pow_pos r.P.bpos 64)).trans_lt r.gap

theorem xpos : 0 < r.x := r.pos.trans r.less

def s : Stage :=
  ⟨r.P,(r.P.K:ℝ)*r.x,by have := r.P.kpos; have := r.xpos; positivity,r.ticks⟩

def input : Encoding Relay :=
  tray s ![fun r => r.w,fun r => r.c] (J:=Empty) Empty.elim

def fresh (b : Bool) := r.P.openStage b r.w r.pos

def main := r.fresh false
def reader := r.fresh true

def star := r.P.val (Coeff.center false)*r.w

theorem balance : 2*r.P.B^180*r.w ≤ r.P.K*r.x := by
  have ht := Nat.mul_le_mul r.P.space r.gap.le
  rw [← Nat.mul_assoc,← pow_add] at ht
  exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ r.P.twice).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right r.P.bpos (by decide)))).trans ht

theorem w_room {k : ℕ} (hk : k ≤ r.P.B^160) : 2*(k*r.w) ≤ r.P.K*r.x := by
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hk.trans
    (Nat.pow_le_pow_right r.P.bpos (by decide))))).trans r.balance

theorem c_room {k : ℕ} (hk : k ≤ Forms.limit r.P.B r.P.index) :
    2*(k*r.c) ≤ r.P.K*r.x := by
  have h := Nat.mul_le_mul hk r.cap
  rw [Nat.mul_left_comm] at h
  calc
    _ ≤ 2*(2*(Forms.limit r.P.B r.P.index*r.x)) := Nat.mul_le_mul_left _ h
    _ = 4*Forms.limit r.P.B r.P.index*r.x := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ r.P.margin

theorem fits {k : ℕ} (hk : k ≤ r.P.B^160) : ((k*r.w:ℕ):ℝ) ≤ r.s.Z := by
  change _ ≤ (r.P.K:ℝ)*r.x
  exact_mod_cast (show k*r.w ≤ r.P.K*r.x by have := r.w_room hk; omega)

theorem tiny {k : ℕ} (hk : k ≤ r.P.B^156) :
    2*(r.P.B:ℝ)^16*|((k*r.w:ℕ):ℝ)| ≤ r.s.Z := by
  rw [Nat.abs_cast]
  change _ ≤ (r.P.K:ℝ)*r.x
  have hh := Nat.mul_le_mul_left (r.P.B^16) hk
  rw [← pow_add] at hh
  have ht := hh.trans (Nat.pow_le_pow_right r.P.bpos (by decide : 16+156 ≤ 180))
  exact_mod_cast (show 2*r.P.B^16*(k*r.w) ≤ r.P.K*r.x by
    rw [← Nat.mul_assoc,Nat.mul_assoc 2]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)).trans r.balance)


theorem power : Power input s 400 := ⟨tray_shelf (Maps.id _),Relay.time⟩

theorem w_small : 2*(r.P.B:ℝ)^16*|(r.w:ℝ)| ≤ r.s.Z :=
  r.P.small (by have := r.less; omega)

theorem c_small : 2*(r.P.B:ℝ)^16*|(r.c:ℝ)| ≤ r.s.Z := r.P.small r.cap

theorem wraw : Data input s 0 w :=
  tray_raw (Maps.id input) 0 (fun r => raw_fits (s:=r.s) r.w_small)

theorem craw : Data input s 0 c :=
  tray_raw (Maps.id input) 1 (fun r => raw_fits (s:=r.s) r.c_small)

theorem timesW (k : Coeff) (hk : ∀ r : Relay, r.P.val k ≤ r.P.B^160) :
    Data input s 360 (fun r => r.P.val k*r.w) :=
  wraw.byCoeff power (by decide) k hk Relay.w_small (fun r => r.fits (hk r))

theorem timesC (b : Bool) (j : Fin 128) :
    Data input s 360 (fun r => r.P.val (Coeff.power b j)*r.c) := by
  refine craw.byCoeff power (by decide) _ (fun r => r.P.power_bound b j) Relay.c_small ?_
  intro r
  have hh := r.c_room (r.P.power_limit b j)
  change ((r.P.val (Coeff.power b j)*r.c:ℕ):ℝ) ≤ (r.P.K:ℝ)*r.x
  exact_mod_cast (show r.P.val (Coeff.power b j)*r.c ≤ r.P.K*r.x by omega)

theorem plainW (k : Coeff) (hk : ∀ r : Relay, r.P.val k ≤ r.P.B^160) :
    Natural input (fun r => r.P.val k*r.w) :=
  (timesW k hk).bare power (by decide)

theorem combined (b : Bool) (j : Fin 128) (k : Coeff)
    (hk : ∀ r : Relay, r.P.val k ≤ r.P.B^160) :
    Natural input (fun r => r.P.val (Coeff.power b j)*r.c+r.P.val k*r.w) := by
  have h := (timesC b j).plus (timesW k hk) power (by decide) (fun r => by
    rw [← Nat.cast_add,Nat.abs_cast]
    change _ ≤ (r.P.K:ℝ)*r.x
    exact_mod_cast (show r.P.val (Coeff.power b j)*r.c+r.P.val k*r.w ≤ r.P.K*r.x by
      have := r.c_room (r.P.power_limit b j)
      have := r.w_room (hk r)
      omega))
  exact (h.asNat (fun _ => (Nat.cast_add ..).symm)).bare power (by decide)

theorem refresh_letter (b : Bool) (j : Letter) (v : Bool) :
    Natural input (fun r => r.P.val (Coeff.center b)*r.w+
      r.P.word j*(r.P.val (Coeff.unit b v)*r.w)) := by
  have hc := timesW (Coeff.center b) (fun r => r.P.sized_coeff (r.P.center_bound b))
  have hu := timesW (Coeff.unit b v) (fun r => r.P.sized_coeff (r.P.unit_bound b v))
  have hs (r : Relay) : r.P.word j*r.P.val (Coeff.unit b v)+r.P.val (Coeff.center b) ≤
      r.P.B^160 :=
    r.P.combine_bound ((r.P.word_size j).trans r.P.square) (r.P.unit_bound b v)
      (r.P.center_bound b)
  have hl := ((power.atTime 360 (by decide)).letter j).timesR hu power (by decide)
    (fun r => r.tiny (r.P.unit_bound b v)) (fun r => by
      rw [← Nat.cast_mul,Nat.abs_cast,← Nat.mul_assoc]
      exact r.fits ((Nat.le_add_right ..).trans (hs r)))
  have ht := (hc.delay power 361 (by decide) (by decide)).plus hl power (by decide)
    (fun r => by
      rw [← Nat.cast_mul,← Nat.cast_add,Nat.abs_cast,← Nat.mul_assoc,Nat.add_comm,← Nat.add_mul]
      exact r.fits (hs r))
  refine (ht.asNat ?_).bare power (by decide)
  intro r
  rw [Nat.cast_add,Nat.cast_mul _ (_*_)]
  rfl

theorem renew (b : Bool) : Shelf input (fun r => r.fresh b) 0 := by
  refine ⟨fun j v => ?_,fun j => ⟨?_,fun v => ?_⟩⟩
  · refine (plainW (Coeff.clock b j v) (fun r => r.P.sized_coeff (r.P.clock_bound b j v))).congr ?_
    intro r
    rw [Nat.cast_mul]
    exact (r.P.clock_value b r.w r.pos j v).symm
  · intro r
    rw [Nat.abs_cast]
    change (r.P.word j:ℝ) ≤ (r.P.B:ℝ)^2
    exact_mod_cast (r.P.word_size j).trans r.P.square
  · refine (refresh_letter b j v).congr ?_
    intro r
    change _ = base ((r.fresh b).site 0).E+ (r.P.word j:ℝ)*weight ((r.fresh b).site 0) v
    dsimp only [fresh]
    rw [r.P.center_value,r.P.weight_value]
    push_cast
    rfl


def Z := r.reader.Z
def H := base (r.reader.site 0).E
def unitAt (v : Bool) := weight (r.reader.site 0) v
def deltaAt (i : Fin 5) := (r.P.shift i:ℝ)*r.w

theorem Z_eq : r.Z = (r.P.B:ℝ)^128*r.w := by
  change ((r.P.B^128:ℕ):ℝ)*r.w = _
  rw [Nat.cast_pow]

theorem Z_pos : 0 < r.Z := r.reader.pos

theorem E_le (s : Site) : s.E ≤ base s.E := by
  unfold base mark
  exact le_mul_of_one_le_left s.pos.le (by norm_num)

theorem H_pos : 0 < r.H := (r.reader.site 0).pos.trans_le (E_le _)

theorem H_eq : r.H = (r.P.val (Coeff.center true):ℝ)*r.w :=
  r.P.center_value true r.w r.pos

theorem high : r.H = Forms.freq r.P.index*r.Z := by
  rw [r.H_eq]
  change ((Forms.freq r.P.index*r.P.J:ℕ):ℝ)*r.w =
    (Forms.freq r.P.index:ℝ)*((r.P.J:ℝ)*r.w)
  rw [Nat.cast_mul,mul_assoc]

theorem star_value : base (r.main.site 0).E = (r.star:ℝ) := by
  rw [star,Nat.cast_mul]
  exact r.P.center_value false r.w r.pos

theorem wpos : (0:ℝ) < r.w := by exact_mod_cast r.pos

theorem high_w : 64*(r.w:ℝ) ≤ r.Z := by
  change _ ≤ (r.P.J:ℝ)*r.w
  exact_mod_cast Nat.mul_le_mul_right _ (show 64 ≤ r.P.J from
    (show 64 ≤ r.P.B by have := r.P.big; omega).trans (Nat.le_self_pow (by decide) _))

theorem star_pos : (0:ℝ) < r.star := by
  rw [← r.star_value]
  exact (r.main.site 0).pos.trans_le (E_le _)

theorem high_star : 64*(r.star:ℝ) ≤ r.Z := by
  change 64*↑(center r.P.K r.P.index*r.w) ≤ (r.P.J:ℝ)*r.w
  rw [Nat.cast_mul,← mul_assoc]
  exact_mod_cast Nat.mul_le_mul_right _ r.P.head

theorem delta_zero : r.deltaAt 0 = 0 := by
  change (↑(0:ℕ):ℝ)*r.w = _
  simp

def offset (v : Bool) : Fin 5 := if v then 4 else 3

theorem delta_unit (v : Bool) : r.deltaAt (offset v) = r.unitAt v := by
  cases v
  · exact (r.P.weight_value true r.w r.pos false).symm
  · exact (r.P.weight_value true r.w r.pos true).symm

theorem mixed (i : Fin 9) (j : Fin 5) :
    Datum input (fun r => (r.P.option i:ℝ)*r.H + r.deltaAt j) := by
  refine (plainW (Coeff.mix i j) (fun r => r.P.mix_bound i j)).congr ?_
  intro r
  rw [r.H_eq,deltaAt]
  rw [Nat.cast_mul]
  change ((r.P.option i*center r.P.J r.P.index+r.P.shift j:ℕ):ℝ)*r.w = _
  rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]
  rfl

theorem sample_term (l : Fin 128) (i : Fin 9) (j : Fin 5) :
    Datum input (fun r => (Forms.coeff r.P.B r.P.index l.val:ℝ)*r.c+
      ((r.P.option i:ℝ)*r.H + r.deltaAt j)) := by
  refine (combined true l (Coeff.mix i j) (fun r => r.P.mix_bound i j)).congr ?_
  intro r
  rw [r.H_eq,deltaAt,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  change (Forms.coeff r.P.B r.P.index l.val:ℝ)*r.c+
    ((r.P.option i*center r.P.J r.P.index+r.P.shift j:ℕ):ℝ)*r.w = _
  rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]
  rfl

theorem plain (i : Fin 6) :
    Natural input (fun r => r.P.val (Coeff.bare i)*r.w) :=
  plainW _ (fun r => r.P.bare_bound i)

theorem unscaled_term (l : Fin 128) (i : Fin 6) :
    Datum input (fun r => (r.P.B:ℝ)^l.val*r.c + (r.P.val (Coeff.bare i):ℝ)*r.w) := by
  refine (combined false l (Coeff.bare i) (fun r => r.P.bare_bound i)).congr ?_
  intro r
  change ((r.P.B^l.val*r.c+r.P.val (Coeff.bare i)*r.w:ℕ):ℝ) = _
  push_cast
  rfl

theorem main_w : Data input main 0 w := by
  refine ⟨fun r => ?_,(plain 5).congr ?_⟩
  · rw [Nat.abs_cast]
    exact r.P.within (by omega : r.w ≤ 2*r.w)
  · intro r
    change ((r.P.val (Coeff.center false)+1)*r.w:ℕ) = (base (r.main.site 0).E+(r.w:ℝ))
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul,r.star_value,star,Nat.cast_mul]

theorem reader_w : Data input reader 0 w := by
  refine ⟨fun r => ?_,(mixed 1 1).congr ?_⟩
  · rw [Nat.abs_cast]
    change (r.w:ℝ) ≤ r.Z
    linarith [r.high_w,Nat.cast_nonneg (α:=ℝ) r.w]
  · intro r
    change (↑(1:ℕ):ℝ)*r.H + (↑(1:ℕ):ℝ)*r.w = r.H+↑r.w
    simp

theorem reader_star : Data input reader 0 star := by
  refine ⟨fun r => ?_,(mixed 1 2).congr ?_⟩
  · rw [Nat.abs_cast]
    change (r.star:ℝ) ≤ r.Z
    linarith [r.high_star,r.star_pos]
  · intro r
    change (↑(1:ℕ):ℝ)*r.H + (r.P.val (Coeff.center false):ℝ)*r.w = r.H+↑r.star
    rw [star,Nat.cast_mul,Nat.cast_one,one_mul]

end Relay
end ShortGCD.Deterministic.Words
