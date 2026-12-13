module

public import ShortGCD.Deterministic.Division

@[expose] public section

/-! # A gcd-preserving round

A round keeps the unscaled integers and two words at a common
normalization. A zero second coordinate is allowed. The stopping
test is simply a comparison of the first new integer, multiplied
by a fixed power of the base, with the block's original first integer.
-/

noncomputable section

namespace ShortGCD.Deterministic.Words

open FixedRegister.Pulses

variable {X : Type} {A : Encoding X} {p : X → Stage} {i d : ℕ} {n : X → ℕ}

/-- Fixed powers are computed with fixed circuits. -/
theorem Raw.powerB (h : Data A p i n) (H : Power A p d) (j : ℕ) (hi : i+j ≤ d)
    (hs : ∀ x, (((p x).P.B^j*n x:ℕ):ℝ) ≤ (p x).Z) :
    Data A p (i+j) (fun x => (p x).P.B^j*n x) := by
  induction j with
  | zero => simpa only [pow_zero,one_mul,Nat.add_zero] using h
  | succ j ih =>
    have he : ∀ x, (((p x).P.B^j*n x:ℕ):ℝ) ≤ (p x).Z := fun x =>
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (p x).P.bpos
        (Nat.le_succ j)))).trans (hs x)
    have hid (x : X) :
        (p x).P.B * (((p x).P.B^j*n x:ℕ):ℝ) = (((p x).P.B^(j+1)*n x:ℕ):ℝ) := by
      rw [← Nat.cast_mul,← mul_assoc,← pow_succ']
    exact ((ih (by omega) he).timesB H (by omega) (fun x => by
      rw [hid,Nat.abs_cast]; exact hs x)).asNat hid

namespace Package

variable (P : Package) {x y e : ℕ}

theorem twice : 2 ≤ P.B := le_trans (by decide) P.big

theorem reserve : 2*P.B^64 ≤ P.K := by
  refine le_trans ?_ P.space
  exact (Nat.mul_le_mul_right _ P.twice).trans (by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right P.bpos (by decide))

theorem small (h : y ≤ 2*x) : 2*(P.B:ℝ)^16*|(y:ℝ)| ≤ (P.K:ℝ)*x := by
  rw [Nat.abs_cast]
  have he : 2*P.B^16*2 ≤ 2*P.B^64 := by
    rw [Nat.mul_assoc]
    gcongr
    exact (Nat.mul_le_mul_left _ P.twice).trans (by
      rw [← pow_succ]; exact Nat.pow_le_pow_right P.bpos (by decide))
  have hh := Nat.mul_le_mul_left (2*P.B^16) h
  rw [← Nat.mul_assoc] at hh
  exact_mod_cast hh.trans (Nat.mul_le_mul_right _ (he.trans P.reserve))

theorem within (h : y ≤ 2*x) : (y:ℝ) ≤ (P.K:ℝ)*x := by
  exact (le_trans (le_abs_self _) ((le_mul_of_one_le_left (abs_nonneg _)
    P.word_raw).trans (P.small h)))

theorem scaled_within (h : y ≤ 2*x) (he : e ≤ P.B^64) :
    ((e*y:ℕ):ℝ) ≤ (P.K:ℝ)*x := by
  have ht := Nat.mul_le_mul he h
  rw [← Nat.mul_assoc,Nat.mul_comm _ 2] at ht
  exact_mod_cast ht.trans (Nat.mul_le_mul_right _ P.reserve)

theorem word_small : 2*(P.D:ℝ) ≤ ((P.B:ℝ)^2) := by
  have hd := P.real_large
  exact (show 2*(P.D:ℝ) ≤ (P.D:ℝ)^2 by nlinarith).trans
    ((P.pow_le 2 (by decide)).trans P.word_limit)

end Package

/-- `u,v` are the current pair. `x` remains unchanged throughout a
block. The proof-only exponent `e` accounts for all normalization. -/
structure Round where
  P : Package
  x : ℕ
  u : ℕ
  v : ℕ
  e : ℕ
  ticks : ℕ
  up : 0 < u
  vl : v ≤ u
  ul : u ≤ x
  el : e ≤ 512*P.n
  lo : 1 ≤ (P.D:ℝ)^e/x*u
  hi : (P.D:ℝ)^e/x*u ≤ P.D
  left : 512+256*(512*P.n+1-e) ≤ ticks

namespace Round

variable (r : Round)

theorem xpos : 0 < r.x := r.up.trans_le r.ul

def s : Stage :=
  ⟨r.P,(r.P.K:ℝ)*r.x,by have := r.P.kpos; have := r.xpos; positivity,r.ticks⟩

def a := (r.P.D:ℝ)^r.e/r.x
def top := r.a*r.u
def bot := r.a*r.v

theorem pos : 0 < r.a := div_pos (pow_pos r.P.real_pos _) (by exact_mod_cast r.xpos)

theorem near : Grid.Near r.P.D r.top r.bot :=
  ⟨r.lo,r.hi,mul_nonneg r.pos.le (Nat.cast_nonneg _),
   mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r.vl) r.pos.le⟩

def label (j : ℕ) := r.P.entry (5*Grid.index r.P.D r.top r.bot+j)
def z := Grid.row (r.label 0) (r.label 1) r.u r.v
def c := Grid.row (r.label 2) (r.label 3) r.u r.v
def Vz := r.a*r.z
def Vc := r.a*r.c

theorem label_bound (j : ℕ) (hj : j < 4) : r.label j ≤ r.P.D^4 :=
  rowEntry_bound (p:=s) Round.near j hj r

theorem row_data :
    r.Vz < 1 ∧ r.z < r.u ∧ r.c < 2*r.u ∧ Nat.gcd r.z r.c = Nat.gcd r.u r.v ∧
      Nat.gcd r.z (r.c%r.z) = Nat.gcd r.u r.v :=
  r.P.table.round r.pos r.near

theorem lower : r.Vz < 1 := r.row_data.1
theorem decrease : r.z < r.u := r.row_data.2.1
theorem small_c : r.c < 2*r.u := r.row_data.2.2.1
theorem gcd : Nat.gcd r.z r.c = Nat.gcd r.u r.v := r.row_data.2.2.2.1
theorem reduce : Nat.gcd r.z (r.c%r.z) = Nat.gcd r.u r.v := r.row_data.2.2.2.2

theorem zsize : r.z ≤ 2*r.x := by have := r.decrease; have := r.ul; omega
theorem csize : r.c ≤ 2*r.x := by have := r.small_c; have := r.ul; omega

theorem word_c : r.Vc ≤ 2*(r.P.D:ℝ) := by
  have hh : (r.c:ℝ) ≤ 2*r.u := by exact_mod_cast r.small_c.le
  exact (mul_le_mul_of_nonneg_left hh r.pos.le).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left r.hi (by norm_num))

theorem vzpos : 0 ≤ r.Vz := mul_nonneg r.pos.le (by positivity)
theorem vcpos : 0 ≤ r.Vc := mul_nonneg r.pos.le (by positivity)

theorem vz_size : |r.Vz| ≤ (r.P.B:ℝ)^2 := by
  rw [abs_of_nonneg r.vzpos]; exact r.lower.le.trans r.P.word_one

theorem vc_size : |r.Vc| ≤ (r.P.B:ℝ)^2 := by
  rw [abs_of_nonneg r.vcpos]; exact r.word_c.trans r.P.word_small

theorem top_size : |r.top| ≤ (r.P.B:ℝ)^2 := by
  rw [abs_of_nonneg r.near.quot.box.1]
  exact r.near.2.1.trans r.P.word_radix

theorem bot_size : |r.bot| ≤ (r.P.B:ℝ)^2 := by
  rw [abs_of_nonneg r.near.2.2.1]
  exact r.near.2.2.2.trans (r.near.2.1.trans r.P.word_radix)

def stop := r.P.B^64*r.z < r.x

theorem time : 768 ≤ r.s.ticks := by
  change 768 ≤ r.ticks
  have := r.el
  have := r.left
  omega


def input : Encoding Round :=
  tray s ![fun r => r.x,fun r => r.u,fun r => r.v] ![top,bot]

def nextSite := r.s.advance 128
def rows : Encoding Round :=
  tray nextSite ![fun r => r.x,fun r => r.z,fun r => r.c] ![Vz,Vc]

theorem size {m : ℕ} (h : m ≤ 2*r.x) : |(m:ℝ)| ≤ r.s.Z := by
  rw [Nat.abs_cast]; exact r.P.within h

theorem room {m : ℕ} (h : m ≤ 2*r.x) : 2*(r.s.P.B:ℝ)^16*|(m:ℝ)| ≤ r.s.Z :=
  r.P.small h

theorem times_size {j : ℕ} {m : ℕ} (hj : j < 4) (h : m ≤ 2*r.x) :
    |(r.label j:ℝ)*m| ≤ r.s.Z := by
  rw [← Nat.cast_mul,Nat.abs_cast]
  exact r.P.scaled_within h (((r.label_bound j hj).trans (r.P.power (by decide))).trans
    (Nat.le_self_pow (by decide) _))

theorem wtimes_size {v : ℝ} {j : ℕ} (hj : j < 4) (hn : 0 ≤ v) (hv : v ≤ r.P.D) :
    |(r.label j:ℝ)*v| ≤ (r.s.P.B:ℝ)^2 := by
  rw [abs_of_nonneg (by positivity)]
  change _ ≤ (r.P.B:ℝ)^2
  rw [sq]
  exact mul_le_mul (by exact_mod_cast (r.label_bound j hj).trans (r.P.power (by decide)))
    (hv.trans (by exact_mod_cast r.P.dle)) hn (by positivity)

theorem raw_row (j k : ℕ) :
    |(r.label k:ℝ)*r.v-r.label j*r.u| =
      ↑(Grid.row (r.label j) (r.label k) r.u r.v) := by
  simpa using Grid.row_scaled (r.label j) (r.label k) r.u r.v (a:=1) zero_lt_one

variable {g : X → Round}

theorem in_maps (hs : Shelf A (fun t => (g t).s) 0)
    (hx : Data A (fun t => (g t).s) 0 (fun t => (g t).x))
    (hu : Data A (fun t => (g t).s) 0 (fun t => (g t).u))
    (hv : Data A (fun t => (g t).s) 0 (fun t => (g t).v))
    (ht : W A (fun t => (g t).s) 0 (fun t => (g t).top))
    (hb : W A (fun t => (g t).s) 0 (fun t => (g t).bot)) :
    Maps A input g := by
  refine tray_maps hs ?_ ?_
  · intro i
    fin_cases i
    · exact hx
    · exact hu
    · exact hv
  · intro j
    fin_cases j
    · exact ht
    · exact hb

theorem supply : Power input s 128 :=
  ⟨tray_shelf (Maps.id input),fun r => le_trans (by decide) r.time⟩

theorem xraw : Data input s 0 Round.x :=
  tray_raw (Maps.id input) 0 (fun r => r.size (by omega : r.x ≤ 2*r.x))

theorem uraw : Data input s 0 Round.u :=
  tray_raw (Maps.id input) 1 (fun r => r.size (by have := r.ul; omega : r.u ≤ 2*r.x))

theorem vraw : Data input s 0 Round.v :=
  tray_raw (Maps.id input) 2 (fun r => r.size
    (by have := r.vl; have := r.ul; omega : r.v ≤ 2*r.x))

theorem uword : W input s 0 top := tray_word (Maps.id input) 0 Round.top_size
theorem vword : W input s 0 bot := tray_word (Maps.id input) 1 Round.bot_size

theorem labelled (j : ℕ) (hj : j < 4) : N input s 7 (fun r => r.label j) :=
  uword.row vword supply (by decide) Round.near j hj

theorem row_raw (j k : ℕ) (hj : j < 4) (hk : k < 4)
    (hs : ∀ r : Round, Grid.row (r.label j) (r.label k) r.u r.v ≤ 2*r.x) :
    Data input s 9 (fun r => Grid.row (r.label j) (r.label k) r.u r.v) := by
  have h₁ (r : Round) : r.v ≤ 2*r.x := by have := r.vl; have := r.ul; omega
  have h₂ (r : Round) : r.u ≤ 2*r.x := by have := r.ul; omega
  have hv := (labelled k hk).timesR (vraw.delay supply 7 (by decide) (by decide))
    supply (by decide) (fun r => r.room (h₁ r)) (fun r => r.times_size hk (h₁ r))
  have hu := (labelled j hj).timesR (uraw.delay supply 7 (by decide) (by decide))
    supply (by decide) (fun r => r.room (h₂ r)) (fun r => r.times_size hj (h₂ r))
  refine (hv.distance hu supply (by decide) ?_).asNat fun r => r.raw_row j k
  intro r
  rw [r.raw_row]
  exact r.P.within (hs r)

theorem row_word (j k : ℕ) (hj : j < 4) (hk : k < 4)
    (hs : ∀ r : Round, r.a*Grid.row (r.label j) (r.label k) r.u r.v ≤ (r.P.B:ℝ)^2) :
    W input s 9 (fun r => r.a*Grid.row (r.label j) (r.label k) r.u r.v) := by
  have hv := (labelled k hk).timesW (vword.delay supply 7 (by decide) (by decide))
    supply (by decide) (fun r => r.wtimes_size hk r.near.2.2.1 (r.near.2.2.2.trans r.hi))
  have hu := (labelled j hj).timesW (uword.delay supply 7 (by decide) (by decide))
    supply (by decide) (fun r => r.wtimes_size hj r.near.quot.box.1 r.hi)
  have he (r : Round) : |(r.label k:ℝ)*r.bot-r.label j*r.top| =
      r.a*Grid.row (r.label j) (r.label k) r.u r.v := Grid.row_scaled _ _ _ _ r.pos
  exact (hv.distance hu supply (by decide) (fun r => (he r).le.trans (hs r))).congr he

theorem zraw : Data input s 9 z := row_raw 0 1 (by decide) (by decide) Round.zsize
theorem craw : Data input s 9 c := row_raw 2 3 (by decide) (by decide) Round.csize

theorem zword : W input s 9 Vz :=
  row_word 0 1 (by decide) (by decide) (fun r => (abs_le.mp r.vz_size).2)

theorem cword : W input s 9 Vc :=
  row_word 2 3 (by decide) (by decide) (fun r => (abs_le.mp r.vc_size).2)


theorem guard : Test input stop := by
  have h := zraw.powerB supply 64 (by decide)
    (fun r => r.P.scaled_within r.zsize (le_refl _))
  exact h.ltN (xraw.delay supply 73 (by decide) (by decide))

theorem apply_rows : Maps input rows id := by
  refine tray_maps (supply.atTime 128 le_rfl).advanced ?_ ?_
  · intro i
    fin_cases i
    · exact (xraw.delay supply 128 (by decide) le_rfl).advanced
    · exact (zraw.delay supply 128 (by decide) le_rfl).advanced
    · exact (craw.delay supply 128 (by decide) le_rfl).advanced
  · intro j
    fin_cases j
    · exact (zword.delay supply 128 (by decide) le_rfl).advanced
    · exact (cword.delay supply 128 (by decide) le_rfl).advanced

end Round
end ShortGCD.Deterministic.Words
