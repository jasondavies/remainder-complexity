module

public import ShortGCD.GreedyProbe
public import ShortGCD.TotalGuess

@[expose] public section

/-! # Verifying initial data using remainder tests

This is an alternative to changing the arithmetic parameters during
a run. On a selected interval all nonzero values used in the search
are required to lie between the last and first Euclidean values.
Although their ratio R is not observable, an upper bound on it makes
a test for addition sound once the proposed pair has passed a long
Euclidean test. This test uses no numerical constants as data.
-/

namespace ShortGCD.Deterministic

open GreedyProbe

variable {x y u v z R a b k n t : ℕ}

/-- All tests on data are comparisons and remainders. -/
def SumTest (u x y : ℕ) : Prop :=
  x < u ∧ u % x = y ∧ u % y = x % y

theorem SumTest.complete (hy : 0 < y) (hxy : y < x) : SumTest (x+y) x y := by
  exact ⟨by omega, by rw [Nat.add_mod_left,Nat.mod_eq_of_lt hxy], Nat.add_mod_right _ _⟩

theorem SumTest.sound (hu : SumTest u x y) (hb : u ≤ R*x)
    (hr : Nat.gcd x y * R < y) : u = x+y := by
  obtain ⟨hx,h₁,h₂⟩ := hu
  have hy : 0 < y := by omega
  have hx' : 0 < x := by
    by_contra! he
    have : x = 0 := by omega
    rw [this,mul_zero] at hb
    omega
  let q := u / x
  have hq : q ≤ R := by
    have := Nat.div_le_div_right (c := x) hb
    rw [Nat.mul_div_cancel _ hx'] at this
    exact this
  have hq' : 1 ≤ q := Nat.div_pos hx.le hx'
  have he : u = x*q+y := by
    rw [← h₁]
    exact (Nat.div_add_mod _ _).symm
  let d := q-1
  have hqd : q = d+1 := by unfold d; omega
  have hd : y ∣ x*d := by
    rw [he,hqd,mul_add,mul_one,Nat.add_mod_right] at h₂
    have hle : x ≤ x*d+x := by omega
    have hsub : y ∣ (x*d+x)-x := (Nat.modEq_iff_dvd' hle).mp h₂.symm
    simpa using hsub
  have hm := Nat.dvd_gcd_mul_iff_dvd_mul.mpr hd
  rw [Nat.gcd_comm] at hm
  have hd0 : d = 0 := by
    by_contra h
    have ht := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx')
      (Nat.pos_of_ne_zero h)) hm
    exact hr.not_ge (ht.trans (Nat.mul_le_mul_left _ (by omega)))
  simpa [hqd,hd0] using he

/-- Chain of independently supplied registers u_j intended to contain
`(j+1)*x + y`. The input values x,y and every claimed register must
pass the interval guard. -/
structure Chain (x y z a : ℕ) (U : ℕ → ℕ) (last : ℕ) : Prop where
  first : SumTest (U 0) x y
  step : ∀ j < last, SumTest (U (j+1)) (U j) x
  lower : ∀ j ≤ last, z ≤ U j
  upper : ∀ j ≤ last, U j ≤ a

variable {U : ℕ → ℕ} {last : ℕ}

theorem Chain.sound (c : Chain x y z a U last) (hz : z ≤ x) (ha : a ≤ R*z)
    (hxy : y < x) (hr : Nat.gcd x y * R < y) (j : ℕ) (hj : j ≤ last) :
    U j = (j+1)*x + y := by
  induction j with
  | zero =>
    rw [c.first.sound ((c.upper _ hj).trans (ha.trans (Nat.mul_le_mul_left _ hz))) hr]
    simp
  | succ j ih =>
    have hu := ih (by omega)
    have hg : Nat.gcd (U j) x = Nat.gcd x y := by
      rw [hu, Nat.add_comm (_*x), Nat.gcd_add_mul_right_left, Nat.gcd_comm]
    have hb := (c.upper _ hj).trans (ha.trans (Nat.mul_le_mul_left _ (c.lower j (by omega))))
    have hr' : Nat.gcd (U j) x * R < x := by rw [hg]; exact hr.trans hxy
    rw [(c.step j hj).sound hb hr',hu]
    ring

/-- Test the pure multiple `(j+2)*x`. -/
def MulTest (U : ℕ → ℕ) (j v y : ℕ) : Prop :=
  U j < v ∧ U (j+1) % v = y

theorem MulTest.sound (h : MulTest U k v y) (h₁ : U k = (k+1)*x+y)
    (h₂ : U (k+1) = (k+2)*x+y) (hx : 0 < x) :
    v = (k+2)*x := by
  obtain ⟨h,h'⟩ := h
  rw [h₁] at h
  rw [h₂] at h'
  have hv : v ≤ (k+2)*x+y := by
    by_contra! he
    rw [Nat.mod_eq_of_lt he,add_mul] at h'
    omega
  have hr : (k+2)*x+y-v < v := by
    rw [add_mul] at h ⊢
    omega
  rw [Nat.mod_eq_sub_mod hv,Nat.mod_eq_of_lt hr] at h'
  omega

def sums (x y : ℕ) (j : ℕ) := (j+1)*x+y

theorem Chain.complete (hy : 0 < y) (hxy : y < x) (hl : z ≤ x)
    (hu : sums x y last ≤ a) : Chain x y z a (sums x y) last where
  first := by simpa [sums] using SumTest.complete hy hxy
  step := by
    intro j _
    have hx : x < sums x y j := by unfold sums; rw [add_mul]; omega
    have he : sums x y (j+1) = sums x y j+x := by unfold sums; ring
    rw [he]
    exact SumTest.complete (by omega) hx
  lower := by intro j _; unfold sums; rw [add_mul]; omega
  upper := by
    intro j hj
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right x (Nat.add_le_add_right hj 1)) _).trans hu

theorem MulTest.complete (k : ℕ) (hxy : y < x) :
    MulTest (sums x y) k ((k+2)*x) y := by
  constructor
  · unfold sums
    rw [add_mul,add_mul]
    omega
  · have h : y < (k+2)*x := by rw [add_mul]; omega
    exact (Nat.add_mod_left _ _).trans (Nat.mod_eq_of_lt h)


/-! ## Heights of the generated rows -/

/-- The row and its height are used in the proof, never as registers. -/
def Linear (a b H x : ℕ) : Prop :=
  ∃ i j : ℤ, i.natAbs ≤ H ∧ j.natAbs ≤ H ∧ (x:ℤ) = i*a+j*b

variable {H J : ℕ}

theorem Linear.left (a b : ℕ) : Linear a b 1 a := ⟨1,0,by decide,by decide,by simp⟩
theorem Linear.right (a b : ℕ) : Linear a b 1 b := ⟨0,1,by decide,by decide,by simp⟩

theorem Linear.mono (h : Linear a b H x) (hl : H ≤ J) : Linear a b J x := by
  obtain ⟨i,j,hi,hj,he⟩ := h
  exact ⟨i,j,hi.trans hl,hj.trans hl,he⟩

theorem Linear.dvd (h : Linear a b H x) : Nat.gcd a b ∣ x := by
  obtain ⟨i,j,_,_,he⟩ := h
  rw [← Int.natCast_dvd_natCast,he]
  exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)

private lemma difference {i j : ℤ} {q : ℕ} (hi : i.natAbs ≤ H) (hj : j.natAbs ≤ H)
    (hq : q ≤ R) : (i-q*j).natAbs ≤ (R+1)*H := by
  apply le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_natCast,add_mul,one_mul,add_comm (R*H)]
  exact Nat.add_le_add hi (Nat.mul_le_mul hq hj)

theorem Linear.rem (hx : Linear a b H x) (hy : Linear a b H y) (h : x / y ≤ R) :
    Linear a b ((R+1)*H) (x%y) := by
  obtain ⟨i,j,hi,hj,hx⟩ := hx
  obtain ⟨r,s,hr,hs,hy⟩ := hy
  refine ⟨_,_,difference hi hr h, difference hj hs h,?_⟩
  have hq : (↑(x%y):ℤ)+y*↑(x/y:ℕ) = x := by exact_mod_cast Nat.mod_add_div x y
  rw [← eq_sub_iff_add_eq] at hq
  rw [hq,hy,hx]
  ring

private lemma no_small {i j : ℤ} (hxy : 0 < x) (hr : Nat.gcd x y * H < y)
    (hj : j.natAbs ≤ H) (he : i*y = j*x) : i = 0 := by
  have hy : 0 < y := by omega
  have hd : y ∣ x * j.natAbs := by
    have h := congrArg Int.natAbs he
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
    rw [mul_comm x,← h]
    exact dvd_mul_left _ _
  have h := Nat.dvd_gcd_mul_iff_dvd_mul.mpr hd
  rw [Nat.gcd_comm] at h
  have hz : j = 0 := by
    by_contra hj'
    have hp := Nat.mul_pos (Nat.gcd_pos_of_pos_left y hxy) (Int.natAbs_pos.mpr hj')
    exact hr.not_ge ((Nat.le_of_dvd hp h).trans (Nat.mul_le_mul_left _ hj))
  rw [hz,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right (by positivity)

private lemma div_abs {g x : ℕ} {d : ℤ} (h : (g:ℤ) ∣ d * x) : g ∣ d.natAbs * x := by
  obtain ⟨c,hc⟩ := h
  have ht := congrArg Int.natAbs hc
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at ht
  exact ⟨_,ht⟩

/-- A sufficiently long Euclidean test implies independence. Consequently
the gcd of the proposed pair can exceed the true gcd by at most the
determinant bound, which makes the final cleanup cheap. -/
theorem Linear.cleanup (hx : Linear a b H x) (hy : Linear a b H y)
    (hp : 0 < x) (hr : Nat.gcd x y * H < y) :
    Nat.gcd x y ≤ (2 * H^2) * Nat.gcd a b := by
  obtain ⟨i,j,hi,hj,hx⟩ := hx
  obtain ⟨r,s,hr',hs,hy⟩ := hy
  let d := i*s-j*r
  have hd : d ≠ 0 := by
    intro he
    dsimp [d] at he
    have hi' := no_small (i := i) hp hr hr' (by rw [hx,hy]; linear_combination (b:ℤ)*he)
    have hj' := no_small (i := j) hp hr hs (by rw [hx,hy]; linear_combination -(a:ℤ)*he)
    simp [hi',hj',hp.ne'] at hx
  have ht : d.natAbs ≤ 2 * H^2 := by
    apply le_trans (Int.natAbs_sub_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_mul, sq,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hi hs) (Nat.mul_le_mul hj hr')
  have hx' := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left x y)
  have hy' := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right x y)
  have ha : Nat.gcd x y ∣ d.natAbs * a := by
    apply div_abs
    rw [show d*a = s*x-j*y by rw [hx,hy]; unfold d; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hx' s) (dvd_mul_of_dvd_right hy' j)
  have hb : Nat.gcd x y ∣ d.natAbs * b := by
    apply div_abs
    rw [show d*b = i*y-r*x by rw [hx,hy]; unfold d; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hy' i) (dvd_mul_of_dvd_right hx' r)
  have hm := Nat.dvd_gcd ha hb
  rw [Nat.gcd_mul_left] at hm
  have hg : 0 < Nat.gcd a b := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    have : a = 0 ∧ b = 0 := Nat.gcd_eq_zero_iff.mp this
    simp [this,hp.ne'] at hx
  exact (Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr hd) hg) hm).trans
    (Nat.mul_le_mul_right _ ht)


open TotalGuess (divisions divisions_le divisions_zero divisions_step)

/-- Divisions through the first exact division are invariant under
positive scaling. -/
theorem scaled_divisions (d a b : ℕ) (hd : 0 < d) :
    divisions (d*a) (d*b) = divisions a b := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb : b = 0
    · simp [hb]
    rw [divisions_step _ (Nat.mul_pos hd (Nat.pos_of_ne_zero hb)).ne',
      divisions_step a hb,Nat.mul_mod_mul_left]
    rw [ih (a%b) (Nat.mod_lt _ (by omega)) b]

theorem divisions_of_scale {d : ℕ} (hd : 0 < d) (hx : d ∣ x) (hy : d ∣ y)
    (h : y ≤ 2^n*d) : divisions x y ≤ 2*n+1 := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  rw [scaled_divisions d a b hd]
  apply divisions_le n
  rw [mul_comm (2^n)] at h
  exact (Nat.mul_le_mul_left_iff hd).mp h

theorem long_pair (hx : 0 < x) (h : 2*n+1 < divisions x y) :
    Nat.gcd x y * 2^n < y := by
  by_contra! he
  rw [mul_comm] at he
  exact h.not_ge (divisions_of_scale (Nat.gcd_pos_of_pos_left y hx)
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) he)

theorem finish_cost {m : ℕ} (ha : 0 < a)
    (hp : 0 < m) (hm : Nat.gcd a b ∣ m) (hb : m ≤ 2^n*Nat.gcd a b) :
    Nat.gcd b (Nat.gcd a m) = Nat.gcd a b ∧
      divisions a m + divisions b (Nat.gcd a m) ≤ 4*n+2 := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have h₁ := Nat.gcd_dvd_left a b
  have h₂ := Nat.gcd_dvd_right a b
  have h₃ := Nat.dvd_gcd h₁ hm
  have h₄ := Nat.gcd_dvd_right a m
  refine ⟨Nat.dvd_antisymm (Nat.dvd_gcd
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_left _ _))
    (Nat.dvd_gcd h₂ h₃),?_⟩
  have h' := divisions_of_scale hg h₁ hm hb
  have h'' := divisions_of_scale hg h₂ h₃
    ((Nat.le_of_dvd hp h₄).trans hb)
  omega


/-- The bound on the ratio of the endpoints of a level `r` window is
used off line. The program computes only the time allowance `testBits`. -/
def ratio (r : ℕ) := 2^((r+1)*2^r+2)
def testBits (r : ℕ) := (r+1)*((r+1)*2^r+3)

theorem ratio_le (r : ℕ) : ratio r ≤ 2^testBits r := by
  unfold ratio testBits
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by omega : (r+1)*2^r+2 ≤ (r+1)*2^r+3)
    (Nat.le_mul_of_pos_left _ (by omega))

theorem height_le (r : ℕ) : (ratio r + 1)^r ≤ 2^testBits r := by
  let D := (r+1)*2^r+2
  have ha : ratio r + 1 ≤ 2^(D+1) := by
    change 2^D+1 ≤ _
    rw [pow_succ (n := D)]
    have hh : 0 < (2:ℕ)^D := by positivity
    omega
  apply le_trans (Nat.pow_le_pow_left ha r)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.le_succ r)

variable {r : ℕ}

/-- All claimed initial data have a short derivation using only
positive divisors at least the final value of the chosen window. -/
structure Candidate (a b z r x y : ℕ) : Prop where
  large : z ≤ y
  positive : 0 < y
  order : y < x
  row₁ : Linear a b (2^testBits r) x
  row₂ : Linear a b (2^testBits r) y

theorem Candidate.verify (h : Candidate a b z r x y) (ha : a ≤ ratio r*z)
    (hlong : 2*testBits r+1 < divisions x y) (hc : Chain x y z a U last) :
    ∀ j ≤ last, U j = sums x y j := by
  have ht := long_pair (h.positive.trans h.order) hlong
  exact hc.sound (h.large.trans h.order.le) ha h.order
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (ratio_le r)) ht)

theorem Candidate.cleanup (h : Candidate a b z r x y) (ha : 0 < a)
    (hlong : 2*testBits r+1 < divisions x y) :
    let m := Nat.gcd x y
    Nat.gcd b (Nat.gcd a m) = Nat.gcd a b ∧
      divisions a m + divisions b (Nat.gcd a m) ≤ 8*testBits r+6 := by
  have hx := h.positive.trans h.order
  have ht := long_pair hx hlong
  have hp := h.row₁.cleanup h.row₂ hx ht
  rw [← pow_mul,mul_comm (testBits r),← pow_succ'] at hp
  have hf := finish_cost ha (Nat.gcd_pos_of_pos_left y hx)
    (Nat.dvd_gcd h.row₁.dvd h.row₂.dvd) hp
  exact ⟨hf.1,hf.2.trans (by omega)⟩


/-! ## Short words in the fixed initialization slots -/

open TailProgram (inputs Registers)

abbrev Slot := Fin 22
abbrev Command := Slot × Slot × Slot
abbrev Store := Registers 22
abbrev Code := List Command

def write (s : Store) (c : Command) : Store :=
  Function.update s c.2.2 (s c.1 % s c.2.1)

def run (s : Store) (w : Code) : Store := w.foldl write s

/-- Remainder with zero divisor is implemented by copying the dividend.
Positive divisors below the guard cost the trial its eligibility. -/
def Guard (z : ℕ) (s : Store) : Code → Prop
  | [] => True
  | c::w => (s c.2.1 = 0 ∨ z ≤ s c.2.1) ∧ Guard z (write s c) w

theorem run_nil (s : Store) : run s [] = s := rfl
theorem run_cons (s : Store) (c : Command) (w : Code) : run s (c::w) = run (write s c) w := rfl

theorem run_append (s : Store) (w w' : Code) :
    run s (w++w') = run (run s w) w' := List.foldl_append

theorem guard_append (s : Store) (w w' : Code) :
    Guard z s (w++w') ↔ Guard z s w ∧ Guard z (run s w) w' := by
  induction w generalizing s with
  | nil => simp [Guard,run_nil]
  | cons c w ih => simp only [List.cons_append,Guard,ih,run_cons,and_assoc]

theorem run_linear {s : Store} {w : Code} (hl : ∀ i, Linear a b H (s i))
    (hu : ∀ i, s i ≤ a) (ha : a ≤ R*z) (h : Guard z s w) (i : Slot) :
    Linear a b ((R+1)^w.length*H) (run s w i) ∧ run s w i ≤ a := by
  induction w generalizing H s with
  | nil => simpa [run_nil] using And.intro (hl i) (hu i)
  | cons c w ih =>
    obtain ⟨hd,hw⟩ := h
    have hq : s c.1 / s c.2.1 ≤ R := by
      rcases eq_or_ne (s c.2.1) 0 with hz|hz
      · simp [hz]
      have ht := (hu c.1).trans (ha.trans (Nat.mul_le_mul_left _ (hd.resolve_left hz)))
      have hx := Nat.div_le_div_right (c := s c.2.1) ht
      rwa [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hz)] at hx
    rw [List.length_cons,pow_succ,mul_assoc,run_cons]
    refine ih ?_ ?_ hw
    · intro j
      by_cases hj : j = c.2.2
      · rw [hj,write,Function.update_self]
        exact (hl _).rem (hl _) hq
      · rw [write,Function.update_of_ne hj]
        exact (hl _).mono (Nat.le_mul_of_pos_left _ (by omega))
    · intro j
      by_cases hj : j = c.2.2
      · rw [hj,write,Function.update_self]
        exact (Nat.mod_le _ _).trans (hu _)
      · rw [write,Function.update_of_ne hj]
        exact hu _

def Available (a b z r x : ℕ) : Prop :=
  ∃ (w : Code) (i : Slot), w.length ≤ r ∧ Guard z (inputs 22 a b) w ∧
    run (inputs 22 a b) w i = x

theorem Available.valid (h : Available a b z r x) (hab : b ≤ a)
    (ha : a ≤ ratio r*z) : Linear a b (2^testBits r) x ∧ x ≤ a := by
  obtain ⟨w,i,h0,hg,rfl⟩ := h
  obtain ⟨hl,hu⟩ := run_linear (a := a) (b := b) (H := 1) (s := inputs 22 a b)
    (by intro j; unfold inputs; split <;> [exact Linear.right _ _; exact Linear.left _ _])
    (by intro j; unfold inputs; split <;> omega) ha hg i
  rw [mul_one] at hl
  exact ⟨hl.mono ((Nat.pow_le_pow_right (by omega) h0).trans (height_le r)),hu⟩

theorem candidate_of_available (hab : b ≤ a) (ha : a ≤ ratio r*z)
    (hx : Available a b z r x) (hy : Available a b z r y)
    (hz : z ≤ y) (hp : 0 < y) (hxy : y < x) :
    Candidate a b z r x y :=
  ⟨hz,hp,hxy,(hx.valid hab ha).1,(hy.valid hab ha).1⟩


end ShortGCD.Deterministic
