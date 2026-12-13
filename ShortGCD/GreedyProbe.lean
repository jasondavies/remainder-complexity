module

public import ShortGCD.Euclid

@[expose] public section

/-! # Comparing adjacent amounts of Euclidean decrease

Pass a single dividend through a sequence of successively smaller
Euclidean divisors. The register program uses the final zero test.
The coefficients and estimates here belong only to the analysis.
-/

namespace ShortGCD.GreedyProbe

variable {a b x y z B : ℕ}

/-- One pair of reductions. The greedy remainder changes from
`B*y mod x` to `C*(y mod z) mod z` where `z = x mod y`.
Rounding the scaled coefficient costs less than one. -/
lemma pair (B : ℕ) (hy : y < x) (hz : z = x % y) (hzy : z < y) :
    ∃ C : ℕ, B*y % x % y % z = C * (y%z) % z ∧
      C*x < B*z+x ∧ B*z < C*x+x := by
  let r := B*y % x
  let s := r % y
  let u := B*y / x
  have hr : u*x + r = B*y := by
    rw [mul_comm u]
    exact Nat.div_add_mod _ _
  have hs : y ∣ u*z+s := by
    apply Nat.dvd_of_mod_eq_zero
    change (u*z+r%y)%y = 0
    rw [Nat.add_mod_mod,← Nat.mod_add_mod,hz,Nat.mul_mod_mod,Nat.mod_add_mod,hr]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)
  obtain ⟨C,hC⟩ := hs
  have hx : 0 < x := by omega
  have hy' : 0 < y := by omega
  have hrx : r < x := Nat.mod_lt _ hx
  have hsy : s < y := Nat.mod_lt _ hy'
  refine ⟨C,?_,?_,?_⟩
  · change s % z = C*(y%z)%z
    rw [Nat.mul_mod_mod, mul_comm C, ← hC, mul_comm u, Nat.mul_add_mod]
  · apply Nat.lt_of_mul_lt_mul_right (a := y)
    have h := Nat.mul_lt_mul_of_pos_left hsy hx
    have hp := Nat.zero_le (r*z)
    nlinarith only [h,hp,congrArg (· * z) hr,congrArg (· * x) hC]
  · apply Nat.lt_of_mul_lt_mul_right (a := y)
    have h : r*z < x*y := Nat.mul_lt_mul_of_le_of_lt hrx.le hzy hx
    have hp := Nat.zero_le (x*s)
    nlinarith only [h,hp,congrArg (· * z) hr,congrArg (· * x) hC]


/-- Strictly descending positive Euclidean values through position `N`. -/
structure Segment (e : ℕ → ℕ) (N : ℕ) : Prop where
  pos : ∀ i ≤ N, 0 < e i
  desc : ∀ i < N, e (i+1) < e i
  step : ∀ i, i+2 ≤ N → e (i+2) = e i % e (i+1)

variable {e : ℕ → ℕ} {N i j k n : ℕ}

theorem segment_of_input (hab : b < a) (hp : ∀ i < N, 0 < remainder a b (i+1)) :
    Segment (remainder a b) N where
  pos := by
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_of_lt hab
    | succ i => exact hp i hi
  desc := remainder_desc hab hp
  step := fun i _ => remainder_rec a b i

namespace Segment

lemma mono (s : Segment e N) (hi : i ≤ j) (hj : j ≤ N) : e j ≤ e i := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (s.desc j hj).le.trans (ih (by omega))

lemma half (s : Segment e N) (i : ℕ) (h : i+2 ≤ N) : 2*e (i+2) ≤ e i := by
  have h1 := s.desc i (by omega)
  have h2 : e (i+2) < e (i+1) := s.desc (i+1) h
  have h3 : e (i+2) ≤ e i - e (i+1) := by
    rw [s.step i h, Nat.mod_eq_sub_mod h1.le]
    exact Nat.mod_le _ _
  omega

lemma gcd (s : Segment e N) (i : ℕ) (h : i+1 ≤ N) :
    Nat.gcd (e i) (e (i+1)) = Nat.gcd (e 0) (e 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [s.step _ h, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    exact ih (by omega)

/-- Backwards recurrence in the basis `e j, e (j+1)`. -/
lemma basis (s : Segment e N) (hi : i ≤ j) (hj : j+1 ≤ N) :
    ∃ U V, e i = U*e j + V*e (j+1) ∧ V ≤ U := by
  induction j, hi using Nat.le_induction with
  | base => exact ⟨1,0,by simp,by omega⟩
  | succ j h ih =>
    obtain ⟨U,V,hUV,hVU⟩ := ih (by omega)
    refine ⟨U * (e j / e (j+1)) + V, U, ?_, ?_⟩
    · have he : e j = e (j+1)*(e j/e (j+1))+e (j+2) := by
        rw [s.step _ hj, Nat.div_add_mod]
      calc
        e i = U * (e (j+1)*(e j/e (j+1))+e (j+2)) + V*e (j+1) := by
          rw [← he, hUV]
        _ = _ := by ring
    · have hu : 1 ≤ e j / e (j+1) :=
        Nat.div_pos (s.desc j (by omega)).le (s.pos _ (by omega))
      exact (Nat.le_mul_of_pos_right U hu).trans (Nat.le_add_right _ _)

/-- The initially hidden nonnegative coefficient. -/
lemma initial (s : Segment e N) (hij : i ≤ j) (hj : j+2 ≤ N) :
    ∃ B : ℕ, e i % e (j+1) = B * e (j+2) % e (j+1) ∧
      B*e j ≤ e i ∧ e i ≤ 2*B*e j := by
  obtain ⟨U,V,hUV,hVU⟩ := s.basis hij (by omega : j+1 ≤ N)
  refine ⟨U,?_,by omega,?_⟩
  · rw [hUV, Nat.add_mul_mod_self_right,s.step _ hj,Nat.mul_mod_mod]
  · have ht := Nat.mul_le_mul hVU (s.desc j (by omega)).le
    rw [mul_assoc]
    omega

end Segment

/-- A left-associated sequence of remainders by `e j` through `e (j+n)`. -/
def scan (e : ℕ → ℕ) (u j : ℕ) : ℕ → ℕ
  | 0 => u % e j
  | n+1 => scan e u j n % e (j+n+1)

private lemma scale_error {X C D : ℕ} (hX : 0 < X) (hz : 2*z ≤ x)
    (h : C*x < B*z+x) (h' : B*z < C*x+x)
    (ha : B*X < D*x+2*X) (hb : D*x < B*X+2*X) :
    C ≤ B ∧ C*X < D*z+2*X ∧ D*z < C*X+2*X := by
  refine ⟨?_,?_,?_⟩
  · have hs : B*z ≤ B*x := Nat.mul_le_mul_left _ (by omega)
    by_contra! he
    have hl := Nat.mul_le_mul_right x he
    rw [Nat.succ_mul] at hl
    omega
  · apply Nat.lt_of_mul_lt_mul_right (a := x)
    nlinarith only [Nat.mul_lt_mul_of_pos_right h hX,
      Nat.mul_le_mul_right z ha.le,Nat.mul_le_mul_right X hz]
  · apply Nat.lt_of_mul_lt_mul_right (a := x)
    nlinarith only [Nat.mul_lt_mul_of_pos_right h' hX,
      Nat.mul_le_mul_right z hb.le,Nat.mul_le_mul_right X hz]


variable {u : ℕ}

/-- At even offsets the new coefficient differs by less than two
from `B * e (j+2*n) / e j`, and never exceeds its initial value. -/
theorem propagation (s : Segment e N) (hu : u % e j = B*e (j+1) % e j)
    (n : ℕ) (h : j+2*n+1 ≤ N) :
    ∃ C : ℕ, scan e u j (2*n) = C*e (j+2*n+1) % e (j+2*n) ∧
      C ≤ B ∧ C*e j < B*e (j+2*n)+2*e j ∧ B*e (j+2*n) < C*e j+2*e j := by
  have hx := s.pos j (by omega)
  induction n with
  | zero =>
    refine ⟨B,hu,le_rfl,?_,?_⟩ <;> simp [hx]
  | succ n ih =>
    obtain ⟨b,hb,hb',ha,ha'⟩ := ih (by omega)
    obtain ⟨c,hc,h1,h2⟩ := pair b (s.desc (j+2*n) (by omega))
      (s.step _ (by omega)) (s.desc _ (by omega))
    obtain ⟨hle,he,he'⟩ := scale_error hx (s.half (j+2*n) (by omega)) h1 h2 ha ha'
    rw [Nat.mul_succ,← Nat.add_assoc]
    refine ⟨c,?_,hle.trans hb',he,he'⟩
    erw [scan,scan,hb,hc,s.step (j+2*n+1) (by omega)]

private lemma expire (s : Segment e N) (hs : scan e u j n = B*e (j+n+1) % e (j+n))
    (hB : B ≤ 2) (h : j+n+6 ≤ N) : scan e u j (n+6) = 0 := by
  obtain ⟨C,hC,h1,_⟩ := pair B (s.desc (j+n) (by omega))
    (s.step _ (by omega)) (s.desc _ (by omega))
  have hc : C ≤ 1 := by
    have h2 := (Nat.mul_le_mul_right (e (j+n+2)) hB).trans (s.half (j+n) (by omega))
    by_contra! hn
    have h3 := Nat.mul_le_mul_right (e (j+n)) (show 2 ≤ C by omega)
    omega
  have h3 : C*e (j+n+3) < e (j+n+2) := by
    exact lt_of_le_of_lt (mul_le_of_le_one_left (Nat.zero_le _) hc) (s.desc (j+n+2) (by omega))
  have hx : scan e u j (n+3) = 0 := by
    erw [scan,scan,scan,hs,hC,← s.step (j+n+1) (by omega),Nat.mod_eq_of_lt h3]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)
  rw [scan,scan,scan,hx,Nat.zero_mod,Nat.zero_mod,Nat.zero_mod]

/-- If the left coefficient is small compared to the right interval's
factor of decrease, six extra divisions guarantee a zero. -/
theorem zero_of_small (s : Segment e N) (hu : u % e j = B*e (j+1) % e j)
    (n : ℕ) (h : j+2*n+6 ≤ N) (hb : B*e (j+2*n) ≤ e j) :
    scan e u j (2*n+6) = 0 := by
  obtain ⟨C,hC,_,h1,_⟩ := propagation s hu n (by omega)
  apply expire s hC _ h
  by_contra! hc
  have h2 := Nat.mul_le_mul_right (e j) (show 3 ≤ C by omega)
  omega

/-- For a zero test to give the wrong comparison, the coefficient
must be at least the whole remaining reduced numerator. -/
theorem small_of_zero (s : Segment e N) (hu : u % e j = B*e (j+1) % e j)
    (n : ℕ) (h : j+2*n+1 ≤ N) (hz : scan e u j (2*n) = 0)
    (hsafe : Nat.gcd (e 0) (e 1) * B < e (j+2*n)) :
    B * e (j+2*n) < 2*e j := by
  obtain ⟨C,hC,hcb,_,h2⟩ := propagation s hu n h
  have hd : e (j+2*n) ∣ e (j+2*n+1)*C := by
    rw [mul_comm _ C]
    exact Nat.dvd_of_mod_eq_zero (hC.symm.trans hz)
  have hf := Nat.dvd_gcd_mul_iff_dvd_mul.mpr hd
  rw [s.gcd _ h] at hf
  have ht : Nat.gcd (e 0) (e 1) * C < e (j+2*n) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hcb) hsafe
  have hzero : C = 0 := by
    by_contra hn
    have hg := Nat.gcd_pos_of_pos_left (e 1) (s.pos 0 (by omega))
    exact ht.not_ge (Nat.le_of_dvd (Nat.mul_pos hg (Nat.pos_of_ne_zero hn)) hf)
  simpa [hzero] using h2


/-- A condition used in the proof only. It rules out wraparound at
the final reduced denominator. -/
def Safe (e : ℕ → ℕ) (i k : ℕ) : Prop :=
  Nat.gcd (e 0) (e 1) * e i < e k * e k

lemma Safe.subinterval (hs : Safe e i k) (s : Segment e N) {l t : ℕ}
    (hi : i ≤ l) (hl : l ≤ N) (ht : t ≤ k) (hk : k ≤ N) : Safe e l t := by
  have he := s.mono ht hk
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (s.mono hi hl))
    (lt_of_lt_of_le hs (Nat.mul_le_mul he he))

/-- Comparison of the factors of decrease before and after the
middle two positions. The choice uses just the zero test. -/
lemma split (s : Segment e N) (hi : i ≤ j) (n : ℕ) (hk : k = j+1+2*n+6)
    (h : k+1 ≤ N) (hs : Safe e i k) :
    (scan e (e i) (j+1) (2*n+6) = 0 → e i * e k ≤ 4 * e j * e (j+1)) ∧
    (scan e (e i) (j+1) (2*n+6) ≠ 0 → e (j+1) * e j ≤ e i * e (j+1+2*n)) := by
  obtain ⟨B,hB,h1,h2⟩ := s.initial hi (by omega : j+2 ≤ N)
  constructor
  · intro hz
    have hjk := s.mono (show j ≤ k by omega) (by omega : k ≤ N)
    have hs' : Nat.gcd (e 0) (e 1) * B < e k := by
      apply Nat.lt_of_mul_lt_mul_right (a := e j)
      rw [mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h1)
        (lt_of_lt_of_le hs (Nat.mul_le_mul_left _ hjk))
    have h3 : B * e k < 2*e (j+1) := by
      have he : j+1+2*(n+3) = k := by omega
      rw [← he]
      apply small_of_zero s hB (n+3) (by omega)
      · rwa [show 2*(n+3) = 2*n+6 by omega]
      · rwa [he]
    calc
      e i * e k ≤ (2*B*e j)*e k := Nat.mul_le_mul_right _ h2
      _ = (2*e j)*(B*e k) := by ring
      _ ≤ (2*e j)*(2*e (j+1)) := Nat.mul_le_mul_left _ h3.le
      _ = 4*e j*e (j+1) := by ring
  · intro hz
    have h3 : e (j+1) ≤ B*e (j+1+2*n) := by
      exact le_of_not_ge fun hc => hz (zero_of_small s hB n (by omega) hc)
    calc
      _ ≤ B*e (j+1+2*n)*e j := Nat.mul_le_mul_right _ h3
      _ = B*e j*e (j+1+2*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h1

/-- Child intervals have `m` divisions each. The parent has `2*m+8`.
Two gap positions and six positions for extinguishing a small coefficient
are omitted from the children. -/
def choose (e : ℕ → ℕ) (i m : ℕ) : ℕ :=
  if scan e (e i) (i+m+2) (m+6) = 0 then i else i+m+2

lemma choose_bounds (e : ℕ → ℕ) (i m : ℕ) :
    i ≤ choose e i m ∧ choose e i m + m ≤ i+2*m+8 := by
  unfold choose
  split_ifs <;> omega

lemma of_square {p q : ℕ} (h : p^2 ≤ q^2) : p ≤ q := by
  by_contra! he
  rw [sq,sq] at h
  exact h.not_gt (Nat.mul_lt_mul_of_le_of_lt he.le he (by omega))

/-- One bisection. Only the left-associated scan, the equality with
zero and the choice of one of two saved positions are computational. -/
theorem bisect_ratio (s : Segment e N) (i m : ℕ) (hm : Even m)
    (h : i+2*m+8+1 ≤ N) (hs : Safe e i (i+2*m+8)) :
    (e (choose e i m))^2 * e (i+2*m+8) ≤ 4*e i * (e (choose e i m+m))^2 := by
  obtain ⟨n,hn⟩ := hm
  let k := i+2*m+8
  have hk : k = i+m+1+1+2*n+6 := by unfold k; omega
  obtain ⟨hl,hr⟩ := split s (by omega : i ≤ i+m+1) n hk h hs
  have he : 2*n = m := by omega
  rw [he] at hl hr
  unfold choose
  split_ifs with hz
  · have hh : e i * e k ≤ 4*e (i+m) * e (i+m) :=
      (hl hz).trans (Nat.mul_le_mul
        (Nat.mul_le_mul_left 4 (s.mono (by omega) (by omega)))
        (s.mono (by omega) (by omega)))
    calc
      _ = e i*(e i*e k) := by unfold k; ring
      _ ≤ e i*(4*e (i+m)*e (i+m)) := Nat.mul_le_mul_left _ hh
      _ = _ := by ring
  · let l := i+m+2
    have ht : e l*e (i+m+1) ≤ e i*e (l+m) := hr hz
    have he' := s.mono (by unfold l; omega : i+m+1 ≤ l) (by unfold l; omega)
    have he'' := s.mono (by unfold k l; omega : l+m ≤ k) (by unfold k; omega)
    calc
      (e l)^2*e k ≤ e l*e (i+m+1)*e k := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he')
      _ ≤ e i*e (l+m)*e (l+m) := Nat.mul_le_mul ht he''
      _ = e i*(e (l+m))^2 := by ring
      _ ≤ 4*e i*(e (l+m))^2 := Nat.mul_le_mul_right _ (by omega)

/-- The integer-budget form used to iterate the bisection. -/
theorem bisect (s : Segment e N) (i m : ℕ) (hm : Even m)
    (h : i+2*m+8+1 ≤ N) (hs : Safe e i (i+2*m+8))
    (D : ℕ) (hd : e i ≤ 4*D^2*e (i+2*m+8)) :
    e (choose e i m) ≤ 4*D*e (choose e i m+m) := by
  apply of_square
  apply le_of_mul_le_mul_right _ (s.pos (i+2*m+8) (by omega))
  exact (bisect_ratio s i m hm h hs).trans (by
    calc
      _ ≤ 4*(4*D^2*e (i+2*m+8))*(e (choose e i m+m))^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hd)
      _ = _ := by ring)

/-- Lengths count divisions, so the endpoints of a span differ by this
number. A level `h+1` contains two children at level `h`. -/
def span (h : ℕ) : ℕ := 2^h-8

variable {p r h l : ℕ}

lemma span_add (hr : 4 ≤ r) : span r+8 = 2^r := by
  unfold span
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  omega

lemma span_step (hr : 4 ≤ r) : span (r+1) = 2*span r+8 := by
  have h4 := span_add hr
  have h5 := span_add (by omega : 4 ≤ r+1)
  rw [pow_succ] at h5
  omega

lemma span_even (hr : 4 ≤ r) : Even (span r) := by
  obtain ⟨q,hq⟩ : ∃ q, r = q+1 := ⟨r-1,by omega⟩
  have h4 := span_add hr
  rw [hq,pow_succ] at h4
  rw [hq]
  exact ⟨(2:ℕ)^q-4,by omega⟩

/-- Follow the single path chosen by the tests, stopping at level `r`.
The input is the first position of a level `r+l` interval. -/
def follow (e : ℕ → ℕ) (r : ℕ) : ℕ → ℕ → ℕ
  | i, 0 => i
  | i, l+1 => follow e r (choose e i (span (r+l))) l

def factor (p h : ℕ) := 2^(p*2^h)

lemma factor_succ (p h : ℕ) : factor p (h+1) = (factor p h)^2 := by
  unfold factor
  rw [← pow_mul,pow_succ (n := h), mul_assoc]

theorem path (s : Segment e N) (hr : 4 ≤ r) (i l p : ℕ)
    (hh : i+span (r+l)+1 ≤ N) (hs : Safe e i (i+span (r+l)))
    (hsize : e i ≤ 4*factor p (r+l)*e (i+span (r+l))) :
    let t := follow e r i l
    i ≤ t ∧ t+span r ≤ i+span (r+l) ∧ e t ≤ 4*factor p r*e (t+span r) := by
  induction l generalizing i with
  | zero => exact ⟨le_rfl,le_rfl,hsize⟩
  | succ l ih =>
    have hr' : 4 ≤ r+l := by omega
    have he : i+span (r+(l+1)) = i+2*span (r+l)+8 := by
      rw [← Nat.add_assoc r l,span_step hr']
      omega
    rw [he] at hs hh hsize
    rw [← Nat.add_assoc r l, factor_succ] at hsize
    have hc := bisect s i _ (span_even hr') hh hs _ hsize
    obtain ⟨h1,h2⟩ := choose_bounds e i (span (r+l))
    have hs' := hs.subinterval s h1 (by omega) h2 (by omega)
    obtain ⟨ha,hb,hc'⟩ := ih _ (by omega) hs' hc
    exact ⟨h1.trans ha, (hb.trans h2).trans_eq he.symm, hc'⟩

/-! ## Finding an interval on which the test is reliable

Search successive intervals from left to right. After a possible
ambiguity the logarithm of the remaining reduced input has at least
halved. Halve the length as well. No test of `Safe` is performed.
-/

def common (e : ℕ → ℕ) := Nat.gcd (e 0) (e 1)

def outer (T h : ℕ) := T-2^(h+1)

lemma Segment.common_dvd (s : Segment e N) (h : i+1 ≤ N) : common e ∣ e i := by
  rw [common,← s.gcd i h]
  exact Nat.gcd_dvd_left _ _

lemma Segment.large_tail (s : Segment e N) (h : i+2*n+1 ≤ N) :
    2^n * common e ≤ e i := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero,one_mul]
    exact Nat.le_of_dvd (s.pos _ (by omega)) (s.common_dvd (by omega))
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ (ih (i := i+2) (by omega))).trans (s.half i (by omega))

private lemma halve (s : Segment e N) (h : i+span (l+1)+8 ≤ N)
    (hs : ¬Safe e i (i+span (l+1))) (hl : 4 ≤ l)
    (hp : e i ≤ factor p (l+1)*common e) :
    e (i+2^(l+1)) ≤ factor p l * common e := by
  have hk := span_add (show 4 ≤ l+1 by omega)
  apply (s.mono (by omega : i+span (l+1) ≤ i+2^(l+1)) (by omega)).trans
  apply of_square
  rw [sq (e _)]
  refine (le_of_not_gt hs).trans ?_
  rw [factor_succ] at hp
  exact (Nat.mul_le_mul_left (common e) hp).trans_eq (by ring)

/-- The proof selects one of the intervals examined by the program.
The conditions certifying this selection need never be evaluated. -/
theorem first_safe (s : Segment e N) (T : ℕ) (hr : 4 ≤ r) (hrh : r ≤ h)
    (hT : T ≤ N) (ht : 2^(h+1) ≤ T)
    (hsize : e (outer T h) ≤ factor p h * common e)
    (htail : factor p r * common e < e T) :
    ∃ l, r ≤ l ∧ l ≤ h ∧ Safe e (outer T l) (outer T l+span l) ∧
      e (outer T l) ≤ factor p l * common e := by
  induction h,hrh using Nat.le_induction with
  | base =>
    have hm := s.mono (Nat.sub_le T (2^(r+1))) hT
    exact False.elim (htail.not_ge (hm.trans hsize))
  | succ h hrh ih =>
    by_cases hs : Safe e (outer T (h+1)) (outer T (h+1)+span (h+1))
    · exact ⟨_,by omega,le_rfl,hs,hsize⟩
    have he : outer T (h+1)+2^(h+1) = outer T h := by
      unfold outer
      rw [pow_succ (n := h+1)] at ht ⊢
      omega
    have hhh : outer T (h+1)+span (h+1)+8 ≤ N := by
      have hhl := span_add (by omega : 4 ≤ h+1)
      unfold outer
      rw [pow_succ (n := h+1)] at ht ⊢
      omega
    have hp := halve s hhh hs (by omega) hsize
    rw [he] at hp
    obtain ⟨l,hl,hl',hs',h'⟩ := ih (by rw [pow_succ (n := h+1)] at ht; omega) hp
    exact ⟨l,hl,by omega,hs',h'⟩


/-- One complete outer search. For `T = 2^(H+1)` the program first
checks that Euclid runs beyond `2*T`, then visits levels `h = H,...,4`,
following the tests along each of these paths. On one of the paths all
selected subintervals have uniformly bounded average logarithmic decrease.
The algorithm is given neither `p` nor `b₀`. -/
theorem selection (s : Segment e N) (H b₀ p : ℕ) (h4 : 4 ≤ b₀) (hb : b₀ ≤ H)
    (hlong : 2^(H+1)+2*2^H+1 ≤ N)
    (hsmall : p * 2^b₀ < 2^H)
    (hsize : e 0 ≤ factor p H * common e) :
    ∃ h, b₀ ≤ h ∧ h ≤ H ∧ ∀ r, 4 ≤ r → r ≤ h →
      let i := outer (2^(H+1)) h
      let t := follow e r i (h-r)
      i ≤ t ∧ t+span r ≤ i+span h ∧
        e t ≤ 4*factor p r*e (t+span r) := by
  let T := 2^(H+1)
  have hT : T ≤ N := by unfold T; omega
  have htail : factor p b₀ * common e < e T := by
    have hg : 0 < common e := Nat.gcd_pos_of_pos_left _ (s.pos _ (by omega))
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hsmall) hg) (s.large_tail hlong)
  have hu : e (outer T H) ≤ factor p H * common e := by simpa [outer,T] using hsize
  obtain ⟨h,hl,hh,hs,he⟩ := first_safe s T h4 hb hT le_rfl hu htail
  refine ⟨h,hl,hh,?_⟩
  intro r hr hr'
  have hc : outer T h + span h + 1 ≤ N := by
    have hge := span_add (show 4 ≤ h by omega)
    have hht : 2^(h+1) ≤ T := Nat.pow_le_pow_right (by decide) (by omega)
    unfold outer
    rw [pow_succ] at hht ⊢
    omega
  have hpos : common e ≤ e (outer T h+span h) :=
    Nat.le_of_dvd (s.pos _ (by omega)) (s.common_dvd hc)
  have hu' : e (outer T h) ≤ 4*factor p h*e (outer T h+span h) :=
    he.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) hpos)
  have hsum : r+(h-r) = h := by omega
  have hp := path s hr (outer T h) (h-r) p (by rwa [hsum]) (by rwa [hsum]) (by rwa [hsum])
  rw [hsum] at hp
  exact hp

end ShortGCD.GreedyProbe
