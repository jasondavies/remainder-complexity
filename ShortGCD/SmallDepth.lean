module

public import ShortGCD.ClosureDepth

@[expose] public section

/-! # Double logarithmic closure depth

Only 0, 1, the first input, addition and integer quotient are needed. A sufficiently
large input lets two nested divisions and a final reciprocal recover a product.
Radix expansion then generates every integer up to the square root of the input.
This already gives every divisor. Successive quotients of the input fill the rest
of the interval. These are parallel depths, with no bound on term size.
-/

namespace ShortGCD.ClosureDepth

/-- Unary arithmetic terms in a sublanguage of the closure operations. -/
inductive Expr where
  | zero
  | one
  | input
  | add (s t : Expr)
  | quot (s t : Expr)

/-- The source convention at divisor zero is important for total terms. -/
def Expr.eval (a : ℕ) : Expr → ℕ
  | .zero => 0
  | .one => 1
  | .input => a
  | .add s t => s.eval a + t.eval a
  | .quot s t => if t.eval a = 0 then s.eval a else s.eval a / t.eval a

def Expr.height : Expr → ℕ
  | .zero | .one | .input => 0
  | .add s t | .quot s t => max s.height t.height + 1

theorem Expr.mem_stage (a b : ℕ) (t : Expr) :
    (t.eval a : ℤ) ∈ stage a b t.height := by
  induction t with
  | zero | one | input => simp [eval, height, stage]
  | add s t hs ht =>
    refine Or.inr ⟨_, stage_mono _ _ (le_max_left s.height t.height) hs,
      _, stage_mono _ _ (le_max_right s.height t.height) ht, Or.inl ?_⟩
    simp [eval]
  | quot s t hs ht =>
    refine Or.inr ⟨_, stage_mono _ _ (le_max_left s.height t.height) hs,
      _, stage_mono _ _ (le_max_right s.height t.height) ht, Or.inr (Or.inr (Or.inl ?_))⟩
    by_cases h : t.eval a = 0
    · simp [eval, iq, h]
    · simp [eval, iq, h, Int.natCast_ediv, Int.floor_div_natCast]

/-- Integer quotient is involutive on the small side of the square root. -/
theorem reciprocal {a n : ℕ} (hn : 0 < n) (ha : n * n ≤ a) :
    a / (a / n) = n := by
  have hq := (Nat.le_div_iff_mul_le hn).mpr ha
  apply Nat.div_eq_of_lt_le
  · exact Nat.mul_div_le a n
  · nlinarith [Nat.lt_mul_div_succ a hn]

/-- Multiply two positive terms as long as their product is small enough. -/
def Expr.product (s t : Expr) : Expr := .quot .input (.quot (.quot .input s) t)

lemma Expr.eval_product {a x y : ℕ} {s t : Expr}
    (hs : s.eval a = x) (ht : t.eval a = y) (hx : 0 < x) (hy : 0 < y)
    (ha : x * y * (x * y) ≤ a) : (s.product t).eval a = x * y := by
  have hp := Nat.mul_pos hx hy
  have hq : x * y ≤ a / (x * y) := (Nat.le_div_iff_mul_le hp).mpr ha
  simp only [product, eval, hs, ht, ite_eq_right hx.ne', ite_eq_right hy.ne', Nat.div_div_eq_div_mul,
    ite_eq_right (hp.trans_le hq).ne', reciprocal hp ha]

/-- The radix at level k. -/
def radix (k : ℕ) : ℕ := 2 ^ (2 ^ k)

lemma radix_pos (k : ℕ) : 0 < radix k := by unfold radix; positivity

lemma radix_succ (k : ℕ) : radix (k+1) = radix k * radix k := by
  simp only [radix, pow_succ 2 k, pow_mul, sq]

/-- Radices have one stage to spare because no low digit needs adding. -/
lemma radix_term (k : ℕ) : ∃ t : Expr, t.height ≤ 3*k+1 ∧
    ∀ a : ℕ, radix k * radix k ≤ a → t.eval a = radix k := by
  induction k with
  | zero => exact ⟨.add .one .one, by decide, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨s, hs, he⟩ := ih
    refine ⟨s.product s, ?_, fun a ha => ?_⟩
    · simp only [Expr.product, Expr.height]; omega
    rw [radix_succ] at ha ⊢
    have h := he a ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (radix_pos k) (radix_pos k))).trans ha)
    exact Expr.eval_product h h (radix_pos k) (radix_pos k) ha

/-- The same term works on every anchor at least n². No constant n occurs
in its syntax, only the two constants 0 and 1. -/
theorem small_term (k n : ℕ) (hn : n ≤ radix k) :
    ∃ t : Expr, t.height ≤ 3*k+2 ∧ ∀ a : ℕ, n*n ≤ a → t.eval a = n := by
  induction k generalizing n with
  | zero =>
    change n ≤ 2 at hn
    interval_cases n
    · exact ⟨.zero, by decide, fun _ _ => rfl⟩
    · exact ⟨.one, by decide, fun _ _ => rfl⟩
    · exact ⟨.add .one .one, by decide, fun _ _ => rfl⟩
  | succ k ih =>
    by_cases h : n ≤ radix k
    · obtain ⟨s, hs, he⟩ := ih n h
      exact ⟨s, by omega, he⟩
    have hp := radix_pos k
    have hq : 0 < n / radix k := Nat.div_pos (by omega) hp
    have hu : n / radix k ≤ radix k := by
      rw [radix_succ] at hn
      exact (Nat.div_le_div_right hn).trans_eq (Nat.mul_div_cancel _ hp)
    obtain ⟨s, hs, he⟩ := radix_term k
    obtain ⟨t, ht, hf⟩ := ih _ hu
    obtain ⟨u, hu', hg⟩ := ih _ (Nat.mod_lt n hp).le
    refine ⟨.add (s.product t) u, ?_, fun a ha => ?_⟩
    · simp only [Expr.product, Expr.height]; omega
    have hb := (Nat.mul_self_le_mul_self (le_of_not_ge h)).trans ha
    have hm := Nat.mul_self_le_mul_self (Nat.mul_div_le n (radix k))
    rw [Expr.eval, Expr.eval_product (he a hb) (hf a ((Nat.mul_self_le_mul_self hu).trans hb))
      hp hq (hm.trans ha), hg a ((Nat.mul_self_le_mul_self (Nat.mod_lt n hp).le).trans hb)]
    exact Nat.div_add_mod n (radix k)

/-- Rounding down twice suffices because only the small factor is needed. -/
def levels (a : ℕ) : ℕ := Nat.log 2 (Nat.log 2 a)

lemma lt_radix_next (a : ℕ) : a < radix (levels a + 1) :=
  Nat.lt_pow_of_log_lt (by decide : 1 < 2)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 a))

lemma small_le_radix {a n k : ℕ} (ha : a < radix (k+1)) (hn : n*n ≤ a) :
    n ≤ radix k := by
  rw [radix_succ] at ha
  by_contra! h
  exact (Nat.not_le_of_lt ha) ((Nat.mul_self_le_mul_self h.le).trans hn)

/-- All positive divisors of a occur at double logarithmic depth even with b omitted. -/
theorem divisor_term {a n k : ℕ} (ha : a < radix (k+1)) (hp : 0 < a) (hd : n ∣ a) :
    ∃ t : Expr, t.height ≤ 3*k+3 ∧ t.eval a = n := by
  by_cases h : n*n ≤ a
  · obtain ⟨s, hs, he⟩ := small_term k n (small_le_radix ha h)
    exact ⟨s, by omega, he a h⟩
  have hq : 0 < a / n := Nat.div_pos (Nat.le_of_dvd hp hd) (Nat.pos_of_dvd_of_pos hd hp)
  have hle : a / n ≤ n := (Nat.div_lt_iff_lt_mul (Nat.pos_of_dvd_of_pos hd hp)).mpr
    (by nlinarith) |>.le
  have hc := (Nat.mul_le_mul_left (a / n) hle).trans (Nat.div_mul_le_self a n)
  obtain ⟨s, hs, he⟩ := small_term k _ (small_le_radix ha hc)
  refine ⟨.quot .input s, by simp only [Expr.height]; omega, ?_⟩
  simp [Expr.eval, he a hc, hq.ne', Nat.div_div_self hd hp.ne']

theorem divisor_mem_stage (a b n : ℕ) (ha : 0 < a) (hd : n ∣ a) :
    (n : ℤ) ∈ stage a b (3 * levels a + 3) := by
  obtain ⟨s, hs, he⟩ := divisor_term (lt_radix_next a) ha hd
  rw [← he]
  exact stage_mono _ _ hs (s.mem_stage a b)

/-- Double logarithmic depth, uniformly in the second input. -/
theorem depth_le_loglog (a b : ℕ) (ha : 0 < a) :
    depth a b ≤ 3 * Nat.log 2 (Nat.log 2 a) + 3 := by
  apply Nat.sInf_le
  simp only [Set.mem_ofPred_eq, Int.gcd_natCast_natCast]
  exact divisor_mem_stage a b _ ha (Nat.gcd_dvd_left a b)

/-- For the prescribed denominator d, the term uses a/d, and the
residual n - a/d is constructed independently. The bound on r-1 squares the
scale factor for the next step without accumulating rounding errors. -/
lemma peel {a n B : ℕ} (hn : 0 < n) (hb : B ≤ a/n+1) (hs : (n-1)*B ≤ a) :
    let d := a/n+1
    let r := n - a/d
    a/d + r = n ∧ (r-1)*(B*B) ≤ a := by
  intro d r
  have hd : 0 < d := Nat.succ_pos _
  have hq : a/d < n := (Nat.div_lt_iff_lt_mul hd).mpr (Nat.lt_mul_div_succ a hn)
  have he : a/d + r = n := by unfold r; omega
  refine ⟨he, ?_⟩
  have h1 : (r-1)*d < n := by
    have h2 : n*d ≤ a+n := by
      unfold d
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
    have h3 := Nat.lt_mul_div_succ a hd
    have h4 : a/d + 1 + (r-1) = n := by omega
    nlinarith [congrArg (fun z : ℕ => z * d) h4]
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right B ((Nat.mul_le_mul_left _ hb).trans
    (show (r-1)*d ≤ n-1 by omega))).trans hs

/-- Once the square-root interval is available, successive quotients suffice
to fill the rest. The parameter j counts the remaining additions. -/
private lemma fill {a k : ℕ} (ha : a < radix (k+1)) (j i n : ℕ) (hij : i+j = k+1)
    (hn : (n-1)*radix i ≤ a) : ∃ t : Expr, t.height ≤ 3*k+4+j ∧ t.eval a = n := by
  induction j generalizing i n with
  | zero =>
    have h : n ≤ 1 := by
      rw [Nat.add_zero] at hij
      rw [hij] at hn
      by_contra! hc
      exact ha.not_ge ((Nat.le_mul_of_pos_left _ (show 0 < n-1 by omega)).trans hn)
    interval_cases n
    · exact ⟨.zero, by simp [Expr.height], rfl⟩
    · exact ⟨.one, by simp [Expr.height], rfl⟩
  | succ j ih =>
    by_cases hz : n = 0
    · exact ⟨.zero, by simp [Expr.height], hz.symm⟩
    have hp : 0 < n := Nat.pos_of_ne_zero hz
    by_cases h : (n-1)*(n-1) ≤ a
    · obtain ⟨s, hs, he⟩ := small_term k _ (small_le_radix ha h)
      exact ⟨.add s .one, by simp only [Expr.height]; omega,
        by rw [Expr.eval, he a h, Expr.eval]; omega⟩
    have hb : radix i ≤ n-1 := by
      by_contra! h'
      exact h ((Nat.mul_le_mul_left _ h'.le).trans hn)
    have hd : radix i ≤ a/n+1 := by
      have hh : radix i - 1 ≤ a/n := (Nat.le_div_iff_mul_le hp).mpr (by
        have hr := radix_pos i
        nlinarith [Nat.sub_add_cancel hr, Nat.sub_add_cancel hp])
      omega
    have hq : a/n ≤ n := ((Nat.div_lt_iff_lt_mul hp).mpr
      (lt_of_lt_of_le (lt_of_not_ge h) (Nat.mul_self_le_mul_self (Nat.sub_le n 1)))).le
    have hq' := (Nat.mul_le_mul_left (a/n) hq).trans (Nat.div_mul_le_self a n)
    obtain ⟨s, hs, he⟩ := small_term k _ (small_le_radix ha hq')
    obtain ⟨hr, hr'⟩ := peel hp hd hn
    obtain ⟨t, ht, hf⟩ := ih (i+1) (n - a/(a/n+1)) (by omega) (by rw [radix_succ]; exact hr')
    exact ⟨.add (.quot .input (.add s .one)) t, by simp only [Expr.height]; omega,
      by simpa [Expr.eval, he a hq', hf] using hr⟩

/-- Every natural number up to a is the value of a unary term at a. -/
theorem interval_term {a k : ℕ} (ha : a < radix (k+1)) (n : ℕ) (hn : n ≤ a) :
    ∃ t : Expr, t.height ≤ 4*k+6 ∧ t.eval a = n := by
  have aux (r : ℕ) (hr : (r-1)*2 ≤ a) :
      ∃ t : Expr, t.height ≤ 4*k+5 ∧ t.eval a = r := by
    obtain ⟨t, ht, he⟩ := fill ha (k+1) 0 r (by omega) hr
    exact ⟨t, by omega, he⟩
  obtain ⟨t, ht, he⟩ := aux (n - a/2) (by omega)
  by_cases h : a/2 ≤ n
  · exact ⟨.add (.quot .input (.add .one .one)) t, by simp only [Expr.height]; omega,
      by simp [Expr.eval, he, Nat.add_sub_of_le h]⟩
  obtain ⟨s, hs, hf⟩ := aux n (by omega)
  exact ⟨s, by omega, hf⟩

/-- Saturation of the whole interval [0,a] with b arbitrary. -/
theorem interval_mem_stage (a b n : ℕ) (hn : n ≤ a) :
    (n : ℤ) ∈ stage a b (4 * levels a + 6) := by
  obtain ⟨s, hs, he⟩ := interval_term (lt_radix_next a) n hn
  rw [← he]
  exact stage_mono _ _ hs (s.mem_stage a b)

end ShortGCD.ClosureDepth
