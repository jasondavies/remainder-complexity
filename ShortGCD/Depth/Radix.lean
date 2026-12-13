module

public import ShortGCD.SmallDepth

@[expose] public section

/-! # Simultaneous construction of digits and quotients

At time h+2 we have every small digit up to R h, but also an expression
for the anchor divided by R (h+2). The two extra indices matter because
a digit in the high position needs three more operations and a digit
in the low position needs only one.
-/

namespace ShortGCD.ClosureDepth.Fast

/-- The bit capacity of the radix at each height. -/
def bits : ℕ → ℕ
  | 0 | 1 | 2 => 1
  | h + 3 => bits (h+2) + bits h

def R (i : ℕ) := 2 ^ bits i

lemma R_pos (i : ℕ) : 0 < R i := by unfold R; positivity

lemma R_step (i : ℕ) : R (i+3) = R (i+2) * R i := by
  simp only [R, bits, pow_add]

lemma R_mono : Monotone R := by
  apply monotone_nat_of_le_succ
  rintro (_ | _ | i)
  · decide
  · decide
  · rw [R_step]
    exact Nat.le_mul_of_pos_right _ (R_pos _)

lemma R_sq (i : ℕ) : R (i+1) ≤ R i * R i := by
  match i with
  | 0 | 1 => decide
  | j + 2 =>
    rw [R_step]
    exact Nat.mul_le_mul_left _ (R_mono (by omega))

lemma small {a k n : ℕ} (ha : a < R k * R k) (hn : n*n ≤ a) : n ≤ R k := by
  by_contra! h
  exact ha.not_ge ((Nat.mul_self_le_mul_self h.le).trans hn)

def Digit (h : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ R h → ∃ t : Expr, t.height ≤ h+2 ∧ ∀ a : ℕ, n*n ≤ a → t.eval a = n

def Reciprocal (h : ℕ) : Prop :=
  ∃ t : Expr, t.height ≤ h+2 ∧ ∀ a : ℕ, R (h+2) * R (h+2) ≤ a → t.eval a = a / R (h+2)

private lemma next_reciprocal (h : ℕ) (hd : Digit h) (hr : Reciprocal h) :
    Reciprocal (h+1) := by
  obtain ⟨s, hs, es⟩ := hr
  obtain ⟨t, ht, et⟩ := hd _ le_rfl
  refine ⟨.quot s t, by simp only [Expr.height]; omega, fun a ha => ?_⟩
  have hc {i : ℕ} (hi : i ≤ h+3) : R i * R i ≤ a :=
    (Nat.mul_self_le_mul_self (R_mono hi)).trans ha
  simp only [Expr.eval, et a (hc (by omega)), es a (hc (by omega)), (R_pos _).ne',
    ↓reduceIte, Nat.div_div_eq_div_mul, show h+1+2 = h+3 by omega, R_step]

private lemma next_digit (h : ℕ) (hd : Digit h) (hr : Reciprocal h) (hl : Digit (h+2)) :
    Digit (h+3) := by
  intro n hn
  by_cases hsmall : n ≤ R (h+2)
  · obtain ⟨v, hv, ev⟩ := hl n hsmall
    exact ⟨v, by omega, ev⟩
  let B := R (h+2)
  have hb : 0 < B := R_pos _
  have hbn : B ≤ n := le_of_not_ge hsmall
  have hq : 0 < n/B := Nat.div_pos hbn hb
  have hqu : n/B ≤ R h := by
    rw [R_step] at hn
    exact (Nat.div_le_div_right hn).trans_eq (Nat.mul_div_cancel_left _ hb)
  obtain ⟨s, hs, es⟩ := hr
  obtain ⟨t, ht, et⟩ := hd _ hqu
  obtain ⟨v, hv, ev⟩ := hl _ (Nat.mod_lt n hb).le
  refine ⟨.add (.quot .input (.quot s t)) v, by simp only [Expr.height]; omega,
    fun a ha => ?_⟩
  have hp := Nat.mul_pos hb hq
  have hm := (Nat.mul_self_le_mul_self (Nat.mul_div_le n B)).trans ha
  have hc := (Nat.mul_self_le_mul_self hbn).trans ha
  have hi : 0 < a / (B * (n/B)) := hp.trans_le ((Nat.le_div_iff_mul_le hp).mpr hm)
  simp only [Expr.eval, es a hc, et a ((Nat.mul_self_le_mul_self (Nat.div_le_self n B)).trans ha),
    ev a ((Nat.mul_self_le_mul_self (Nat.mod_lt n hb).le).trans hc),
    hq.ne', ↓reduceIte, ← show B = R (h+2) from rfl, Nat.div_div_eq_div_mul,
    hi.ne', reciprocal hp hm, Nat.div_add_mod]

lemma digit_and_reciprocal (h : ℕ) : Digit h ∧ Reciprocal h := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    constructor
    · by_cases hh : h < 3
      · intro n hn
        have hn' : n ≤ 2 := by interval_cases h <;> exact hn
        interval_cases n
        · exact ⟨.zero, by simp [Expr.height], fun _ _ => rfl⟩
        · exact ⟨.one, by simp [Expr.height], fun _ _ => rfl⟩
        · exact ⟨.add .one .one, by simp [Expr.height], fun _ _ => rfl⟩
      obtain ⟨i, rfl⟩ : ∃ i : ℕ, h = i+3 := ⟨h-3, by omega⟩
      exact next_digit i (ih i (by omega)).1 (ih i (by omega)).2 (ih (i+2) (by omega)).1
    · cases h with
      | zero => exact ⟨.quot .input (.add .one .one), by decide, fun _ _ => by
          simp [Expr.eval, R, bits]⟩
      | succ i => exact next_reciprocal _ (ih i (by omega)).1 (ih i (by omega)).2

/-- A single term representing n on *all* anchors of size at least n². -/
theorem digit (h n : ℕ) (hn : n ≤ R h) :
    ∃ t : Expr, t.height ≤ h+2 ∧ ∀ a : ℕ, n*n ≤ a → t.eval a = n :=
  (digit_and_reciprocal h).1 n hn

/-- All divisors are available by one further quotient. -/
theorem divisor {a n h : ℕ} (ha : a < R h * R h) (hp : 0 < a) (hd : n ∣ a) :
    ∃ t : Expr, t.height ≤ h+3 ∧ t.eval a = n := by
  by_cases hc : n*n ≤ a
  · obtain ⟨t, ht, et⟩ := digit h n (small ha hc)
    exact ⟨t, by omega, et a hc⟩
  have hn := Nat.pos_of_dvd_of_pos hd hp
  have hq : 0 < a/n := Nat.div_pos (Nat.le_of_dvd hp hd) hn
  have hle : a/n < n := (Nat.div_lt_iff_lt_mul hn).mpr (lt_of_not_ge hc)
  have hm := (Nat.mul_le_mul_left _ hle.le).trans (Nat.div_mul_le_self a n)
  obtain ⟨t, ht, et⟩ := digit h _ (small ha hm)
  refine ⟨.quot .input t, by simp only [Expr.height]; omega, ?_⟩
  simp [Expr.eval, et a hm, hq.ne', Nat.div_div_self hd hp.ne']

theorem gcd {a : ℕ} (b : ℕ) {h : ℕ} (ha : a < R h * R h) (hp : 0 < a) :
    depth a b ≤ h+3 := by
  obtain ⟨t, ht, et⟩ := divisor ha hp (Nat.gcd_dvd_left a b)
  apply Nat.sInf_le
  simp only [Set.mem_ofPred_eq, Int.gcd_natCast_natCast]
  rw [← et]
  exact stage_mono _ _ ht (t.mem_stage a b)

end ShortGCD.ClosureDepth.Fast
