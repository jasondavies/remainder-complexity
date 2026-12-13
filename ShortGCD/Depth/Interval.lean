module

public import ShortGCD.Depth.Radix

@[expose] public section

/-! # Filling an entire interval

We accumulate the already selected summands in increasing order of
denominator scale. They are ready early enough for the additions to
fit within the same leading constant as the small digit construction.
-/

namespace ShortGCD.ClosureDepth.Fast

private lemma accumulate {a k : ℕ} (ha : a < R k * R k)
    (i n : ℕ) (hi : i ≤ k) (hn : (n-1)*R i ≤ a)
    (p : Expr) (ht : p.height ≤ i+5) :
    ∃ t : Expr, t.height ≤ k+6 ∧ t.eval a = p.eval a + n := by
  by_cases hz : n = 0
  · exact ⟨p, by omega, by omega⟩
  have hp : 0 < n := Nat.pos_of_ne_zero hz
  by_cases h : (n-1)*(n-1) ≤ a
  · obtain ⟨s, hs, he⟩ := digit k _ (small ha h)
    exact ⟨.add p (.add s .one), by simp only [Expr.height]; omega,
      by simp only [Expr.eval, he a h]; omega⟩
  have hb : R i ≤ n-1 := by
    by_contra! h'
    exact h ((Nat.mul_le_mul_left _ h'.le).trans hn)
  have hik : i < k := by
    by_contra! h'
    have he := R_mono h'
    exact ha.not_ge ((Nat.mul_le_mul (he.trans hb) he).trans hn)
  by_cases hskip : (n-1)*R (i+1) ≤ a
  · exact accumulate ha (i+1) n hik hskip p (by omega)
  have hd : R i ≤ a/n+1 := by
    have hh : R i - 1 ≤ a/n := (Nat.le_div_iff_mul_le hp).mpr (by
      have hr := R_pos i
      nlinarith [Nat.sub_add_cancel hr, Nat.sub_add_cancel hp])
    omega
  have hq : a/n ≤ n := ((Nat.div_lt_iff_lt_mul hp).mpr
    (lt_of_lt_of_le (lt_of_not_ge h) (Nat.mul_self_le_mul_self (Nat.sub_le n 1)))).le
  have hq' := (Nat.mul_le_mul_left (a/n) hq).trans (Nat.div_mul_le_self a n)
  have hu : a/n < R (i+1) := by
    by_contra! hg
    exact hskip ((Nat.mul_le_mul (Nat.sub_le n 1) hg).trans (Nat.mul_div_le a n))
  obtain ⟨s, hs, he⟩ := digit (i+1) _ hu.le
  obtain ⟨hr, hr'⟩ := peel hp hd hn
  let v := Expr.add p (.quot .input (.add s .one))
  have hv : v.height ≤ i+1+5 := by simp only [v, Expr.height]; omega
  obtain ⟨t, ht, et⟩ := accumulate ha (i+1) (n - a/(a/n+1)) hik
    ((Nat.mul_le_mul_left _ (R_sq i)).trans hr') v hv
  exact ⟨t, ht, by simp [et, v, Expr.eval, he a hq', Nat.add_assoc, hr]⟩
termination_by k-i

/-- Uniform in the target n, including n = 0 and n = a. -/
theorem interval {a k : ℕ} (ha : a < R k * R k) (n : ℕ) (hn : n ≤ a) :
    ∃ t : Expr, t.height ≤ k+6 ∧ t.eval a = n := by
  by_cases h : a/2 ≤ n
  · obtain ⟨t, ht, et⟩ := accumulate ha 0 (n - a/2) (Nat.zero_le _)
      (by change (_ - 1)*2 ≤ a; omega) (.quot .input (.add .one .one)) (by decide)
    exact ⟨t, ht, by simpa [Expr.eval, Nat.add_sub_of_le h] using et⟩
  obtain ⟨t, ht, et⟩ := accumulate ha 0 n (Nat.zero_le _)
    (by change (_ - 1)*2 ≤ a; omega) .zero (by decide)
  exact ⟨t, ht, by simpa [Expr.eval] using et⟩

theorem interval_mem {a k : ℕ} (ha : a < R k * R k) (b n : ℕ) (hn : n ≤ a) :
    (n : ℤ) ∈ stage a b (k+6) := by
  obtain ⟨s, hs, he⟩ := interval ha n hn
  rw [← he]
  exact stage_mono _ _ hs (s.mem_stage a b)

end ShortGCD.ClosureDepth.Fast
