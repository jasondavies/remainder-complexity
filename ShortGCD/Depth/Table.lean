module

public import ShortGCD.Depth.Interval
public import ShortGCD.Lookup

@[expose] public section

/-! # From individual expressions to finite decision tables

The bound for a whole table is the maximum of the arithmetic depths
of its tests and its leaf terms. The tree's ordinary depth is unrestricted.
-/

namespace ShortGCD.ClosureDepth

variable {ι : Type}

/-- An evaluation follows one path to a leaf. -/
theorem Lookup.leaf_witness (t : Lookup ι) (x : ι → ℕ) :
    ∃ i, ∃ s : Expr, s.height ≤ t.arithDepth ∧ s.eval (x i) = t.eval x := by
  induction t with
  | leaf i s => exact ⟨i, s, le_rfl, rfl⟩
  | branch i s u p q ihp ihq =>
    simp only [arithDepth, eval]
    split
    · obtain ⟨j, v, hv, ev⟩ := ihp
      exact ⟨j, v, by omega, ev⟩
    · obtain ⟨j, v, hv, ev⟩ := ihq
      exact ⟨j, v, by omega, ev⟩

namespace Fast

variable [Nonempty ι] {N k : ℕ}

/-- No assumption on the values taken by a test below n. -/
theorem separate {n : ℕ} (hn : n < R k * R k) :
    ∃ p q : Expr, p.height ≤ k+4 ∧ q.height ≤ k+3 ∧ p.eval n = q.eval n ∧
      ∀ m : ℕ, n < m → p.eval m ≠ q.eval m := by
  apply separator_of_digits
  exact fun t ht => digit k t (small hn ht)

theorem table (S : Finset (ι → ℕ)) (f : (ι → ℕ) → ℕ) (d : ℕ)
    (hk : N < R k * R k) (hS : ∀ x ∈ S, ∀ i, x i ≤ N)
    (hf : ∀ x ∈ S, ∃ i, ∃ t : Expr, t.height ≤ d ∧ t.eval (x i) = f x) :
    ∃ t : Lookup ι, t.arithDepth ≤ max (k+4) d ∧ ∀ x ∈ S, t.eval x = f x := by
  refine lookup_of_tests S f _ _ ?_ hf
  intro x hx i
  obtain ⟨p, q, hp, hq, he, hg⟩ := separate ((hS x hx i).trans_lt hk)
  exact ⟨p, q, hp, by omega, he, hg⟩

theorem bounded (S : Finset (ι → ℕ)) (f : (ι → ℕ) → ℕ)
    (hk : N < R k * R k) (hS : ∀ x ∈ S, ∀ i, x i ≤ N)
    (hf : ∀ x ∈ S, ∃ i, f x ≤ x i) :
    ∃ t : Lookup ι, t.arithDepth ≤ k+6 ∧ ∀ x ∈ S, t.eval x = f x := by
  have entries (x) (hx : x ∈ S) :
      ∃ i, ∃ t : Expr, t.height ≤ k+6 ∧ t.eval (x i) = f x := by
    obtain ⟨i, hi⟩ := hf x hx
    exact ⟨i, interval ((hS x hx i).trans_lt hk) _ hi⟩
  obtain ⟨t, ht, et⟩ := table S f _ hk hS entries
  exact ⟨t, by omega, et⟩

theorem divisors (S : Finset (ι → ℕ)) (f : (ι → ℕ) → ℕ)
    (hk : N < R k * R k) (hS : ∀ x ∈ S, ∀ i, x i ≤ N)
    (hf : ∀ x ∈ S, ∃ i, 0 < x i ∧ f x ∣ x i) :
    ∃ t : Lookup ι, t.arithDepth ≤ k+4 ∧ ∀ x ∈ S, t.eval x = f x := by
  have entries (x) (hx : x ∈ S) :
      ∃ i, ∃ t : Expr, t.height ≤ k+3 ∧ t.eval (x i) = f x := by
    obtain ⟨i, hi, hd⟩ := hf x hx
    exact ⟨i, divisor ((hS x hx i).trans_lt hk) hi hd⟩
  obtain ⟨t, ht, et⟩ := table S f _ hk hS entries
  exact ⟨t, by omega, et⟩

theorem predicates (S : Finset (ι → ℕ)) (f : (ι → ℕ) → ℕ)
    (hk : N < R k * R k) (hS : ∀ x ∈ S, ∀ i, x i ≤ N)
    (hf : ∀ x ∈ S, f x ≤ 1) :
    ∃ t : Lookup ι, t.arithDepth ≤ k+4 ∧ ∀ x ∈ S, t.eval x = f x := by
  rw [← max_self (k+4)]
  refine table S f _ hk hS ?_
  intro x hx
  refine ⟨Classical.arbitrary ι, ?_⟩
  rcases (hf x hx).eq_or_lt with h | h
  · exact ⟨.one, by simp [Expr.height], h.symm⟩
  · exact ⟨.zero, by simp [Expr.height], by simp [Expr.eval]; omega⟩

end Fast
end ShortGCD.ClosureDepth
