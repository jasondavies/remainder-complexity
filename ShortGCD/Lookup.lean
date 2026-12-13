module

public import ShortGCD.SmallDepth

@[expose] public section

/-! # Lookup with double logarithmic arithmetic depth

Following Section 5 of van den Dries and Moschovakis, equality tests and conditionals
take the maximum arithmetic depth of their constituents. The size of the term
and its ordinary depth are unrestricted. A lookup table may depend on the
entire finite domain. No uniform program is asserted.
-/

namespace ShortGCD.ClosureDepth

/-- An equality true at n and false at every larger input. For n > 0, write
n = sq+r with s = ⌊√n⌋. Then (n+s-1-r)/s rounds down to q, but increasing
the input by even one raises the quotient. The terms for s, s-1-r and q
are constant above n. -/
theorem separator_of_digits {n h : ℕ}
    (digits : ∀ t : ℕ, t*t ≤ n → ∃ s : Expr, s.height ≤ h+2 ∧
      ∀ a : ℕ, t*t ≤ a → s.eval a = t) :
    ∃ p q : Expr, p.height ≤ h+4 ∧ q.height ≤ h+3 ∧ p.eval n = q.eval n ∧
      ∀ m : ℕ, n < m → p.eval m ≠ q.eval m := by
  by_cases hz : n = 0
  · subst n
    exact ⟨.input, .zero, by simp [Expr.height], by simp [Expr.height], rfl,
      fun _ h => h.ne'⟩
  let s := n.sqrt
  let r := n % s
  let u := s-1-r
  have hs : 0 < s := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hz)
  have hsq : s*s ≤ n := Nat.sqrt_le _
  have hr : r < s := Nat.mod_lt _ hs
  have hu : u ≤ s := by unfold u; omega
  have he : s*(n/s) + r = n := Nat.div_add_mod _ _
  have hd : n/s ≤ s+2 := by
    have hupper : n < (s+1)*(s+1) := Nat.lt_succ_sqrt _
    nlinarith [Nat.mul_le_mul_left s (show 1 ≤ s from hs), Nat.mul_div_le n s]
  let v := min (n/s) s
  have hv : v ≤ s := min_le_right _ _
  have hh : n/s - v ≤ 2 := by unfold v; omega
  obtain ⟨x, hx, ex⟩ := digits s hsq
  obtain ⟨y, hy, ey⟩ := digits u ((Nat.mul_self_le_mul_self hu).trans hsq)
  obtain ⟨z, hz', ez⟩ := digits v ((Nat.mul_self_le_mul_self hv).trans hsq)
  have tiny (d : ℕ) (h : d ≤ 2) : ∃ w : Expr, w.height ≤ 1 ∧ ∀ a, w.eval a = d := by
    interval_cases d
    · exact ⟨.zero, by decide, fun _ => rfl⟩
    · exact ⟨.one, by decide, fun _ => rfl⟩
    · exact ⟨.add .one .one, by decide, fun _ => rfl⟩
  obtain ⟨w, hw, ew⟩ := tiny _ hh
  let p := Expr.quot (.add .input y) x
  let q := Expr.add z w
  have pval (m : ℕ) (hm : n ≤ m) : p.eval m = (m+u)/s := by
    simp [p, Expr.eval, ex m (hsq.trans hm),
      ey m ((Nat.mul_self_le_mul_self hu).trans (hsq.trans hm)), hs.ne']
  have qval (m : ℕ) (hm : n ≤ m) : q.eval m = n/s := by
    unfold q
    rw [Expr.eval, ez m ((Nat.mul_self_le_mul_self hv).trans (hsq.trans hm)), ew m]
    exact Nat.add_sub_of_le (min_le_left _ _)
  refine ⟨p, q, by simp only [p, Expr.height]; omega, by simp only [q, Expr.height]; omega,
    ?_, fun m hm => ?_⟩
  · rw [pval n le_rfl, qval n le_rfl]
    apply Nat.div_eq_of_lt_le
    · exact (Nat.div_mul_le_self n s).trans (Nat.le_add_right _ _)
    · have hsum : r + u + 1 = s := by unfold u; omega
      nlinarith
  · rw [pval m hm.le, qval m hm.le]
    have hsum : r + u + 1 = s := by unfold u; omega
    have hlt : n/s + 1 ≤ (m+u)/s := (Nat.le_div_iff_mul_le hs).mpr (by nlinarith)
    omega


theorem separator {n k : ℕ} (hn : n < radix (k+1)) :
    ∃ p q : Expr, p.height ≤ 3*k+4 ∧ q.height ≤ 3*k+3 ∧ p.eval n = q.eval n ∧
      ∀ m : ℕ, n < m → p.eval m ≠ q.eval m := by
  apply separator_of_digits
  exact fun t ht => small_term k t (small_le_radix hn ht)

/-- Each test and leaf reads just one coordinate of the input. -/
inductive Lookup (ι : Type) where
  | leaf (i : ι) (s : Expr)
  | branch (i : ι) (s t : Expr) (yes no : Lookup ι)

variable {ι : Type}

def Lookup.eval (x : ι → ℕ) : Lookup ι → ℕ
  | .leaf i s => s.eval (x i)
  | .branch i s t yes no => if s.eval (x i) = t.eval (x i) then yes.eval x else no.eval x

def Lookup.arithDepth : Lookup ι → ℕ
  | .leaf _ s => s.height
  | .branch _ s t yes no => max (max s.height t.height) (max yes.arithDepth no.arithDepth)

/-- A separate expression for each entry suffices for one finite lookup term.
The overhead is a maximum with the depth of the equality tests. -/
theorem lookup_of_tests [Nonempty ι] (S : Finset (ι → ℕ)) (f : (ι → ℕ) → ℕ)
    (h d : ℕ)
    (tests : ∀ x ∈ S, ∀ i, ∃ p q : Expr, p.height ≤ h ∧ q.height ≤ h ∧
      p.eval (x i) = q.eval (x i) ∧ ∀ m : ℕ, x i < m → p.eval m ≠ q.eval m)
    (hf : ∀ x ∈ S, ∃ i, ∃ t : Expr, t.height ≤ d ∧ t.eval (x i) = f x) :
    ∃ t : Lookup ι, t.arithDepth ≤ max h d ∧ ∀ x ∈ S, t.eval x = f x := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ x ∈ S, ∃ y ∈ S, ∃ i, x i < y i
    · obtain ⟨x, hx, y, hy, i, hxy⟩ := h
      obtain ⟨p, q, hp, hq, he, hg⟩ := tests x hx i
      let P (z : ι → ℕ) := p.eval (z i) = q.eval (z i)
      have split (T : Finset (ι → ℕ)) (hT : T ⊂ S) :=
        ih T hT (fun z hz => tests z (hT.1 hz)) (fun z hz => hf z (hT.1 hz))
      obtain ⟨u, hu, eu⟩ := split (S.filter P)
        (Finset.filter_ssubset.mpr ⟨y, hy, hg _ hxy⟩)
      obtain ⟨v, hv, ev⟩ := split (S.filter (fun z => ¬P z))
        (Finset.filter_ssubset.mpr ⟨x, hx, not_not.mpr he⟩)
      refine ⟨.branch i p q u v, by simp only [Lookup.arithDepth]; omega, fun z hz => ?_⟩
      rw [Lookup.eval]
      split
      · exact eu _ (Finset.mem_filter.mpr ⟨hz, by assumption⟩)
      · exact ev _ (Finset.mem_filter.mpr ⟨hz, by assumption⟩)
    · push Not at h
      by_cases hS' : S.Nonempty
      · obtain ⟨x, hx⟩ := hS'
        obtain ⟨i, s, hs, he⟩ := hf x hx
        refine ⟨.leaf i s, hs.trans (le_max_right _ _), fun y hy => ?_⟩
        have hxy : x = y := funext fun j => le_antisymm (h y hy x hx j) (h x hx y hy j)
        subst y
        exact he
      · exact ⟨.leaf (Classical.arbitrary ι) .zero, Nat.zero_le _, fun y hy => (hS' ⟨y, hy⟩).elim⟩

theorem lookup_of_entries [Nonempty ι] (S : Finset (ι → ℕ)) (f : (ι → ℕ) → ℕ)
    (k d : ℕ) (hS : ∀ x ∈ S, ∀ i, x i < radix (k+1))
    (hf : ∀ x ∈ S, ∃ i, ∃ t : Expr, t.height ≤ d ∧ t.eval (x i) = f x) :
    ∃ t : Lookup ι, t.arithDepth ≤ max (3*k+4) d ∧ ∀ x ∈ S, t.eval x = f x := by
  refine lookup_of_tests S f _ _ ?_ hf
  intro x hx i
  obtain ⟨p, q, hp, hq, he, hg⟩ := separator (hS x hx i)
  exact ⟨p, q, hp, by omega, he, hg⟩

/-- Any finite table bounded by the largest coordinate admits double logarithmic
arithmetic depth. In particular this covers all predicates on positive inputs. -/
theorem lookup_bounded [Nonempty ι] (S : Finset (ι → ℕ)) (f : (ι → ℕ) → ℕ)
    (N : ℕ) (hS : ∀ x ∈ S, ∀ i, x i ≤ N)
    (hf : ∀ x ∈ S, ∃ i, f x ≤ x i) :
    ∃ t : Lookup ι, t.arithDepth ≤ 4 * levels N + 6 ∧ ∀ x ∈ S, t.eval x = f x := by
  have h (x) (hx : x ∈ S) (i : ι) := (hS x hx i).trans_lt (lt_radix_next N)
  have entries (x) (hx : x ∈ S) :
      ∃ i, ∃ t : Expr, t.height ≤ 4 * levels N + 6 ∧ t.eval (x i) = f x := by
    obtain ⟨i, hi⟩ := hf x hx
    exact Exists.intro i (interval_term (h x hx i) _ hi)
  obtain ⟨t, ht, he⟩ := lookup_of_entries S f _ _ h entries
  exact ⟨t, by omega, he⟩

/-- The sharper bound for arbitrary tables of divisors includes gcd tables. -/
theorem lookup_divisor [Nonempty ι] (S : Finset (ι → ℕ)) (f : (ι → ℕ) → ℕ)
    (N : ℕ) (hS : ∀ x ∈ S, ∀ i, x i ≤ N)
    (hf : ∀ x ∈ S, ∃ i, 0 < x i ∧ f x ∣ x i) :
    ∃ t : Lookup ι, t.arithDepth ≤ 3 * levels N + 4 ∧ ∀ x ∈ S, t.eval x = f x := by
  have h (x) (hx : x ∈ S) (i : ι) := (hS x hx i).trans_lt (lt_radix_next N)
  have entries (x) (hx : x ∈ S) :
      ∃ i, ∃ t : Expr, t.height ≤ 3 * levels N + 3 ∧ t.eval (x i) = f x := by
    obtain ⟨i, hi, hd⟩ := hf x hx
    exact ⟨i, divisor_term (h x hx i) hi hd⟩
  obtain ⟨t, ht, he⟩ := lookup_of_entries S f _ _ h entries
  exact ⟨t, by omega, he⟩

end ShortGCD.ClosureDepth
