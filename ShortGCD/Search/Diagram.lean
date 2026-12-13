module

public import ShortGCD.Residues.CRT

@[expose] public section

/-! # Realizing finite tables of strict remainders

Index positive labels in decreasing order. For each pair `i < j`,
prescribe any label of index `R i j > j` as the remainder.
An index past the end of the table prescribes the unit instead.
The table may have arbitrary collisions between its outputs.
We realize it using pairwise coprime labels above any given bound.
-/

namespace ShortGCD.Search

variable {R : ℕ → ℕ → ℕ} {B N i j t : ℕ} {E : ℕ → ℕ}

/-- All equations among labels in the interval `[t,N]`. -/
structure Diagram (R : ℕ → ℕ → ℕ) (B N t : ℕ) (E : ℕ → ℕ) : Prop where
  large : ∀ {i}, t ≤ i → i ≤ N → B+1 < E i
  order : ∀ {i j}, t ≤ i → i < j → j ≤ N → E j < E i
  cop : ∀ {i j}, t ≤ i → i < j → j ≤ N → Nat.Coprime (E i) (E j)
  rem : ∀ {i j}, t ≤ i → i < j → j ≤ N → E i % E j =
    if R i j ≤ N then E (R i j) else 1

lemma Diagram.next (h : Diagram R B N (t+1) E)
    (hr : ∀ i j, i < j → j ≤ N → j < R i j) :
    ∃ p > max (B+1) (E (t+1)), ∀ j, t < j → j ≤ N →
      Nat.Coprime p (E j) ∧ p % E j = if R t j ≤ N then E (R t j) else 1 := by
  let M (j : ℕ) := if t < j then E j else 1
  let A (j : ℕ) := if R t j ≤ N then E (R t j) else 1
  have hp (j) (hj : j ≤ N) : 0 < M j := by
    unfold M
    split
    · exact lt_trans (by omega) (h.large (by omega) hj)
    · exact Nat.one_pos
  have hc (i) (hi : i ≤ N) (j) (hj : j ≤ N) (hne : i ≠ j) : Nat.Coprime (M i) (M j) := by
    unfold M
    split_ifs <;> try simp
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact h.cop (by omega) hlt hj
    · exact (h.cop (by omega) hlt hi).symm
  obtain ⟨p,hp',hpA⟩ := Residues.large_crt A M (max (B+1) (E (t+1))) N hp hc
  refine ⟨p,hp',fun j hj hjN => ?_⟩
  have hm : p ≡ A j [MOD E j] := by simpa only [M,ite_eq_left hj] using hpA j hjN
  have ha : A j < E j ∧ Nat.Coprime (A j) (E j) := by
    unfold A
    split
    next hh =>
      exact ⟨h.order hj (hr _ _ hj hjN) hh,(h.cop hj (hr _ _ hj hjN) hh).symm⟩
    next =>
      have := h.large hj hjN
      exact ⟨by omega,by simp⟩
  exact ⟨by rw [Nat.coprime_iff_gcd_eq_one,hm.gcd_eq,ha.2.gcd_eq_one],
    Eq.trans hm (Nat.mod_eq_of_lt ha.1)⟩

lemma Diagram.extend (h : Diagram R B N (t+1) E)
    (hr : ∀ i j, i < j → j ≤ N → j < R i j) :
    ∃ E', Diagram R B N t E' ∧ ∀ i, t < i → E' i = E i := by
  obtain ⟨p,hp,hp'⟩ := h.next hr
  let E' (i : ℕ) := if i = t then p else E i
  have he : E' t = p := by simp [E']
  have ho (i) (hi : t < i) : E' i = E i := ite_eq_right hi.ne'
  refine ⟨E',⟨?_,?_,?_,?_⟩,ho⟩
  · intro i hi hiN
    rcases hi.eq_or_lt with rfl|hlt
    · rw [he]; omega
    rw [ho i hlt]
    exact h.large hlt hiN
  · intro i j hi hij hj
    rw [ho j (hi.trans_lt hij)]
    rcases hi.eq_or_lt with rfl|hlt
    · rw [he]
      have h0 : E (t+1) < p := by omega
      rcases (show t+1 ≤ j from hij).eq_or_lt with rfl|he'
      · exact h0
      exact (h.order le_rfl he' hj).trans h0
    rw [ho i hlt]
    exact h.order hlt hij hj
  · intro i j hi hij hj
    rw [ho j (hi.trans_lt hij)]
    rcases hi.eq_or_lt with rfl|hlt
    · rw [he]
      exact (hp' j hij hj).1
    rw [ho i hlt]
    exact h.cop hlt hij hj
  · intro i j hi hij hj
    rw [ho j (hi.trans_lt hij),ho _ ((hi.trans_lt hij).trans (hr _ _ hij hj))]
    rcases hi.eq_or_lt with rfl|hlt
    · rw [he]
      exact (hp' j hij hj).2
    rw [ho i hlt]
    exact h.rem hlt hij hj

/-- Any finite table of strict remainders with a consistent size order
can be represented over the positive integers. -/
theorem realize (B N : ℕ) (R : ℕ → ℕ → ℕ)
    (hr : ∀ i j, i < j → j ≤ N → j < R i j) :
    ∃ E, Diagram R B N 0 E := by
  have aux (t : ℕ) (ht : t ≤ N+1) : ∃ E, Diagram R B N t E := by
    induction ht using Nat.decreasingInduction with
    | self => exact ⟨fun _ => 0,by constructor <;> intros <;> omega⟩
    | of_succ i _ ih =>
      obtain ⟨E,h⟩ := ih
      obtain ⟨E',he,_⟩ := h.extend hr
      exact ⟨E',he⟩
  exact aux _ (Nat.zero_le _)

end ShortGCD.Search
