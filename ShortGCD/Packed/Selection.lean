module

public import Mathlib

@[expose] public section

/-! # Selecting a single list that works for all slopes

If every test accepts a fraction at least 1/D of the candidates, a
list of at most D times the bit length of the number of tests suffices.
No independence is assumed between tests.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset

variable {α β : Type} [DecidableEq β] {D b : ℕ}
    {s : Finset α} {t : Finset β} {f : α → Finset β}

lemma most_hits (ht : t.Nonempty) (h : ∀ i ∈ s, f i ⊆ t ∧ #t ≤ D * #(f i)) :
    ∃ x ∈ t, #s ≤ D * #{i ∈ s | x ∈ f i} := by
  apply exists_le_of_sum_le (f:=fun _ => #s) (g:=fun x => D * #{i ∈ s | x ∈ f i}) ht
  calc
    _ = ∑ _ ∈ s, #t := by simp [mul_comm]
    _ ≤ ∑ i ∈ s, D * ∑ x ∈ t, if x ∈ f i then 1 else 0 := by
      apply sum_le_sum
      intro i hi
      rw [sum_boole, Nat.cast_id,
        show t.filter (· ∈ f i) = f i by
          ext x
          rw [mem_filter]
          exact and_iff_right_of_imp (fun hx => (h i hi).1 hx)]
      exact (h i hi).2
    _ = _ := by rw [← mul_sum, sum_comm, mul_sum]; simp

lemma reduce_tests (ht : t.Nonempty) (h : ∀ i ∈ s, f i ⊆ t ∧ #t ≤ D * #(f i)) (n : ℕ) :
    ∃ (l : Finset β) (r : Finset α), l ⊆ t ∧ #l ≤ n ∧ r ⊆ s ∧ (D+n) * #r ≤ D * #s ∧
      ∀ i ∈ s, i ∈ r ∨ ∃ x ∈ l, x ∈ f i := by
  induction n with
  | zero => exact ⟨∅,s,by simp⟩
  | succ n ih =>
    obtain ⟨l,r,hl,hn,hr,hbound,hcover⟩ := ih
    obtain ⟨x,hx,hx'⟩ := most_hits (s:=r) ht fun i hi => h i (hr hi)
    let u := r.filter (fun i => x ∉ f i)
    refine ⟨insert x l,u,insert_subset hx hl,(card_insert_le ..).trans (by omega),
      (filter_subset _ _).trans hr,?_,?_⟩
    · have hcard : #{i ∈ r | x ∈ f i} + #u = #r := card_filter_add_card_filter_not _
      have hu : #u ≤ #r := by omega
      nlinarith
    · intro i hi
      rcases hcover i hi with hu|⟨y,hy,hy'⟩
      · by_cases hin : x ∈ f i
        · exact .inr ⟨x,mem_insert_self ..,hin⟩
        · exact .inl (mem_filter.mpr ⟨hu,hin⟩)
      · exact .inr ⟨y,mem_insert_of_mem hy,hy'⟩

theorem select_list (ht : t.Nonempty) (hd : 0 < D)
    (h : ∀ i ∈ s, f i ⊆ t ∧ #t ≤ D * #(f i)) (hb : #s < 2^b) :
    ∃ l ⊆ t, #l ≤ D*b ∧ ∀ i ∈ s, ∃ x ∈ l, x ∈ f i := by
  induction b generalizing s with
  | zero =>
    have hs : s = ∅ := card_eq_zero.mp (by simpa using hb)
    exact ⟨∅,by simp [hs]⟩
  | succ b ih =>
    obtain ⟨l,r,hl,hn,hr,hbound,hcover⟩ := reduce_tests ht h D
    rw [pow_succ] at hb
    have hc : #r < 2^b := by
      have h₁ : D * (2 * #r) ≤ D * #s := by nlinarith
      have h₂ := Nat.le_of_mul_le_mul_left h₁ hd
      omega
    obtain ⟨v,hv,hv',hg⟩ := ih (s:=r) (fun i hi => h i (hr hi)) hc
    refine ⟨v ∪ l,union_subset hv hl,(card_union_le ..).trans ?_,?_⟩
    · rw [Nat.mul_succ]
      omega
    · intro i hi
      rcases hcover i hi with hu|⟨x,hx,hx'⟩
      · obtain ⟨x,hx,hx'⟩ := hg i hu
        exact ⟨x,mem_union_left _ hx,hx'⟩
      · exact ⟨x,mem_union_right _ hx,hx'⟩

end ShortGCD.Packed
