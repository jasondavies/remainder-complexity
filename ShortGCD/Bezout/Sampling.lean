module

public import ShortGCD.Packed.Selection

@[expose] public section

/-! # A finite simultaneous guarantee for independent draws
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

variable {α β : Type} {D k t m b n L s : ℕ}

/-- All sequences of length k taken from the same finite set. -/
def draws (U : Finset α) (k : ℕ) := Fintype.piFinset (fun _ : Fin k => U)

lemma mem_draws {U : Finset α} {r : Fin k → α} :
    r ∈ draws U k ↔ ∀ i, r i ∈ U := Fintype.mem_piFinset

lemma card_draws (U : Finset α) (k : ℕ) : #(draws U k) = (#U)^k := by
  simp only [draws,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]

lemma decay {x y : ℕ} (hd : 0 < D) (h : (D+1)*y ≤ D*x) (t : ℕ) :
    2^t*y^(D*t) ≤ x^(D*t) := by
  have hs (k : ℕ) : (D+k)*y^k ≤ D*x^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hl : y ≤ x := Nat.le_of_mul_le_mul_left (by nlinarith : D*y ≤ D*x) hd
      rw [pow_succ,pow_succ]
      calc
        _ = ((D+1)*y+k*y)*y^k := by ring
        _ ≤ (D*x+k*x)*y^k := Nat.mul_le_mul_right _ (Nat.add_le_add h (Nat.mul_le_mul_left _ hl))
        _ = ((D+k)*y^k)*x := by ring
        _ ≤ _ := (Nat.mul_le_mul_right _ ih).trans_eq (by ring)
  have he : 2*y^D ≤ x^D := Nat.le_of_mul_le_mul_left (by nlinarith [hs D]) hd
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left he t

/-- The table misses one or more of the required test sets. -/
def misses (B : Finset β) (f : β → Finset α) (r : Fin k → α) :=
  ∃ j ∈ B, ∀ i, r i ∉ f j

/-- Pointwise density gives a simultaneous estimate, with no independence
between the test sets. Only the entries of the random table are independent. -/
theorem sampling {U : Finset α} {B : Finset β} {f : β → Finset α}
    (hd : 0 < D) (hb : #B ≤ 2^b) (hf : ∀ j ∈ B, f j ⊆ U ∧ #U ≤ D*#(f j)) (s : ℕ) :
    2^s * #{r ∈ draws U (D*(b+s)) | misses B f r} ≤ #(draws U (D*(b+s))) := by
  let k := D*(b+s)
  let bad := fun j => draws (U \ f j) k
  have h₁ : {r ∈ draws U k | misses B f r} ⊆ B.biUnion bad := by
    intro r hr
    obtain ⟨ht,j,hj,h⟩ := mem_filter.mp hr
    exact mem_biUnion.mpr ⟨j,hj,mem_draws.mpr fun i => mem_sdiff.mpr ⟨mem_draws.mp ht i,h i⟩⟩
  have h₂ (j : β) (hj : j ∈ B) : 2^(b+s) * #(bad j) ≤ #(draws U k) := by
    obtain ⟨ha,he⟩ := hf j hj
    have hm := card_sdiff_add_card_eq_card ha
    have h₃ : (D+1)*#(U \ f j) ≤ D*#U := by nlinarith
    rw [show bad j = draws (U \ f j) k from rfl,card_draws,card_draws]
    exact decay hd h₃ _
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^b)
  rw [← mul_assoc,← pow_add]
  calc
    _ ≤ 2^(b+s)*(∑ j ∈ B, #(bad j)) :=
      Nat.mul_le_mul_left _ ((card_le_card h₁).trans card_biUnion_le)
    _ = ∑ j ∈ B, 2^(b+s)*#(bad j) := by rw [mul_sum]
    _ ≤ ∑ _ ∈ B, #(draws U k) := sum_le_sum h₂
    _ = #B * #(draws U k) := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    _ ≤ _ := Nat.mul_le_mul_right _ hb

end ShortGCD.Bezout
