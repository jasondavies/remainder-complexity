module

public import ShortGCD.Pivot.Distinct

@[expose] public section

/-! # Counting integers coprime to a modulus in short intervals
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

variable {p n m w : ℕ} {P : Finset ℕ}

def clear (P : Finset ℕ) (i : ℕ) := ∀ p ∈ P, ¬p ∣ i

/-- Positive integers through n avoiding the indicated primes. -/
def free (P : Finset ℕ) (n : ℕ) := (Icc 1 n).filter (clear P)

def density (P : Finset ℕ) := ∏ p ∈ P, ((1:ℝ) - (p:ℝ)⁻¹)

lemma mem_free {i : ℕ} : i ∈ free P n ↔ 0 < i ∧ i ≤ n ∧ clear P i := by
  simp [free, and_assoc, Nat.succ_le_iff]

lemma free_decompose (hp : Nat.Prime p) (he : p ∉ P)
    (hP : ∀ q ∈ P, Nat.Prime q) :
    #(free (insert p P) n) + #(free P (n/p)) = #(free P n) := by
  have hh : free (insert p P) n = (free P n).filter fun i => ¬p ∣ i := by
    ext i
    simp only [mem_filter,mem_free,clear,forall_mem_insert]
    tauto
  have hf : (free P n).filter (fun i => p ∣ i) = (free P (n/p)).image (fun i => p*i) := by
    ext i
    rw [mem_filter,mem_image,mem_free]
    constructor
    · rintro ⟨⟨hi,hn,hs⟩,j,rfl⟩
      refine ⟨j,mem_free.mpr ⟨Nat.pos_of_mul_pos_left hi,?_,?_⟩,rfl⟩
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])
      · exact fun q hq h => hs q hq (dvd_mul_of_dvd_right h _)
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨hl,hu,ha⟩ := mem_free.mp hj
      refine ⟨⟨Nat.mul_pos hp.pos hl, (mul_comm p j).trans_le ((Nat.le_div_iff_mul_le hp.pos).mp hu),?_⟩,dvd_mul_right ..⟩
      intro q hq hm
      have hne : q ≠ p := fun h => he (h ▸ hq)
      exact ha q hq (((hP q hq).dvd_mul.mp hm).resolve_left
        fun h => hne (Nat.prime_dvd_prime_iff_eq (hP q hq) hp |>.mp h))
  have hc := card_filter_add_card_filter_not (s:=free P n) (fun i => p ∣ i)
  rw [hh,← hc,hf,card_image_of_injective _ (mul_right_injective₀ hp.pos.ne'),add_comm]

lemma density_range (hP : ∀ p ∈ P, Nat.Prime p) :
    0 ≤ density P ∧ density P ≤ 1 := by
  have h (p) (hp : p ∈ P) : 0 ≤ (1:ℝ)-(p:ℝ)⁻¹ := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by exact_mod_cast (hP p hp).pos))
  refine ⟨prod_nonneg h,?_⟩
  induction P using Finset.induction_on with
  | empty => simp [density]
  | @insert p P he ih =>
    rw [density,prod_insert he]
    apply le_trans (mul_le_of_le_one_left _ (sub_le_self _ (by positivity)))
    · exact ih (fun _ hh => hP _ (mem_insert_of_mem hh)) (fun _ hh => h _ (mem_insert_of_mem hh))
    exact prod_nonneg (fun q hq => h q (mem_insert_of_mem hq))

theorem free_bounds (hP : ∀ p ∈ P, Nat.Prime p) (n : ℕ) :
    |(#(free P n):ℝ) - n*density P| ≤ 2^#P - 1 := by
  induction P using Finset.induction_on generalizing n with
  | empty =>
    have : free ∅ n = Icc 1 n := by ext i; simp [mem_free,clear,Nat.succ_le_iff]
    simp [this,density]
  | @insert p P he ih =>
    have hp := hP _ (mem_insert_self ..)
    have h (q) (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
    have hh : (#(free (insert p P) n):ℝ) + #(free P (n/p)) = #(free P n) := by
      exact_mod_cast free_decompose hp he h
    have ha : (n:ℝ)/p - 1 ≤ (n/p:ℕ) := by
      rw [sub_le_iff_le_add,div_le_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)]
      exact_mod_cast (by rw [mul_comm]; exact (Nat.lt_mul_div_succ n hp.pos).le :
        n ≤ (n/p+1)*p)
    have hu : ((n/p:ℕ):ℝ) ≤ (n:ℝ)/p := Nat.cast_div_le
    obtain ⟨hd,hd'⟩ := density_range h
    have h₀ := mul_le_mul_of_nonneg_right ha hd
    have h₁ := mul_le_mul_of_nonneg_right hu hd
    have hl : density (insert p P) = (1-(p:ℝ)⁻¹) * density P := prod_insert he
    have hn := abs_le.mp (ih h n)
    have hm := abs_le.mp (ih h (n/p))
    rw [hl,card_insert_of_notMem he,pow_succ,abs_le]
    rw [div_eq_mul_inv] at h₀ h₁
    constructor <;> linarith


lemma density_lower (hP : ∀ p ∈ P, Nat.Prime p) : 1 ≤ (#P+1:ℝ)*density P := by
  induction P using strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl|hn
    · simp [density]
    let p := P.max' hn
    have hp : p ∈ P := max'_mem ..
    have hl := (hP _ hp).two_le
    have hu : #P+1 ≤ p := by
      have hs : P ⊆ Icc 2 p := fun q hq => mem_Icc.mpr ⟨(hP _ hq).two_le,le_max' P q hq⟩
      have := card_le_card hs
      rw [Nat.card_Icc] at this
      omega
    have hz (q) (hq : q ∈ P.erase p) := hP _ (mem_of_mem_erase hq)
    have he := ih _ (erase_ssubset hp) hz
    have h₀ : (#(P.erase p):ℝ)+1 = (#P:ℝ) := by
      exact_mod_cast card_erase_add_one hp
    rw [h₀] at he
    have hh : density P = (1-(p:ℝ)⁻¹)*density (P.erase p) := by
      exact (mul_prod_erase _ _ hp).symm
    rw [hh,← mul_assoc]
    apply he.trans
    refine mul_le_mul_of_nonneg_right ?_ (density_range hz).1
    have hb : (#P+1:ℝ)*(p:ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv,div_le_one (by positivity)]
      exact_mod_cast hu
    linarith

end ShortGCD.Pivot
