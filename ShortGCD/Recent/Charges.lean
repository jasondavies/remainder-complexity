module

public import ShortGCD.Recent.Process

@[expose] public section

/-! # Summable prices for affine probes on finitely many slots
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical


abbrev Coeff (w : ℕ) := Fin w → ℤ

variable {w : ℕ} {d : ℝ}

def mass (c : Coeff w) := ∑ i, |(c i : ℝ)|

lemma mass_nonneg (c : Coeff w) : 0 ≤ mass c := sum_nonneg (fun _ _ => abs_nonneg _)

lemma mass_coord (c : Coeff w) (i : Fin w) : |(c i : ℝ)| ≤ mass c :=
  single_le_sum (f:=fun i => |(c i : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)

def size (c : Coeff w) := max 1 (mass c)
def price (d : ℝ) (c : Coeff w) := d * log (size c)

theorem coord_count (T : Finset (Coeff w)) (n : ℕ)
    (h : ∀ c ∈ T, size c < 2*2^n) : (#T : ℝ) ≤ (5*2^n:ℝ)^w := by
  let J : ℤ := 2*2^n
  have hu : T ⊆ Fintype.piFinset (fun _ : Fin w => Icc (-J) J) := by
    intro c hc
    apply Fintype.mem_piFinset.mpr
    intro i
    have he : |(c i:ℝ)| ≤ (J:ℝ) := by
      simpa [J] using ((mass_coord c i).trans (le_max_right 1 _)).trans (h c hc).le
    have hi : |c i| ≤ J := by exact_mod_cast he
    exact mem_Icc.mpr (abs_le.mp hi)
  have he := card_le_card hu
  rw [Fintype.card_piFinset] at he
  simp only [Int.card_Icc,prod_const,card_univ,Fintype.card_fin] at he
  apply le_trans (Nat.cast_le.mpr he : (#T:ℝ) ≤ _)
  rw [Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hj : 0 ≤ J+1- -J := by unfold J; linarith [show (0:ℤ) ≤ 2^n by positivity]
  rw [←Int.cast_natCast,Int.toNat_of_nonneg hj]
  unfold J
  push_cast
  linarith [one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 2)]

def budget (w : ℕ) (d : ℝ) := max 1 (5^w * (1 - (2:ℝ)^((w:ℝ)-d))⁻¹)

theorem prices (hd : (w:ℝ) < d) : Bounded (price (w:=w) d) (budget w d) := by
  refine ⟨le_max_left _ _,fun S => le_trans ?_ (le_max_right _ _)⟩
  have hr : 0 < d := (Nat.cast_nonneg _).trans_lt hd
  apply dyadic _ size (by norm_num : (0:ℝ) < 1) (fun _ _ => le_max_left _ _)
    (by positivity) (by positivity) (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  intro n T _ ht
  simp only [one_mul] at ht
  apply le_trans (sum_le_card_nsmul _ _ (((2:ℝ)^n)^(-d)) ?_)
  · rw [nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (coord_count T n (fun c hc => (ht c hc).2))
      (by positivity))
    rw [mul_pow,←rpow_mul_natCast (by positivity),mul_comm ((w:ℝ)-d),
      rpow_natCast_mul (by positivity),sub_eq_add_neg,rpow_add (by positivity),rpow_natCast,mul_assoc]
  intro c hc
  rw [price,rpow_def_of_pos (by positivity),exp_le_exp,mul_neg,neg_le_neg_iff,mul_comm]
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (ht c hc).1) hr.le

abbrev Slot (w : ℕ) := Fin (w+1)
abbrev Layout (w : ℕ) := Slot w → Option (Slot w)
abbrev Op (w : ℕ) := Slot w × Slot w × Layout w
abbrev Command (w : ℕ) := Op w ⊕ (Slot w × Coeff w)

def fee (d : ℝ) (i : Command w) := i.elim (fun _ => 0) (fun p => price d p.2)

@[simp] lemma fee_call (d : ℝ) (i : Op w) : fee d (.inl i) = 0 := rfl
@[simp] lemma fee_probe (d : ℝ) (j : Slot w) (c : Coeff w) :
    fee d (.inr (j,c)) = price d c := rfl

def allowance (w : ℕ) (d : ℝ) : ℝ :=
  Fintype.card (Op w) + (w+1 : ℕ) * budget w d

theorem fees (hd : (w:ℝ) < d) : Bounded (fee (w:=w) d) (allowance w d) := by
  have hp := prices hd
  constructor
  · unfold allowance
    exact le_add_of_nonneg_of_le (Nat.cast_nonneg _)
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos w) hp.1)
  intro S
  let T := S.toRight.image Prod.snd
  have hu : S ⊆ (univ : Finset (Op w)).disjSum (univ ×ˢ T) := by
    rintro (o|⟨j,c⟩) hs
    · exact inl_mem_disjSum.mpr (mem_univ o)
    exact inr_mem_disjSum.mpr (mem_product.mpr ⟨mem_univ _,
      mem_image.mpr ⟨(j,c),by simpa,rfl⟩⟩)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => (exp_pos _).le))
  rw [sum_disjSum,sum_product]
  simp only [fee_call, neg_zero, exp_zero, sum_const, card_univ, nsmul_eq_mul, mul_one,
    fee_probe, Slot, Fintype.card_fin]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hp.2 _) (Nat.cast_nonneg _))

end ShortGCD.Recent
