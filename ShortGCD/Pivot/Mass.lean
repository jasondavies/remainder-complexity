module

public import ShortGCD.Packed.Prime

@[expose] public section

/-! # Finite weights for the integer quotients
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

variable {a b γ : ℝ} {m n : ℕ}

def down (a : ℝ) (n : ℕ) : ℝ := (n:ℝ) ^ (-a)

lemma down_nn (a : ℝ) (n : ℕ) : 0 ≤ down a n := by unfold down; positivity

lemma down_pos (a : ℝ) (h : 0 < n) : 0 < down a n := by unfold down; positivity

lemma down_mul (a : ℝ) (m n : ℕ) :
    down a (m*n) = down a m * down a n := by
  simp only [down,Nat.cast_mul,mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

lemma down_anti (ha : 0 ≤ a) (hm : 0 < m) (h : m ≤ n) : down a n ≤ down a m :=
  rpow_le_rpow_of_nonpos (by exact_mod_cast hm : (0:ℝ) < m)
    (by exact_mod_cast h) (neg_nonpos.mpr ha)

lemma down_add (hm : 0 < m) (a b : ℝ) :
    down (a+b) m = down a m * down b m := by
  simp only [down,neg_add,rpow_add (by positivity : (0:ℝ) < m)]

lemma down_cancel (a : ℝ) (m : ℕ) (hm : 0 < m) :
    (m:ℝ)^a * down a m = 1 := by
  rw [down,← rpow_add (by positivity),add_neg_cancel,rpow_zero]

lemma down_one (n : ℕ) : down 1 n = (n:ℝ)⁻¹ := by rw [down,rpow_neg (by positivity),rpow_one]

lemma price (h : 0 < γ) (h' : γ ≤ 1) :
    1 ≤ 4 / γ * (1-down γ 2) := by
  have ht := Real.log_two_gt_d9
  have hl : γ/2 ≤ γ*log 2 := by nlinarith
  have h₁ : 1 + γ/2 ≤ (2:ℝ)^γ := by
    rw [rpow_def_of_pos (by norm_num)]
    linarith [Real.add_one_le_exp (log 2 * γ)]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (down_nn γ 2)
  have he : (2:ℝ)^γ * down γ 2 = 1 := by simpa using down_cancel γ 2 (by decide)
  rw [he] at h₂
  rw [div_mul_eq_mul_div,le_div_iff₀ h]
  nlinarith [mul_nonneg (show 0 ≤ 1-γ by linarith) (show 0 ≤ 1-down γ 2 by
    nlinarith [mul_nonneg h.le (down_nn γ 2)])]

private lemma bands (h : 0 < γ) (h' : γ ≤ 1) (n : ℕ) :
    ∑ i ∈ Ico 1 (2^n), down (1+γ) i ≤ 4/γ * (1-down γ (2^n)) := by
  induction n with
  | zero => simp [down]
  | succ n ih =>
    rw [pow_succ,down_mul]
    have h₂ : 0 < 2^n := by positivity
    have h₃ : 2^n ≤ 2^n*2 := by omega
    have hc : ∑ i ∈ Ico (2^n) (2^n*2), down (1+γ) i ≤ down γ (2^n) := by
      calc
        _ ≤ ∑ _ ∈ Ico (2^n) (2^n*2), down (1+γ) (2^n) :=
          sum_le_sum fun i hi => down_anti (by positivity) h₂ (mem_Ico.mp hi).1
        _ = _ := by
          rw [sum_const,Nat.card_Ico,show 2^n*2-2^n = 2^n by omega,nsmul_eq_mul,
            down_add h₂,down_one,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    rw [← sum_Ico_consecutive _ (show 1 ≤ 2^n by omega) h₃]
    linarith [mul_le_mul_of_nonneg_left (price h h') (down_nn γ (2^n))]

theorem weight_sum (h : 0 < γ) (h' : γ ≤ 1) (S : Finset ℕ)
    (hs : ∀ i ∈ S, 0 < i) : ∑ i ∈ S, down (1+γ) i ≤ 4/γ := by
  let n := S.sup id
  have hi : S ⊆ Ico 1 (2^n) := fun i him => mem_Ico.mpr ⟨hs i him,
    (show i ≤ n from le_sup (f:=id) him).trans_lt Nat.lt_two_pow_self⟩
  exact (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => down_nn ..)).trans
    ((bands h h' n).trans (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (down_nn ..))))

/-- The sum bound is uniform in the range of quotients. -/
lemma weight_inj {α : Type} {S : Finset α} {f : α → ℝ} {C : ℝ}
    (h : 0 < γ) (h' : γ ≤ 1) (hc : 0 ≤ C) (r : α → ℕ)
    (hr : ∀ x ∈ S, 0 < r x) (hi : Set.InjOn r S)
    (hf : ∀ x ∈ S, f x ≤ down (1+γ) (r x) * C) :
    ∑ x ∈ S, f x ≤ (4/γ) * C := by
  refine (sum_le_sum hf).trans ?_
  rw [← sum_mul,← sum_image hi]
  refine mul_le_mul_of_nonneg_right (weight_sum h h' _ ?_) hc
  intro i hi
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  exact hr u hu

/-- Sum over a family of possibly overlapping finite covers. -/
lemma cover_sum {α β : Type} {S : Finset α} {T : Finset β} {f : α → ℝ} {g : β → ℝ}
    (P : α → β → Prop) (hf : ∀ x ∈ S, 0 ≤ f x)
    (h : ∀ x ∈ S, ∃ y ∈ T, P x y)
    (hb : ∀ y ∈ T, ∀ U ⊆ S, (∀ x ∈ U, P x y) → ∑ x ∈ U, f x ≤ g y) :
    ∑ x ∈ S, f x ≤ ∑ y ∈ T, g y := by
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ T, if P x y then f x else 0 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨y,hy,hp⟩ := h x hx
      exact (le_of_eq (ite_eq_left hp).symm).trans (single_le_sum
        (f:=fun y => if P x y then f x else 0) (fun _ _ => by
          split <;> first | exact hf x hx | exact le_rfl) hy)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun y hy => ?_
      rw [← sum_filter]
      exact hb y hy _ (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)

end ShortGCD.Pivot
