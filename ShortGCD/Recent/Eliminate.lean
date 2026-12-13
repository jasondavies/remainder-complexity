module

public import ShortGCD.Recent.Steps

@[expose] public section

/-! # Substitution with at most one large retained row
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical

variable {w : ℕ} {t A P m S : ℝ} {u : Store w} {o : Op w} {q : ℤ}
  {v : Row} {α : ℤ} {b : Coeff (w+1)}

structure Decomp (u : Store w) (o : Op w) (q : ℤ) (v : Row)
    (α : ℤ) (b : Coeff (w+1)) (S : ℝ) : Prop where
  form : v = α • outRow u o q + blend u b
  kept : ∀ i, b i ≠ 0 → ∃ j, o.2.2 j = some i
  bound : |(α:ℝ)| + mass b ≤ S

lemma Decomp.row : Decomp u o q (outRow u o q) 1 0 1 := by
  constructor
  · simp [blend]
  · simp
  · simp [mass]

lemma Decomp.from_blend {c : Coeff (w+1)}
    (hf : v = blend (update u o q) c) (hc : mass c ≤ S) :
    Decomp u o q v (group o.2.2 c none) (old o.2.2 c) S := by
  refine ⟨hf.trans (regroup ..),?_,(group_mass ..).trans hc⟩
  intro i hi
  by_contra! hn
  exact hi (old_zero _ _ _ hn)

lemma Decomp.nonneg (h : Decomp u o q v α b S) : 0 ≤ S :=
  (add_nonneg (abs_nonneg _) (mass_nonneg b)).trans h.bound

lemma Decomp.load_le (h : Decomp u o q v α b S) (s : Step t A u o q)
    (r : Ready t P m u) (hp : 0 < val t v) (hv : val t v < m) :
    load t u b ≤ (1+2*S)*A*val t (u o.2.1) := by
  let y := val t (u o.2.1)
  let z := outRow u o q
  have hy : 0 < y := r.live _
  have hu : y ≤ A*y := le_mul_of_one_le_left hy.le s.ge
  obtain ⟨j,hj⟩ := s.fits
  have ho : load t (drop u j) (drop b j) ≤ mass b * (A*y) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (drop_mass b j) (hy.le.trans hu))
    rw [mass,sum_mul]
    apply sum_le_sum
    intro i _
    by_cases he : b (j.succAbove i) = 0
    · simp [drop,he]
    exact mul_le_mul_of_nonneg_left
      (hj _ (Fin.succAbove_ne j i) (h.kept _ he)) (abs_nonneg _)
  have hb : |(b j:ℝ)| * val t (u j) ≤ A*y + |(α:ℝ)| * (A*y) + load t (drop u j) (drop b j) := by
    have hi := congrArg (val t) h.form
    rw [drop_blend _ _ j,eval_add,eval_add,eval_smul,eval_smul] at hi
    have he : (b j:ℝ)*val t (u j) = val t v - (α:ℝ)*val t z - val t (blend (drop u j) (drop b j)) :=
      by unfold z; linarith
    rw [←abs_of_pos (r.live j),←abs_mul,he]
    apply (abs_sub ..).trans
    refine add_le_add ((abs_sub ..).trans ?_) (eval_bound _ _ _ (fun _ => (r.live _).le))
    rw [abs_of_pos hp,abs_mul,abs_of_pos s.pos]
    exact add_le_add ((hv.le.trans (r.lower _)).trans hu)
      (mul_le_mul_of_nonneg_left (s.lt.le.trans hu) (abs_nonneg _))
  rw [load,Fin.sum_univ_succAbove _ j]
  change |(b j:ℝ)| * val t (u j) + load t (drop u j) (drop b j) ≤ (1+2*S)*A*y
  have he := mul_le_mul_of_nonneg_right h.bound (hy.le.trans hu)
  linarith [mul_nonneg (abs_nonneg (α:ℝ)) (hy.le.trans hu)]

lemma Decomp.alpha (h : Decomp u o q v α b S) (s : Step t A u o q)
    (r : Ready t P m u) (hp : 0 < val t v) (hv : val t v < m) (hd : D v < P*m) :
    |(α:ℝ)| * localScale t P u o q ≤ 2 * (1+S) * A * P := by
  have ht := r.positive
  have hn := h.nonneg
  have hy := r.live o.2.1
  have ha := s.Apos
  rcases le_total (D (outRow u o q) / val t (u o.2.1)) P with he|he
  · rw [localScale,baseScale,max_eq_left he]
    apply mul_le_mul_of_nonneg_right _ ht.le
    have hu := h.bound
    nlinarith [s.ge,mass_nonneg b]
  rw [localScale,baseScale,max_eq_right he,←mul_div_assoc,div_le_iff₀ hy]
  have hu : α • outRow u o q = v - blend u b := eq_sub_of_add_eq h.form.symm
  rw [←slope_smul,hu]
  have hm := mul_le_mul_of_nonneg_left
    ((r.lower o.2.1).trans (le_mul_of_one_le_left hy.le s.ge)) ht.le
  apply (slope_sub ..).trans
  apply le_trans (add_le_add (hd.le.trans hm) ((slope_blend b r.cap).trans
    (mul_le_mul_of_nonneg_left (h.load_le s r hp hv) ht.le)))
  exact le_of_eq (by ring)

/-- The coefficient of the divisor can be omitted in a probe. -/
lemma Decomp.probe (h : Decomp u o q v α b S) :
    ∃ (c : Coeff w) (p : ℤ), v = residual (blend (drop u o.2.1) c) (u o.2.1) p ∧
      mass c ≤ S := by
  let a := b + Pi.single o.1 α
  refine ⟨drop a o.2.1,α*q-a o.2.1,?_,?_⟩
  · have he := drop_blend u a o.2.1
    rw [residual,sub_smul,sub_sub_eq_add_sub,add_comm _ (a o.2.1 • _),←he]
    unfold a
    rw [blend_add,blend_single,h.form,outRow,residual,smul_sub,mul_smul]
    abel
  apply (drop_mass ..).trans ((mass_add ..).trans _)
  rw [mass_single,add_comm]
  exact h.bound

lemma Decomp.elim (h : Decomp u o q v α b S) :
    ∃ c : Coeff (w+1), v = blend u c ∧ mass c ≤ S + |(α:ℝ)| * |(q:ℝ)| := by
  refine ⟨b + Pi.single o.1 α + Pi.single o.2.1 (-(α*q)),?_,?_⟩
  · rw [blend_add,blend_add,blend_single,blend_single,h.form,outRow,residual,smul_sub,
      neg_smul,mul_smul]
    abel
  apply (mass_add ..).trans
  rw [mass_single,Int.cast_neg,abs_neg,Int.cast_mul,abs_mul]
  apply add_le_add_left
  apply (mass_add ..).trans
  rw [mass_single,add_comm]
  exact h.bound

/-- Substitution across this cut costs at most its unused forward
budget. The lower bound on the global minimum is needed only here. -/
theorem Decomp.extend (h : Decomp u o q v α b S) (s : Step t A u o q)
    (r : Ready t P m u) (hp : 0 < val t v) (hv : val t v < m) (hd : D v < P*m) :
    ∃ (c : Coeff (w+1)) (S' : ℝ), v = blend u c ∧ mass c ≤ S' ∧
      log (1+S') ≤ tax t P A u o q + log (1+S) := by
  obtain ⟨c,hc,he⟩ := h.elim
  rw [abs_of_pos s.qpos] at he
  refine ⟨c,_,hc,he,?_⟩
  have hn := h.nonneg
  have hq := s.qpos
  have ht := r.positive
  have ha := s.Apos
  rw [log_le_iff_le_exp (by positivity),exp_add,s.exp_tax r,exp_log (by positivity),
    div_mul_eq_mul_div,le_div_iff₀ (scale_pos r)]
  have h₁ := mul_le_mul_of_nonneg_right (h.alpha s r hp hv hd) hq.le
  have h₂ : localScale t P u o q ≤ 3*q*A*P := by
    apply (s.scale_le r).trans
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) s.ge) ht.le
  have h₃ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 1+S)
  linarith [show 0 < (q:ℝ)*A*P*(1+S) by positivity]

end ShortGCD.Recent
