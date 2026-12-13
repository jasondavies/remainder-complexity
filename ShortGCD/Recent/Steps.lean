module

public import ShortGCD.Recent.Linear

@[expose] public section

/-! # Traces with finite storage and integral affine probes
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical

abbrev Store (w : ℕ) := Slot w → Row

variable {w a b : ℕ}

def start (w : ℕ) : Store w :=
  fun i => if i = 0 then (1,0) else (0,1)

def outRow (u : Store w) (o : Op w) (q : ℤ) := residual (u o.1) (u o.2.1) q

def update (u : Store w) (o : Op w) (q : ℤ) : Store w :=
  place u (outRow u o q) o.2.2

def machine (w : ℕ) : Machine (Command w) (Store w) where
  lhs i u := i.elim (fun o => u o.1) (fun p => blend (drop u p.1) p.2)
  rhs i u := i.elim (fun o => u o.2.1) (fun p => u p.1)
  next i u q := i.elim (fun o => update u o q) (fun _ => u)

/-- At most one surviving old slot can be larger than A times
the divisor. An unfilled slot can always be assigned the output. -/
def Fits (t A : ℝ) (u : Store w) (o : Op w) :=
  ∃ j : Slot w, ∀ i : Slot w, i ≠ j → (∃ r, o.2.2 r = some i) →
    val t (u i) ≤ A * val t (u o.2.1)

structure Step (t A : ℝ) (u : Store w) (o : Op w) (q : ℤ) : Prop where
  quot : 1 ≤ q
  pos : 0 < val t (outRow u o q)
  lt : val t (outRow u o q) < val t (u o.2.1)
  ge : 1 ≤ A
  fits : Fits t A u o

/-- The global minimum is attained, even if the witness is no
longer in storage. The peak controls the witness and the live rows. -/
structure Ready (t P m : ℝ) (u : Store w) : Prop where
  pos : 0 < m
  lt : m < 1
  witness : ∃ v, val t v = m ∧ D v ≤ P * m
  lower : ∀ i, m ≤ val t (u i)
  cap : ∀ i, D (u i) ≤ P * val t (u i)

variable {t A P m : ℝ} {u : Store w} {o : Op w} {q : ℤ}

lemma Ready.initial (ht : 0 < t) (hu : t < 1) : Ready t (1/t) t (start w) := by
  refine ⟨ht,hu,⟨(0,1),by simp [val],by simp [D,ht.ne']⟩,?_,?_⟩
  · intro i
    unfold start
    split <;> simp [val,hu.le]
  intro i
  unfold start
  split <;> simp [D,val,ht.ne',ht.le]

lemma Ready.product (h : Ready t P m u) : 1 ≤ P*m := by
  obtain ⟨v,hv,hc⟩ := h.witness
  exact (D_lower (hv.symm ▸ h.pos) (hv.symm ▸ h.lt)).trans hc

lemma Ready.positive (h : Ready t P m u) : 0 < P :=
  pos_of_mul_pos_left (zero_lt_one.trans_le h.product) h.pos.le

lemma Ready.live (h : Ready t P m u) (j : Slot w) : 0 < val t (u j) :=
  h.pos.trans_le (h.lower _)

lemma Step.trial (s : Step t A u o q) (h : Ready t P m u) :
    Trial t P (u o.2.1) (outRow u o q) := ⟨s.pos,s.lt,h.cap _⟩

lemma Ready.next (h : Ready t P m u) (s : Step t A u o q) :
    Ready t (peak t P (outRow u o q)) (min m (val t (outRow u o q))) (update u o q) := by
  let z := outRow u o q
  have hp : P ≤ peak t P z := le_max_left _ _
  have hz : D z ≤ peak t P z * val t z := (div_le_iff₀ s.pos).mp (le_max_right _ _)
  refine ⟨lt_min h.pos s.pos,(min_le_left ..).trans_lt h.lt,?_,?_,?_⟩
  · rcases le_total m (val t z) with hm|hm
    · rw [min_eq_left hm]
      obtain ⟨v,hv,hc⟩ := h.witness
      exact ⟨_,hv,hc.trans (mul_le_mul_of_nonneg_right hp h.pos.le)⟩
    rw [min_eq_right hm]
    exact ⟨z,rfl,hz⟩
  · intro i
    unfold update place
    cases o.2.2 i with
    | none => exact min_le_right ..
    | some j => exact (min_le_left ..).trans (h.lower j)
  intro i
  unfold update place
  cases o.2.2 i with
  | none => exact hz
  | some j => exact (h.cap j).trans (mul_le_mul_of_nonneg_right hp (h.live j).le)

def toll (A : ℝ) (q : ℤ) := log ((q:ℝ) * A)

def localScale (t P : ℝ) (u : Store w) (o : Op w) (q : ℤ) :=
  baseScale t P (u o.2.1) (outRow u o q)

def tax (t P A : ℝ) (u : Store w) (o : Op w) (q : ℤ) :=
  log 8 + toll A q + log P - log (localScale t P u o q)

lemma Step.qreal (s : Step t A u o q) : 1 ≤ (q:ℝ) := by exact_mod_cast s.quot

lemma Step.qpos (s : Step t A u o q) : 0 < (q:ℝ) := zero_lt_one.trans_le s.qreal

lemma Step.Apos (s : Step t A u o q) : 0 < A := zero_lt_one.trans_le s.ge

lemma scale_pos (h : Ready t P m u) : 0 < localScale t P u o q :=
  h.positive.trans_le (le_max_left _ _)

lemma Step.scale_le (s : Step t A u o q) (h : Ready t P m u) :
    localScale t P u o q ≤ 3 * q * P := by
  have hp := h.positive
  have hy := h.live o.2.1
  have hq := s.qpos
  have hu : 1 + 2*(q:ℝ) ≤ 3*q := by linarith [s.qreal]
  have hx : val t (u o.1) ≤ val t (u o.2.1) + (q:ℝ) * val t (u o.2.1) := by
    have hh := s.lt
    rw [outRow,eval_residual] at hh
    linarith
  apply max_le
  · nlinarith [s.qreal]
  apply (div_le_iff₀ hy).mpr
  calc
    _ ≤ D (u o.1) + D (q • u o.2.1) := slope_sub ..
    _ ≤ P * (val t (u o.2.1) + q * val t (u o.2.1)) +
        q * (P * val t (u o.2.1)) := by
      rw [slope_smul,abs_of_pos hq]
      exact add_le_add ((h.cap _).trans (mul_le_mul_of_nonneg_left hx hp.le))
        (mul_le_mul_of_nonneg_left (h.cap _) hq.le)
    _ = (1 + 2*(q:ℝ)) * P * val t (u o.2.1) := by ring
    _ ≤ _ := by gcongr

lemma Step.exp_tax (s : Step t A u o q) (h : Ready t P m u) :
    exp (tax t P A u o q) = 8 * (q * A) * P / localScale t P u o q := by
  rw [tax,toll,exp_sub,exp_add,exp_add,exp_log (by norm_num),
    exp_log (mul_pos s.qpos s.Apos),exp_log h.positive,exp_log (scale_pos h)]

lemma Step.tax_nonneg (s : Step t A u o q) (h : Ready t P m u) :
    0 ≤ tax t P A u o q := by
  rw [←exp_le_exp,exp_zero,s.exp_tax h,one_le_div (scale_pos h)]
  apply (s.scale_le h).trans
  have hp := h.positive
  have hq := s.qpos
  exact mul_le_mul_of_nonneg_right (by nlinarith [s.ge]) hp.le

end ShortGCD.Recent
