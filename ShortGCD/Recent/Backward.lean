module

public import ShortGCD.Recent.Receipt

@[expose] public section

/-! # Backward certificates and historical minima
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical

variable {w a n : ℕ} {t P A d S m η L Γ E : ℝ} {u : Store w}
  {o : Op w} {q : ℤ} {v : Row} {α : ℤ} {b : Coeff (w+1)}

/-- E can be any upper bound for the prefix excess, in natural units.
The run retains both its true peak and its minimum, even past cutoff. -/
inductive Trace (w : ℕ) (t η E : ℝ) : ℕ → Store w → ℝ → ℝ → ℝ → ℝ → Prop
  | init (ht : 0 < t) (hu : t < 1) : Trace w t η E 0 (start w) (1/t) t 0 0
  | more {n : ℕ} {u : Store w} {P A m L Γ : ℝ} {o : Op w} {q : ℤ}
      (prev : Trace w t η E n u P m L Γ)
      (s : Step t A u o q) (budget : L + toll A q ≤ (2+η)*(-log m) + E) :
      Trace w t η E (n+1) (update u o q) (peak t P (outRow u o q))
        (min m (val t (outRow u o q))) (L + toll A q) (Γ + tax t P A u o q)

lemma Trace.ready (h : Trace w t η E n u P m L Γ) : Ready t P m u := by
  induction h with
  | init ht hu => exact Ready.initial ht hu
  | more _ s _ ih => exact ih.next s

def credit (n : ℕ) (Γ : ℝ) := n*log 2 + Γ

structure Back (a : ℕ) (t d : ℝ) (u : Store w) (P m : ℝ) (n : ℕ) (Γ : ℝ) : Prop where
  main : Receipt a t d u P m (2*n) (credit n Γ)
  extra : ∀ {v c S}, v = blend u c → mass c ≤ S →
    0 < val t v → val t v < m → D v < P*m → D v/val t v < a →
    Receipt a t d u (peak t P v) (val t v) (2*n) (credit n Γ + log (1+S) - log 2)

lemma Back.initial (a w : ℕ) (d : ℝ) (ht : 0 < t) (hu : t < 1) :
    Back a t d (start w) (1/t) t 0 0 := by
  constructor
  · simpa [credit] using Receipt.first a w t d
  intro v _ _ _ _ hp hv hd _
  exact ((D_lower hp (hv.trans hu)).not_gt (by simpa [ht.ne'] using hd)).elim

lemma Back.cross (hd : 0 ≤ d) (h : Back a t d u P m n Γ) (r : Ready t P m u)
    (s : Step t A u o q) (hc : peak t P (outRow u o q) < a)
    (f : Decomp u o q v α b S)
    (hp : 0 < val t v) (hv : val t v < m) (ha : D v/val t v < a) :
    Receipt a t d (update u o q) (peak t (peak t P (outRow u o q)) v)
      (val t v) (2*(n+1)) (credit (n+1) (Γ + tax t P A u o q) + log (1+S) - log 2) := by
  rcases lt_or_ge (D v) (P*m) with hj|hj
  · obtain ⟨c,S',he,hs,hb⟩ := f.extend s r hp hv hj
    have hh := h.extra he hs hp hv hj ha
    apply (after_probe hh s r hc ha).weaken hd (by omega)
    unfold credit
    push_cast
    linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  obtain ⟨c,p,he,hs⟩ := f.probe
  have hh := h.main.probe hd r hp hv hj (max_lt ((le_max_left ..).trans_lt hc) ha) he hs
  apply (after_probe hh s r hc ha).weaken hd (by omega)
  unfold credit
  push_cast
  linarith [s.tax_nonneg r]

lemma Back.next (hd : 0 ≤ d) (h : Back a t d u P m n Γ) (r : Ready t P m u)
    (s : Step t A u o q) (hc : peak t P (outRow u o q) < a) :
    Back a t d (update u o q) (peak t P (outRow u o q)) (min m (val t (outRow u o q)))
      (n+1) (Γ + tax t P A u o q) := by
  constructor
  · rcases lt_or_ge (val t (outRow u o q)) m with hv|hv
    · rw [min_eq_right hv.le]
      have he := h.cross hd r s hc Decomp.row s.pos hv ((le_max_right ..).trans_lt hc)
      have hi : (1:ℝ) + 1 = 2 := by norm_num
      simpa [peak, hi] using he
    rw [min_eq_left hv]
    apply (h.main.call s (r.cap _) ((le_max_left ..).trans_lt hc) hc).weaken hd (by omega)
    unfold credit
    push_cast
    linarith [s.tax_nonneg r,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  intro v c S he hs hp hv _ ha
  exact h.cross hd r s hc (Decomp.from_blend he hs) hp (hv.trans_le (min_le_left ..)) ha

theorem Trace.back (h : Trace w t η E n u P m L Γ) (hd : 0 ≤ d) (ha : P < a) :
    Back a t d u P m n Γ := by
  induction h with
  | init ht hu => exact Back.initial a w d ht hu
  | more prev s _ ih =>
    exact (ih ((le_max_left ..).trans_lt ha)).next hd prev.ready s ha

end ShortGCD.Recent
