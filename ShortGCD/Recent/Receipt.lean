module

public import ShortGCD.Recent.Eliminate

@[expose] public section

/-! # Charging a future minimum by one extra affine row
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical

variable {w a n : ℕ} {t P Q A d S m B C : ℝ} {u : Store w}
  {o : Op w} {q : ℤ} {v : Row}

/-- Length, cost, and an energy lower bound for a concrete computation. -/
def Receipt (a : ℕ) (t d : ℝ) (u : Store w) (P m : ℝ) (n : ℕ) (B : ℝ) :=
  ∃ l F, (machine w).Pass a t (start w) (1/t) l u P F ∧ l.length ≤ n ∧
    total (fee d) l ≤ d*B ∧ -log m ≤ log (1/t) + F

lemma Receipt.first (a w : ℕ) (t d : ℝ) : Receipt a t d (start w) (1/t) t 0 0 :=
  ⟨[],0,.empty,by simp,by simp,by simp⟩

lemma Receipt.weaken {j : ℕ} (hd : 0 ≤ d)
    (h : Receipt a t d u P m n B) (hj : n ≤ j) (hc : B ≤ C) :
    Receipt a t d u P m j C := by
  obtain ⟨l,F,hl,hn,hb,he⟩ := h
  exact ⟨l,F,hl,hn.trans hj,hb.trans (mul_le_mul_of_nonneg_left hc hd),he⟩

lemma Receipt.call (h : Receipt a t d u P m n B)
    (s : Step t A u o q) (hc : D (u o.2.1) ≤ P * val t (u o.2.1)) (hp : P < a)
    (hq : peak t P (outRow u o q) < a) :
    Receipt a t d (update u o q) (peak t P (outRow u o q)) m (n+1) B := by
  let R := localScale t P u o q
  let J := peak t P (outRow u o q)
  obtain ⟨l,F,hl,hn,hb,he⟩ := h
  have h' : (machine w).Pass a t u P [.inl o] (update u o q) J (gain J R + 0) :=
    .cons q hp ⟨s.pos,s.lt,hc⟩ (min_eq_right hq.le).symm .empty
  refine ⟨_,_,hl.append h',by simpa using hn,by simpa using hb,?_⟩
  rw [add_zero,←add_assoc]
  exact he.trans (le_add_of_nonneg_right (le_max_left _ _))

lemma charge_probe {y : Row} (hm : 0 < m) (hp : 0 < P) (hy : m ≤ val t y)
    (hv : 0 < val t v) (hd : P*m ≤ D v) :
    log m - log (val t v) ≤ gain (peak t P v) (baseScale t P y v) := by
  have hz := (mul_pos hp hm).trans_le hd
  have hu : baseScale t P y v ≤ D v/m :=
    max_le ((le_div_iff₀ hm).mpr hd) (div_le_div_of_nonneg_left hz.le hm hy)
  have hl : D v/val t v ≤ peak t P v := le_max_right _ _
  have hq := log_le_log (hp.trans_le (le_max_left _ _) : 0 < baseScale t P y v) hu
  have hj := log_le_log (div_pos hz hv) hl
  rw [log_div hz.ne' hm.ne'] at hq
  rw [log_div hz.ne' hv.ne'] at hj
  exact le_trans (by linarith : _ ≤ log (peak t P v) - log (baseScale t P y v)) (le_max_right _ _)

lemma Receipt.probe (h : Receipt a t d u P m n B) (hd : 0 ≤ d) (r : Ready t P m u)
    (hp : 0 < val t v) (hv : val t v < m) (hj : P*m ≤ D v)
    (hc : peak t P v < a) {j : Slot w} {c : Coeff w} {p : ℤ}
    (he : v = residual (blend (drop u j) c) (u j) p) (hs : mass c ≤ S) :
    Receipt a t d u (peak t P v) (val t v) (n+1) (B + log (1+S)) := by
  obtain ⟨l,F,hl,hn,hb,hf⟩ := h
  let i : Command w := .inr (j,c)
  have ht : (machine w).Pass a t u P [i] u (peak t P v) (gain (peak t P v)
      (baseScale t P (u j) v) + 0) := by
    have hy := hv.trans_le (r.lower j)
    have ha := (le_max_left ..).trans_lt hc
    rw [he] at hp hy hc ⊢
    exact .cons p ha ⟨hp,hy,r.cap j⟩ (min_eq_right hc.le).symm .empty
  refine ⟨_,_,hl.append ht,by simpa using hn,?_,?_⟩
  · have hs' := (mass_nonneg c).trans hs
    have hh : size c ≤ 1+S := max_le (by linarith) (by linarith)
    rw [total_append,total_cons,total_nil,add_zero,mul_add]
    exact add_le_add hb (mul_le_mul_of_nonneg_left
      (log_le_log (zero_lt_one.trans_le (le_max_left _ _)) hh) hd)
  linarith [charge_probe r.pos r.positive (r.lower j) hp hj]

lemma after_probe (h : Receipt a t d u (peak t P v) m n B)
    (s : Step t A u o q) (r : Ready t P Q u)
    (hc : peak t P (outRow u o q) < a)
    (ha : D v / val t v < a) :
    Receipt a t d (update u o q) (peak t (peak t P (outRow u o q)) v) m (n+1) B := by
  have he : peak t (peak t P (outRow u o q)) v = peak t (peak t P v) (outRow u o q) :=
    max_right_comm ..
  have hq : peak t (peak t P (outRow u o q)) v < a := max_lt hc ha
  rw [he] at hq ⊢
  exact h.call s ((r.cap _).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (r.live _).le))
    ((le_max_left ..).trans_lt hq) hq

end ShortGCD.Recent
