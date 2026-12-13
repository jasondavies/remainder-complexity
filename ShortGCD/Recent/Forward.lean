module

public import ShortGCD.Recent.Backward

@[expose] public section

/-! # Two simultaneous inequalities up to the first crossing
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical

variable {w a b n : ℕ} {t P A d Q m η L Γ E σ Z B : ℝ} {u : Store w}
  {o : Op w} {q : ℤ}

/-- History with no probes, truncated from above on its final step. -/
def Forward (a : ℕ) (t d : ℝ) (u : Store w) (P : ℝ) (n : ℕ) (L Γ : ℝ) :=
  ∃ l F, (machine w).Pass a t (start w) (1/t) l u P F ∧ l.length = n ∧
    total (fee d) l = 0 ∧ log P + Γ ≤ L + n*log 8 + log (1/t) + F

lemma Forward.call (h : Forward a t d u P n L Γ) (s : Step t A u o q)
    (r : Ready t P m u) (ha : P < a) :
    Forward a t d (update u o q) (min (a:ℝ) (peak t P (outRow u o q)))
      (n+1) (L + toll A q) (Γ + tax t P A u o q) := by
  obtain ⟨l,F,hl,hn,hb,he⟩ := h
  let Q := min (a:ℝ) (peak t P (outRow u o q))
  have ht : (machine w).Pass a t u P [.inl o] (update u o q) Q
      (gain Q (localScale t P u o q) + 0) :=
    .cons q ha (s.trial r) rfl .empty
  refine ⟨_,_,hl.append ht,by simp [hn],by simp [hb],?_⟩
  change log Q + _ ≤ _
  rw [tax, Nat.cast_succ, gain]
  linarith [le_max_right 0 (log Q - log (localScale t P u o q))]

lemma Trace.forward (h : Trace w t η E n u P m L Γ) (ha : P < a) (d : ℝ) :
    Forward a t d u P n L Γ := by
  induction h with
  | init ht hu => exact ⟨[],0,.empty,rfl,rfl,by simp⟩
  | more prev s _ ih =>
    have hb := (le_max_left ..).trans_lt ha
    have hh := (ih hb).call s prev.ready hb
    rwa [min_eq_right ha.le] at hh

lemma first_eq (a b : ℕ) : first a b = 1/atGrid a b := by simp [first,atGrid]

def rate (d σ Z : ℝ) :=
  1 + σ*log 8 + d*log 2 + 3*log (growth σ) + 2*log (2*Z)

structure Valid (d σ Z : ℝ) : Prop where
  price : 0 ≤ d
  pos : 0 < σ
  lt : σ < 1
  budget : 1 ≤ Z

lemma Valid.growth (h : Valid d σ Z) : 0 ≤ log (Recent.growth σ) :=
  log_nonneg (growth_ge h.lt)

lemma Valid.allow (h : Valid d σ Z) : 0 ≤ log (2*Z) :=
  log_nonneg (by linarith [h.budget])

lemma Valid.ge (h : Valid d σ Z) : 1 ≤ rate d σ Z := by
  unfold rate
  linarith [mul_nonneg h.price (log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
    mul_nonneg h.pos.le (log_nonneg (by norm_num : (1:ℝ) ≤ 8)),h.growth,h.allow]

lemma Valid.penalty {k : ℕ} (h : Valid d σ Z) (hk : k ≤ 2*n) :
    Machine.penalty σ Z k + d*(n*log 2) + σ*(n*log 8) ≤ rate d σ Z * (n+1) := by
  have hn : (k:ℝ) ≤ 2*n := by exact_mod_cast hk
  have hg := h.growth
  have hb := h.allow
  have hd := mul_nonneg h.price (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hs := mul_nonneg h.pos.le (log_nonneg (by norm_num : (1:ℝ) ≤ 8))
  rw [Machine.penalty,rate,Nat.cast_succ]
  linarith [mul_le_mul_of_nonneg_right hn hg,mul_le_mul_of_nonneg_right hn hb,
    mul_nonneg (Nat.cast_nonneg n) hg, Nat.cast_nonneg (α:=ℝ) n]

def Sound (w a b : ℕ) (d σ Z B : ℝ) :=
  (machine w).Good (start w) (fee d) a b σ Z B

lemma Sound.apply (h : Sound w a b d σ Z B) {l v H F}
    (hp : (machine w).Pass a (atGrid a b) (start w) (1/atGrid a b) l v H F) :
    σ*(log (1/atGrid a b) + F) ≤ B + Machine.penalty σ Z l.length + total (fee d) l := by
  unfold Sound Machine.Good at h
  rw [first_eq] at h
  exact h hp

theorem Trace.backward (h : Trace w (atGrid a b) η E n u P m L Γ)
    (hv : Valid d σ Z) (hs : Sound w a b d σ Z B) (ha : P < a) :
    σ*(-log m) ≤ d*Γ + B + rate d σ Z * (n+1) := by
  obtain ⟨l,F,hl,hn,hb,he⟩ := (h.back hv.price ha).main
  have hu := hv.penalty hn
  have ht := mul_nonneg hv.pos.le (mul_nonneg (Nat.cast_nonneg n)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 8)))
  rw [credit] at hb
  linarith [hs.apply hl,mul_le_mul_of_nonneg_left he hv.pos.le]

theorem Forward.bound (h : Forward a (atGrid a b) d u P n L Γ)
    (hv : Valid d σ Z) (hs : Sound w a b d σ Z B) :
    σ*(log P + Γ) ≤ σ*L + B + rate d σ Z * (n+1) := by
  obtain ⟨l,F,hl,hn,hb,he⟩ := h
  have hu := hv.penalty (n:=n) (by omega : l.length ≤ 2*n)
  have ht := mul_nonneg hv.price (mul_nonneg (Nat.cast_nonneg n)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
  linarith [hs.apply hl,mul_le_mul_of_nonneg_left he hv.pos.le]

end ShortGCD.Recent
