module

public import ShortGCD.Recent.Absorb

@[expose] public section

/-! # Simultaneous descent bound for finite storage
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical

variable {w a b n : ℕ} {P A m η L Γ E B : ℝ} {u : Store w} {o : Op w} {q : ℤ}

lemma grid_floor (ha : 0 < a) (v : Row) (h : 0 < val (atGrid a b) v) :
    1 ≤ a * val (atGrid a b) v := by
  have he : (numer a v.2 v.1 b:ℝ) = a * val (atGrid a b) v := by
    simpa using eval_numer (by decide : 0 < 1) ha v.1 v.2 b
  have hp : 0 < (numer a v.2 v.1 b:ℝ) := he.symm ▸ mul_pos (by positivity) h
  have hi : 0 < numer a v.2 v.1 b := by exact_mod_cast hp
  rw [←he]
  exact_mod_cast (show 1 ≤ numer a v.2 v.1 b by omega)

lemma Ready.finite (ha : 0 < a) (h : Ready (atGrid a b) P m u) :
    -log m ≤ log (min (a:ℝ) P) := by
  obtain ⟨v,he,_⟩ := h.witness
  have hu := grid_floor ha v (show 0 < val (atGrid a b) v from he.symm ▸ h.pos)
  rw [he] at hu
  rw [←log_inv]
  apply log_le_log (inv_pos.mpr h.pos)
  rw [←one_div]
  exact le_min ((div_le_iff₀ h.pos).mpr hu) ((div_le_iff₀ h.pos).mpr h.product)

namespace Tuning

variable (x : Tuning w η)

def exceptions (a : ℕ) (B : ℝ) :=
  (machine w).failures (start w) (fee x.d) a x.σ x.Z B ∪ sparse a x.ρ B

lemma count (ha : 0 < a) (hb : 0 ≤ B) :
    (#(x.exceptions a B):ℝ) * exp B ≤ a*x.F := by
  have hm := (machine w).simultaneous (start w) a x.hs.le x.hu (fees x.hd) B
  have hr := sparse_count ha x.hp x.hr hb
  unfold exceptions F Z
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_union_le ..))
    (exp_pos B).le)
  rw [Nat.cast_add]
  linarith

lemma step (s : Step (atGrid a b) A u o q)
    (h : Trace w (atGrid a b) η E n u P m L Γ)
    (hc : L + toll A q ≤ (2+η)*(-log m) + E) (hp : P < a)
    (hs : Sound w a b x.d x.σ x.Z B) (hr : Regular x.ρ B (atGrid a b))
    (hb : 0 ≤ B) (he : 0 ≤ E) :
    log (min (a:ℝ) (peak (atGrid a b) P (outRow u o q))) ≤
      x.C*(E+B+(((n+1:ℕ):ℝ)+1)) := by
  have hf := ((h.forward hp x.d).call s h.ready hp).bound x.valid hs
  let Q := min (a:ℝ) (peak (atGrid a b) P (outRow u o q))
  let g := tax (atGrid a b) P A u o q
  have hq : log P ≤ log Q := log_le_log h.ready.positive (le_min hp.le (le_max_left ..))
  have hg := s.tax_nonneg h.ready
  apply x.absorb (Γ:=Γ+g) (ℓ:= -log m) (B:=B)
  · linarith [show 0 ≤ ((n+1:ℕ):ℝ) by positivity]
  · exact (h.ready.regular hr).trans hq
  · apply le_of_mul_le_mul_left _ x.hs
    have hh := x.charge he hb (le_refl (n+1))
    change x.σ*(log Q + (Γ+g)) ≤ _ at hf
    change x.σ*(log Q + (Γ+g)) ≤ _
    unfold R at hh
    linarith [mul_le_mul_of_nonneg_left hc x.hs.le]
  · have hh := x.charge' he hb (Nat.le_succ n)
    unfold R at hh
    have hu := h.backward x.valid hs hp
    exact hu.trans (by
      change x.d*Γ + B + _ ≤ x.d*(Γ+g) + _
      linarith [mul_nonneg x.positive.le (show 0 ≤ g from hg)])
  exact add_nonneg h.nonneg hg

lemma cap (h : Trace w (atGrid a b) η E n u P m L Γ)
    (hs : Sound w a b x.d x.σ x.Z B) (hr : Regular x.ρ B (atGrid a b))
    (hb : 0 ≤ B) (he : 0 ≤ E) :
    log (min (a:ℝ) P) ≤ x.C*(E+B+(n+1)) := by
  induction h with
  | init ht hu =>
    have h : Forward a (atGrid a b) x.d (start w) (1/atGrid a b) 0 0 0 :=
      ⟨[],0,.empty,rfl,rfl,by simp⟩
    have hh := h.bound x.valid hs
    have hc := x.charge he hb (le_refl 0)
    unfold R at hc
    have hm := min_le_right (a:ℝ) (1/atGrid a b)
    have ha : (0:ℝ) < a := by
      by_contra! hn
      have : a = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn)
      simp [this,atGrid] at ht
    apply le_trans (log_le_log (lt_min ha (by positivity)) hm)
    apply le_trans _ (mul_le_mul_of_nonneg_right x.C_ge (by positivity))
    apply le_of_mul_le_mul_left _ x.hs
    rw [add_zero,mul_zero,zero_add] at hh
    apply hh.trans
    exact le_trans (add_le_add_left (le_add_of_nonneg_left (mul_nonneg x.hs.le he)) _) hc
  | @more n u P A m L Γ o q prev s hc ih =>
    rcases lt_or_ge P a with hp|hp
    · exact x.step s prev hc hp hs hr hb he
    rw [min_eq_left hp] at ih
    rw [peak,min_eq_left (hp.trans (le_max_left ..)),Nat.cast_succ]
    linarith [x.C_pos]

theorem descent (ha : 0 < a) (hg : b ∈ grid a) (hb : 0 ≤ B) (he : 0 ≤ E)
    (hok : b ∉ x.exceptions a B) (h : Trace w (atGrid a b) η E n u P m L Γ) :
    -log m ≤ x.C * (E+B+(n+1)) := by
  have hs : Sound w a b x.d x.σ x.Z B := by
    by_contra hn
    exact hok (mem_union_left _ (mem_filter.mpr ⟨hg,hn⟩))
  have hr : Regular x.ρ B (atGrid a b) := by
    by_contra hn
    exact hok (mem_union_right _ (mem_filter.mpr ⟨hg,hn⟩))
  exact (h.ready.finite ha).trans (x.cap h hs hr hb he)

end Tuning

/-- One exceptional set covers all the traces of all lengths, allowing the
retained-value factor and the excess bound to vary with the trace. -/
theorem slots (hw : 1 ≤ w) (he : 0 ≤ η) (hu : η < 1/(w:ℝ)) :
    ∃ C F : ℝ, 0 < C ∧ 0 < F ∧
      ∀ a : ℕ, 0 < a → ∀ B : ℝ, 0 ≤ B →
      ∃ S : Finset ℕ, (#S:ℝ)*exp B ≤ a*F ∧
        ∀ (b : ℕ), b ∈ grid a → b ∉ S →
          ∀ {E n u P m L Γ}, 0 ≤ E → Trace w (atGrid a b) η E n u P m L Γ →
            -log m ≤ C * (E+B+(n+1)) := by
  obtain ⟨x⟩ := tune hw he hu
  exact ⟨x.C,x.F,x.C_pos,x.F_pos,fun a ha B hb =>
    ⟨x.exceptions a B,x.count ha hb,fun _ hg hok _ _ _ _ _ _ _ he h =>
      x.descent ha hg hb he hok h⟩⟩

end ShortGCD.Recent
