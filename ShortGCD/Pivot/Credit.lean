module

public import ShortGCD.Pivot.Pull

@[expose] public section

/-! # One inequality for all finite paths with state-dependent charges
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

/-- A credit of u is available if some successful path has product of
charges at most 1/u. Carrying u forward multiplies it by the next charge. -/
inductive Credit (R : Rules) (T : State → ℝ) : ℕ → State → ℝ → Prop
  | stop {p n u} : Valid p → p.2 = 1 → u ≤ 1 → Credit R T n p u
  | step {p q n u} : R.Step p q → Credit R T n q (T q * u) → Credit R T (n+1) p u

variable {R : Rules} {T : State → ℝ} {n m J : ℕ} {u γ b : ℝ} {p q : State}

lemma Credit.hits (h : Credit R T n p u) : R.Hits n p := by
  induction h with
  | stop h e _ => exact .done h e
  | step s _ ih => exact .step s ih

lemma Credit.mono (h : Credit R T n p u) (hl : n ≤ m) : Credit R T m p u := by
  induction h generalizing m with
  | stop h e he => exact .stop h e he
  | step s _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .step s (ih (by omega))

lemma Credit.bound (h : Credit R T n p u) (ht : ∀ q, 1 ≤ T q) : u ≤ 1 := by
  induction h with
  | stop _ _ he => exact he
  | @step _ q _ u _ _ ih =>
    by_cases hu : 0 ≤ u
    · exact (le_mul_of_one_le_left hu (ht q)).trans ih
    exact (le_of_not_ge hu).trans zero_le_one

lemma Credit.next (h : Credit R T (n+1) p u) (hne : p.2 ≠ 1) :
    ∃ q, R.Step p q ∧ Credit R T n q (T q * u) := by
  cases h with
  | stop _ he _ => contradiction
  | step s h => exact ⟨_,s,h⟩

lemma Rules.Hits.credit (h : R.Hits n p) {K : ℝ}
    (hk : 1 ≤ K) (ht : ∀ q, T q ≤ K) (hu : 0 ≤ u) (hl : K^n*u ≤ 1)
    (hn : ∀ q, 1 ≤ T q) : Credit R T n p u := by
  induction h generalizing u with
  | done h he =>
    exact .stop h he ((le_mul_of_one_le_left hu (one_le_pow₀ hk)).trans hl)
  | @step p q n s _ ih =>
    have hk₀ := zero_le_one.trans hk
    refine .step s (ih (mul_nonneg (zero_le_one.trans (hn q)) hu) ?_)
    rw [pow_succ,mul_assoc] at hl
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ht q) hu)
      (by positivity)).trans hl

variable {S : Finset State} {r : State → ℝ}

lemma Range.exits (H : Range γ b) (hr : ∀ p ∈ S, Credit R (toll R γ b J) n p (r p))
    (he : ∀ p ∈ S, p.2 = 1) :
    ∑ p ∈ S, r p * mass γ b p ≤ 4 / γ := by
  apply le_trans _ (H.terminal (V:=S)
    fun p hp => ⟨(hr p hp).hits.valid,he p hp⟩)
  exact sum_le_sum fun p hp =>
    mul_le_of_le_one_left (mass_nn ..) ((hr p hp).bound (H.toll_ge R J))

/-- When multiple paths merge, keep just the greatest credit at the
next state. This allows the paths and their costs to depend on the input. -/
lemma Range.merge (H : Range γ b) (hj : 0 < J) (hu : R.stretch ≤ J)
    (hr : ∀ p ∈ S, Credit R (toll R γ b J) (n+1) p (r p))
    (hn : ∀ p ∈ S, 0 ≤ r p) (he : ∀ p ∈ S, p.2 ≠ 1) :
    ∃ (V : Finset State) (s : State → ℝ),
       (∀ q ∈ V, Credit R (toll R γ b J) n q (s q)) ∧
       (∀ q ∈ V, 0 ≤ s q) ∧
       ∑ p ∈ S, r p * mass γ b p ≤ (∑ q ∈ V, s q * mass γ b q) / 2 := by
  choose! f hf hc using fun p hp => (hr p hp).next (he p hp)
  let V := S.image f
  let W (q) := S.filter fun p => f p = q
  have hw {q p} (hp : p ∈ W q) : p ∈ S ∧ f p = q := mem_filter.mp hp
  have hq (q) (hq : q ∈ V) : (W q).Nonempty := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  choose! k hk hl using fun q h => exists_max_image (W q) r (hq q h)
  let s (q) := toll R γ b J q * r (k q)
  have sc (q) (h : q ∈ V) : Credit R (toll R γ b J) n q (s q) := by
    obtain ⟨ha,hb⟩ := hw (hk q h)
    unfold s
    simpa only [hb] using hc (k q) ha
  refine ⟨V,s,sc,fun q h => mul_nonneg (zero_le_one.trans (H.toll_ge ..))
    (hn _ (hw (hk q h)).1),?_⟩
  rw [← sum_fiberwise_of_maps_to (t:=V) (g:=f)
    (fun p hp => mem_image_of_mem _ hp),sum_div]
  apply sum_le_sum
  intro q h
  have hs (p) (hp : p ∈ W q) : R.Step p q :=
    (hw hp).2 ▸ hf p (hw hp).1
  calc
    _ ≤ ∑ p ∈ W q, r (k q) * mass γ b p := sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_right (hl q h p hp) (mass_nn ..)
    _ = r (k q) * ∑ p ∈ W q, mass γ b p := (mul_sum ..).symm
    _ ≤ r (k q) * ((toll R γ b J q / 2) * mass γ b q) :=
      mul_le_mul_of_nonneg_left (H.reverse_step hj hu (sc q h).hits.coprime _ hs)
        (hn _ (hw (hk q h)).1)
    _ = _ := by unfold s; ring

theorem Range.total (H : Range γ b) (hj : 0 < J) (hu : R.stretch ≤ J)
    (hr : ∀ p ∈ S, Credit R (toll R γ b J) n p (r p))
    (hn : ∀ p ∈ S, 0 ≤ r p) :
    ∑ p ∈ S, r p * mass γ b p ≤ 8 / γ := by
  induction n generalizing S r with
  | zero =>
    have hu (p) (hp : p ∈ S) : p.2 = 1 := by
      cases hr p hp with
      | stop _ he _ => exact he
    exact (H.exits hr hu).trans (div_le_div_of_nonneg_right (by norm_num) H.pos.le)
  | succ n ih =>
    let U := S.filter fun p => p.2 = 1
    let W := S.filter fun p => ¬p.2 = 1
    have hstop := H.exits (S:=U) (fun _ hp => hr _ (mem_filter.mp hp).1)
      (fun _ hp => (mem_filter.mp hp).2)
    obtain ⟨V,s,hc,hs,he⟩ := H.merge hj hu (S:=W) (fun _ hp => hr _ (mem_filter.mp hp).1)
      (fun _ hp => hn _ (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
    rw [← sum_filter_add_sum_filter_not S (fun p => p.2 = 1)]
    have hi := add_le_add hstop (he.trans (div_le_div_of_nonneg_right (ih hc hs) (by norm_num)))
    exact hi.trans_eq (by ring)

/-- A single inequality holds even if every input chooses a different
finite stopping time and a different path. -/
theorem Range.adaptive (H : Range γ b) (hj : 0 < J) (hu : R.stretch ≤ J)
    (hr : ∀ p ∈ S, ∃ n, Credit R (toll R γ b J) n p (r p))
    (hn : ∀ p ∈ S, 0 ≤ r p) :
    ∑ p ∈ S, r p * mass γ b p ≤ 8 / γ := by
  choose! n h using hr
  exact H.total hj hu (n:=S.sup n) (fun p hp => (h p hp).mono (le_sup hp)) hn

end ShortGCD.Pivot
