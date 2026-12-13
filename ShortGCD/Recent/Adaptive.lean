module

public import ShortGCD.Recent.Budget

@[expose] public section

/-! # Adaptive histories and a uniform moment bound

The affine operands and even the stopping decision can be chosen
afresh on each history. The charged quantities use natural logarithms.
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical


def series (σ : ℝ) := (1-ratio σ)⁻¹
def growth (σ : ℝ) := 64 * series σ

variable {a i n : ℕ} {S T U : Finset ℕ} {J K M C σ : ℝ}
  {P Q E F : ℕ → ℝ} {x y : Row} {q : ℕ → ℤ}

lemma series_ge_one (h : σ < 1) : 1 ≤ series σ := by
  exact one_le_inv₀ (sub_pos.mpr (ratio_lt h)) |>.mpr (by linarith [ratio_pos σ])

lemma growth_ge (h : σ < 1) : 1 ≤ growth σ := by
  unfold growth; linarith [series_ge_one h]

lemma Moves.active_bound (h : Moves a T P E x y q Q F) (hl : Layer a T J P)
    (hs : 0 ≤ σ) (hs' : σ < 1) (hC : 1 ≤ C)
    (hu : ∀ (p : ℤ) (U : Finset ℕ), U ⊆ T → (∀ i ∈ U, q i = p) → Budget a σ C U Q F) :
    ∑ i ∈ T, terms σ E i ≤ 60*series σ*(C*a/J) := by
  have hj := hl.pos
  have hc := zero_lt_one.trans_le hC
  have hv := series_ge_one hs'
  have hv' := zero_lt_one.trans_le hv
  rcases T.eq_empty_or_nonempty with rfl|ht
  · rw [sum_empty]; positivity
  obtain ⟨u,h₁,h₂⟩ := exists_min_image T (fun i => scale a i P x y q) ht
  let R := scale a u P x y q
  have hr : J ≤ R := (hl.size u h₁).1.trans (le_max_left ..)
  have hr' := hj.trans_le hr
  rcases le_total R (a : ℝ) with ha|ha
  · have hq := quotient_card hl.narrow hj (fun i hi => (hl.size i hi).2.1) h₁ hr
      (fun i hi => (h i hi).toTrial) (le_refl _)
    have hf (p : ℤ) (_ : p ∈ T.image q) :
        ∑ i ∈ T with q i = p, terms σ E i ≤ 4*(C*a/R)*series σ := by
      let V := T.filter (fun i => q i = p)
      have hp : ∀ i ∈ V, q i = p := fun i hi => (mem_filter.mp hi).2
      have hV : V ⊆ T := filter_subset ..
      exact (h.sub hV).one_quotient (hl.sub hV) ⟨p,hp⟩ (hu p V hV hp) hs hs' hc.le hr
        (fun i hi => h₂ i (hV hi)) ha
    apply (fiber_bound _ _ hf).trans
    apply (mul_le_mul_of_nonneg_right hq (by positivity)).trans_eq
    field_simp
    ring
  have h₀ := hj.trans_le ((hl.size u h₁).1.trans (hl.size u h₁).2.2)
  apply (hl.mass hs (fun i hi => h.terminal hi (ha.trans (h₂ i hi)) h₀)).trans
  rw [←mul_div_assoc,←mul_assoc]
  gcongr
  nlinarith

/-- The continuing set and the next two rows may depend on all previous
quotients. The charge of an individual point uses only the steps taken. -/
inductive Adaptive (a : ℕ) :
    ℕ → Finset ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Prop
  | stop {n : ℕ} {S : Finset ℕ} {P E : ℕ → ℝ} (h : ∀ i ∈ S, E i ≤ 0) : Adaptive a n S P E
  | step {n : ℕ} {S T : Finset ℕ} {P E : ℕ → ℝ} {x y : Row} {q : ℕ → ℤ}
      {Q F : ℕ → ℝ} (sub : T ⊆ S) (stop : ∀ i ∈ S, i ∉ T → E i ≤ 0)
      (live : Moves a T P E x y q Q F)
      (next : ∀ (p : ℤ) (U : Finset ℕ), U ⊆ T → (∀ i ∈ U, q i = p) → Adaptive a n U Q F) :
      Adaptive a (n+1) S P E

theorem Adaptive.bound (h : Adaptive a n S P E) (hs : 0 ≤ σ) (hs' : σ < 1) :
    Budget a σ (2*growth σ ^ n) S P E := by
  have hh := growth_ge hs'
  have hh' := series_ge_one hs'
  induction h with
  | @stop n S P E h =>
    intro T ht J hl
    apply (hl.mass hs (fun i hi => h _ (ht hi))).trans
    have ha : 2 ≤ 2 * growth σ ^ n := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hh)
    have := hl.pos
    gcongr
  | @step n S T P E x y q Q F sub stop live next ih =>
    intro V hv J hl
    let B := 2 * growth σ ^ n
    have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hh)
    have hu : V ∩ T ⊆ T := inter_subset_right
    have h' := (live.sub hu).active_bound (hl.sub inter_subset_left) hs hs' hb
      (fun p U hU he => ih p U (hU.trans hu) he)
    have h₀ : ∀ i ∈ V \ T, E i ≤ 0 := by
      intro i hi
      exact stop i (hv (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2
    have h'' := (hl.sub sdiff_subset).mass hs h₀
    rw [←sum_inter_add_sum_sdiff V T]
    apply (add_le_add h' h'').trans
    rw [pow_succ,←mul_assoc 2,growth]
    change 60*series σ*(B*a/J) + 2*a/J ≤ B*(64*series σ)*a/J
    rw [←mul_div_assoc,←add_div]
    have := hl.pos
    apply div_le_div_of_nonneg_right _ this.le
    rw [←mul_assoc,←add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [one_le_mul_of_one_le_of_one_le hb hh'])
      (Nat.cast_nonneg _)

def first (a i : ℕ) := (a:ℝ)/i

lemma grid_info (h : i ∈ grid a) :
    0 < atGrid a i ∧ atGrid a i < 1 ∧ 1 < first a i ∧ first a i ≤ a ∧
    first a i * atGrid a i = 1 := by
  obtain ⟨hi,ha⟩ := mem_Ico.mp h
  have hp : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hq : (i:ℝ) < a := by exact_mod_cast ha
  have hu : (0:ℝ) < i := by linarith
  have hv := hu.trans hq
  unfold atGrid first
  exact ⟨by positivity,(div_lt_one hv).mpr hq,(one_lt_div hu).mpr hq,
    div_le_self hv.le hp,by field_simp⟩

lemma initial_layer (hS : S ⊆ grid a) (hj : 0 < J)
    (h : ∀ i ∈ S, J ≤ first a i ∧ first a i < 2*J) : Layer a S J (first a) := by
  have he (i : ℕ) (h' : i ∈ S) := grid_info (hS h')
  refine ⟨hj,?_,fun i hi => ⟨(h i hi).1,(h i hi).2,(he i hi).2.2.2.1⟩⟩
  have hl (i : ℕ) (hi : i ∈ S) : atGrid a i ≤ 1/J := by
    rw [le_div_iff₀ hj,mul_comm]
    exact (mul_le_mul_of_nonneg_right (h i hi).1 (he i hi).1.le).trans_eq (he i hi).2.2.2.2
  intro i hi j hj'
  rw [abs_le]
  constructor <;> linarith [(he i hi).1,(he j hj').1,hl i hi,hl j hj']

def energy (a : ℕ) (E : ℕ → ℝ) (i : ℕ) := log (first a i) + E i

/-- Uniform over all histories of height at most n. The stopping
call is included, and no count of tested coefficients appears. -/
theorem moment (h : Adaptive a n S (first a) E) (hS : S ⊆ grid a)
    (hs : 0 ≤ σ) (hs' : σ < 1) :
    ∑ i ∈ S, terms σ (energy a E) i ≤ a * growth σ ^ (n+1) := by
  have hh := growth_ge hs'
  have hh' := series_ge_one hs'
  have h₀ : 0 < growth σ := zero_lt_one.trans_le hh
  have hl : ∀ i ∈ S, (1:ℝ) ≤ first a i := fun _ hi => (grid_info (hS hi)).2.2.1.le
  apply (dyadic (terms σ (energy a E)) (first a) (by norm_num : (0:ℝ) < 1) hl
    (by positivity : 0 ≤ 2^σ*(2*growth σ^n*a)) (ratio_pos σ).le (ratio_lt hs') ?_).trans
  · have h₂ : (2:ℝ)^σ ≤ 2 := rpow_le_self_of_one_le (by norm_num) hs'.le
    rw [pow_succ,show growth σ ^ n * growth σ = growth σ ^ n * (64*series σ) from rfl]
    change 2^σ*(2*growth σ^n*a)*series σ ≤ _
    have hp := zero_lt_one.trans_le hh'
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h₂.trans (by norm_num : (2:ℝ) ≤ 32)) (by positivity))
      hp.le).trans_eq (by ring)
  intro j T ht hp
  simp only [one_mul] at hp
  have hb := h.bound hs hs' T ht _ (initial_layer (ht.trans hS) (by positivity) hp)
  calc
    _ ≤ ∑ i ∈ T, (2*2^j:ℝ)^σ * terms σ E i := by
      apply sum_le_sum
      intro i hi
      rw [terms,energy,mul_add,exp_add,terms]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      rw [mul_comm,←rpow_def_of_pos (zero_lt_one.trans_le (hl i (ht hi)))]
      exact rpow_le_rpow (zero_le_one.trans (hl i (ht hi))) (hp i hi).2.le hs
    _ ≤ (2*2^j:ℝ)^σ * (2*growth σ^n*a/2^j) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),ratio_pow]
      ring

end ShortGCD.Recent
