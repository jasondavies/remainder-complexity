module

public import ShortGCD.Recent.Geometry

@[expose] public section

/-! # A moment bound for each quotient class

Below the cutoff a step replaces P by max(P,D_z/z). Only the increase
above max(P,D_z/y) counts towards the moment. Cut off at the grid size.
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical


def gain (P R : ℝ) := max 0 (log P - log R)

def terms (σ : ℝ) (E : ℕ → ℝ) (i : ℕ) := exp (σ * E i)

structure Layer (a : ℕ) (S : Finset ℕ) (J : ℝ) (P : ℕ → ℝ) : Prop where
  pos : 0 < J
  narrow : Narrow a S J
  size : ∀ i ∈ S, J ≤ P i ∧ P i < 2*J ∧ P i ≤ a

variable {a i : ℕ} {S T U : Finset ℕ} {J K M C σ : ℝ}
  {P Q E F : ℕ → ℝ} {x y : Row} {q : ℕ → ℤ}

lemma Layer.sub (h : Layer a S J P) (hs : T ⊆ S) : Layer a T J P :=
  ⟨h.pos,h.narrow.sub hs,fun i hi => h.size i (hs hi)⟩

lemma Layer.mass (h : Layer a S J P) (hs : 0 ≤ σ) (hz : ∀ i ∈ S, E i ≤ 0) :
    ∑ i ∈ S, terms σ E i ≤ 2*a/J := by
  rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · rw [sum_empty]; have := h.pos; positivity
  calc
    _ ≤ ∑ _ ∈ S, (1:ℝ) := by
      exact sum_le_sum fun i hi => exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs (hz i hi))
    _ = S.card := by simp
    _ ≤ _ := h.narrow.card h.pos ((h.size i hi).1.trans (h.size i hi).2.2)

/-- Bounds for arbitrary subsets, keeping the history fixed. -/
def Budget (a : ℕ) (σ C : ℝ) (S : Finset ℕ) (P E : ℕ → ℝ) :=
  ∀ (T : Finset ℕ), T ⊆ S → ∀ J, Layer a T J P → ∑ i ∈ T, terms σ E i ≤ C*a/J

structure Move (a : ℕ) (t P E : ℝ) (y z : Row) (Q F : ℝ) : Prop extends Trial t P y z where
  active : P < a
  next : Q = min (a:ℝ) (peak t P z)
  pays : E ≤ gain Q (baseScale t P y z) + F
  terminal : Q = a → F ≤ 0

def Moves (a : ℕ) (S : Finset ℕ) (P E : ℕ → ℝ) (x y : Row) (q : ℕ → ℤ) (Q F : ℕ → ℝ) :=
  ∀ i ∈ S, Move a (atGrid a i) (P i) (E i) y (residual x y (q i)) (Q i) (F i)

lemma Moves.sub (h : Moves a S P E x y q Q F) (hs : T ⊆ S) : Moves a T P E x y q Q F :=
  fun i hi => h i (hs hi)

def scale (a i : ℕ) (P : ℕ → ℝ) (x y : Row) (q : ℕ → ℤ) :=
  baseScale (atGrid a i) (P i) y (residual x y (q i))

lemma Moves.bound (h : Moves a S P E x y q Q F) (hi : i ∈ S) :
    min (a:ℝ) (scale a i P x y q) ≤ Q i ∧ Q i ≤ (a:ℝ) := by
  rw [(h i hi).next]
  exact ⟨min_le_min_left _ (h i hi).toTrial.order,min_le_left ..⟩

lemma Moves.terminal (h : Moves a S P E x y q Q F) (hi : i ∈ S)
    (hs : (a:ℝ) ≤ scale a i P x y q) (ha : (0:ℝ) < a) : E i ≤ 0 := by
  have hh := h i hi
  have hc := h.bound hi
  have he : Q i = a := le_antisymm hc.2 ((le_min le_rfl hs).trans hc.1)
  apply hh.pays.trans
  change gain (Q i) (scale a i P x y q) + _ ≤ _
  rw [gain,he,max_eq_left (sub_nonpos.mpr (log_le_log ha hs)),zero_add]
  exact hh.terminal he

lemma Moves.layer (h : Moves a S P E x y q Q F)
    (hl : Layer a S J P) (hc : ∃ p, ∀ i ∈ S, q i = p)
    (hk : 0 < K) (hK : K = J ∨ 2*J ≤ K)
    (hq : ∀ i ∈ S, K ≤ Q i ∧ Q i < 2*K) :
    Layer a S K Q := by
  obtain ⟨p,hp⟩ := hc
  refine ⟨hk,?_,fun i hi => ⟨(hq i hi).1,(hq i hi).2,(h.bound hi).2⟩⟩
  apply narrow_child (P:=P) (z:=residual x y p) hl.narrow hk hK
    (fun i hi => (hl.size _ hi).2.1)
  · intro i hi
    rw [←hp i hi]
    exact (h i hi).pos
  intro i hi
  rw [←hp i hi]
  exact (hq i hi).1.trans ((h i hi).next.trans_le (min_le_right ..))

private lemma cost_term {Q R E F B : ℝ} (hr : 0 < R) (hq : 0 < Q)
    (hb : 1 ≤ B) (hh : Q ≤ B*R) (hs : 0 ≤ σ)
    (he : E ≤ gain Q R + F) :
    exp (σ*E) ≤ B^σ * exp (σ*F) := by
  have hg : gain Q R ≤ log B := by
    apply max_le (log_nonneg hb)
    rw [←log_div hq.ne' hr.ne']
    exact log_le_log (by positivity) ((div_le_iff₀ hr).mpr hh)
  have hm := mul_le_mul_of_nonneg_left (he.trans (add_le_add_left hg F)) hs
  rw [rpow_def_of_pos (by positivity : 0 < B),←exp_add,exp_le_exp]
  linarith

lemma Moves.one_bin (h : Moves a S P E x y q Q F)
    (hl : Layer a S J P) (hc : ∃ p, ∀ i ∈ S, q i = p)
    (hu : Budget a σ C S Q F) (hs : 0 ≤ σ)
    (hk : 0 < K) (hK : K = J ∨ 2*J ≤ K)
    (hr : ∀ i ∈ S, K ≤ scale a i P x y q) (n : ℕ)
    (hq : ∀ i ∈ S, K*2^n ≤ Q i ∧ Q i < 2*(K*2^n)) :
    ∑ i ∈ S, terms σ E i ≤ 2^σ * (C*a/K) * ratio σ ^ n := by
  have hq' := h.layer hl hc (by positivity) (scale_cases hl.pos hK n) hq
  have hw := hu S Subset.rfl _ hq'
  calc
    _ ≤ ∑ i ∈ S, (2*2^n:ℝ)^σ * terms σ F i := by
      apply sum_le_sum
      intro i hi
      have hb : (1:ℝ) ≤ 2*2^n := one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_pow₀ (by norm_num))
      have hh : Q i ≤ 2*2^n * scale a i P x y q :=
        ((hq _ hi).2.le.trans_eq (by ring : 2*(K*2^n) = 2*2^n*K)).trans (by gcongr; exact hr _ hi)
      exact cost_term (hk.trans_le (hr _ hi)) (lt_of_lt_of_le (by positivity) (hq _ hi).1)
        hb hh hs (h i hi).pays
    _ ≤ (2*2^n:ℝ)^σ * (C*a/(K*2^n)) := by
      rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), ratio_pow]
      ring

lemma Moves.one_quotient (h : Moves a S P E x y q Q F)
    (hl : Layer a S J P) (hc : ∃ p, ∀ i ∈ S, q i = p)
    (hu : Budget a σ C S Q F) (hs : 0 ≤ σ) (hs' : σ < 1) (hC : 0 ≤ C)
    (hM : J ≤ M) (hR : ∀ i ∈ S, M ≤ scale a i P x y q) (ha : M ≤ a) :
    ∑ i ∈ S, terms σ E i ≤ 4*(C*a/M)*(1-ratio σ)⁻¹ := by
  obtain ⟨K,hk,hk',hsplit⟩ := below hl.pos hM
  have hm := hl.pos.trans_le hM
  have hkp : 0 < K := by linarith
  have hq : ∀ i ∈ S, K ≤ Q i :=
    fun i hi => (hk.trans (le_min ha (hR _ hi))).trans (h.bound hi).1
  apply (dyadic (terms σ E) Q hkp hq (by positivity : 0 ≤ 2^σ * (C*a/K))
    (ratio_pos σ).le (ratio_lt hs') ?_).trans
  · have hl' : (2:ℝ)^σ ≤ 2 := rpow_le_self_of_one_le (by norm_num) hs'.le
    have hv : C*a/K ≤ 2*(C*a/M) := by
      rw [←mul_div_assoc,div_le_div_iff₀ hkp hm]
      nlinarith only [mul_le_mul_of_nonneg_left hk'.le (by positivity : 0 ≤ C*a)]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul hl' hv (by positivity) (by norm_num)).trans_eq
      (by ring)) (inv_nonneg.mpr (sub_nonneg.mpr (ratio_lt hs').le))
  intro n T ht hl'
  obtain ⟨p,hp⟩ := hc
  exact (h.sub ht).one_bin (hl.sub ht) ⟨p,fun i hi => hp i (ht hi)⟩
    (fun U hU => hu U (hU.trans ht)) hs hkp hsplit (fun i hi => hk.trans (hR _ (ht hi))) n hl'

end ShortGCD.Recent
