module

public import ShortGCD.Recent.Bins

@[expose] public section

/-! # Comparing quotients on an interval of reciprocal peak length

Compare each quotient with a single reference at the least R.
The dividend can be any fixed affine row. No bound on it is needed.
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical

def atGrid (a b : ℕ) : ℝ := b / (a:ℝ)

def residual (x y : Row) (q : ℤ) : Row := x - q • y

lemma eval_residual (t : ℝ) (x y : Row) (q : ℤ) :
    val t (residual x y q) = val t x - q * val t y := by
  change ((x.1 - q*y.1:ℤ) : ℝ) + ((x.2 - q*y.2:ℤ) : ℝ)*t = _
  unfold val
  push_cast
  ring

def peak (t P : ℝ) (z : Row) := max P (D z / val t z)
def baseScale (t P : ℝ) (y z : Row) := max P (D z / val t y)

structure Trial (t P : ℝ) (y z : Row) : Prop where
  pos : 0 < val t z
  small : val t z < val t y
  slope : D y ≤ P * val t y

variable {s t J K P Q R : ℝ} {x y z : Row} {p q : ℤ}

lemma Trial.divisor (h : Trial t P y z) : 0 < val t y := h.pos.trans h.small

lemma Trial.order (h : Trial t P y z) : baseScale t P y z ≤ peak t P z :=
  max_le_max le_rfl (div_le_div_of_nonneg_left (D_nonneg z) h.pos h.small.le)

lemma Trial.ratio (h : Trial t P y z) (hj : 0 < J)
    (hp : P < 2*J) (hd : |s-t| ≤ 1/J) : val s y ≤ 3*val t y := by
  have hy := h.divisor
  have hb : D y ≤ 2*J*val t y := h.slope.trans (by gcongr)
  have hv : |val s y-val t y| ≤ 2*val t y := by
    rw [abs_change]
    calc
      _ ≤ 2*J*val t y * (1/J) := mul_le_mul hb hd (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  linarith [le_abs_self (val s y-val t y)]

private lemma compare (hs : Trial s Q y (residual x y p))
    (ht : Trial t P y (residual x y q)) (hj : 0 < J)
    (hp : P < 2*J) (hd : |s-t| ≤ 1/J) (hr : J ≤ R)
    (hc : baseScale s Q y (residual x y p) ≤ R) :
    |(p:ℝ)-q| ≤ 7 * (R/J) := by
  let w := residual x y p
  have hy := ht.divisor
  have hy' := hs.divisor
  have hu : val s y ≤ 3*val t y := ht.ratio hj hp hd
  have hr' := hj.trans_le hr
  have hb : D w ≤ R * val s y :=
    (div_le_iff₀ hy').mp ((le_max_right ..).trans hc)
  have hv : |val s w-val t w| ≤ 3*(R/J)*val t y := by
    rw [abs_change]
    calc
      _ ≤ R * (3*val t y) * (1/J) :=
        mul_le_mul (hb.trans (by gcongr)) hd (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hd' : |val t (residual x y q)-val s w| ≤ 3*val t y := by
    rw [abs_le]
    have ha : 0 < val s w := hs.pos
    have hh : val s w < val s y := hs.small
    constructor <;> linarith [ht.pos,ht.small]
  apply le_of_mul_le_mul_right _ hy
  rw [← abs_of_pos hy,← abs_mul,abs_of_pos hy]
  have he : ((p:ℝ)-q) * val t y =
      (val t (residual x y q)-val s w) + (val s w-val t w) := by
    unfold w
    rw [eval_residual,eval_residual,eval_residual]
    ring
  rw [he]
  apply (abs_add_le ..).trans
  have hge : val t y ≤ (R/J)*val t y := le_mul_of_one_le_left hy.le ((one_le_div hj).mpr hr)
  linarith

lemma integers {I : Finset ℤ} (hr : 0 ≤ R)
    (h : ∀ u ∈ I, ∀ v ∈ I, (u:ℝ)-v ≤ R) : (I.card:ℝ) ≤ R + 1 := by
  rcases I.eq_empty_or_nonempty with rfl|hi
  · simp; linarith
  let u := I.max' hi
  let v := I.min' hi
  have hlo : v ≤ u := min'_le I _ (max'_mem I hi)
  have hs : I ⊆ Icc v u := fun z hz => mem_Icc.mpr ⟨min'_le I z hz,le_max' I z hz⟩
  have hc := card_le_card hs
  rw [Int.card_Icc] at hc
  have hh : (I.card:ℤ) ≤ u+1-v := by omega
  have hh' : (I.card:ℝ) ≤ (u:ℝ)+1-v := by exact_mod_cast hh
  linarith [h u (max'_mem I hi) v (min'_mem I hi)]

def Narrow (a : ℕ) (S : Finset ℕ) (J : ℝ) :=
  ∀ b ∈ S, ∀ c ∈ S, |atGrid a b - atGrid a c| ≤ 1/J

variable {a b : ℕ} {S T : Finset ℕ}

lemma Narrow.sub (hs : Narrow a S J) (h : T ⊆ S) : Narrow a T J :=
  fun u hu v hv => hs u (h hu) v (h hv)

lemma Narrow.card (hs : Narrow a S J) (hj : 0 < J) (h : J ≤ a) :
    (S.card:ℝ) ≤ 2*a/J := by
  have ha := hj.trans_le h
  have hh : ∀ u ∈ S.image (Nat.cast : ℕ → ℤ),
      ∀ v ∈ S.image (Nat.cast : ℕ → ℤ), (u:ℝ)-v ≤ (a:ℝ)/J := by
    intro u hu v hv
    obtain ⟨u,hum,rfl⟩ := mem_image.mp hu
    obtain ⟨v,hvm,rfl⟩ := mem_image.mp hv
    have hr := le_trans (le_abs_self _) (hs u hum v hvm)
    rw [atGrid,atGrid,←sub_div,div_le_iff₀ ha] at hr
    push_cast
    exact hr.trans_eq (by ring)
  have hc := integers (by positivity) hh
  rw [card_image_of_injective _ (show Function.Injective (Nat.cast : ℕ → ℤ) from Int.ofNat_injective)] at hc
  linarith [show (1:ℝ) ≤ a/J from (one_le_div hj).mpr h,
    show (2:ℝ)*a/J = 2*(a/J) by ring]

/-- Every quotient in the parent is close to the quotient at a
point where R is least, independently of the dividend coefficients. -/
theorem quotient_card {P : ℕ → ℝ} {q : ℕ → ℤ} {u : ℕ} (hs : Narrow a S J) (hj : 0 < J)
    (hp : ∀ b ∈ S, P b < 2*J) (hu : u ∈ S) (hr : J ≤ R)
    (h : ∀ b ∈ S, Trial (atGrid a b) (P b) y (residual x y (q b)))
    (hc : baseScale (atGrid a u) (P u) y (residual x y (q u)) ≤ R) :
    (#(S.image q):ℝ) ≤ 15 * (R/J) := by
  have he (p : ℤ) (h' : p ∈ S.image q) : |(q u:ℝ) - p| ≤ 7 * (R/J) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h'
    exact compare (h u hu) (h i hi) hj (hp _ hi) (hs _ hu _ hi) hr hc
  have hr' := (one_le_div hj).mpr hr
  have hh : ∀ i ∈ S.image q, ∀ j ∈ S.image q, (i:ℝ)-j ≤ 14 * (R/J) := by
    intro i hi j hj'
    linarith [(abs_le.mp (he i hi)).1,(abs_le.mp (he j hj')).2]
  linarith [integers (by linarith) hh]

lemma narrow_row (hk : 0 < K) (hs : ∀ i ∈ S,
    0 < val (atGrid a i) z ∧ K * val (atGrid a i) z ≤ D z) :
    Narrow a S K := by
  intro i hi j hj
  obtain ⟨hp,hb⟩ := hs i hi
  obtain ⟨hq,hc⟩ := hs j hj
  have hd := (mul_pos hk hp).trans_le hb
  apply le_of_mul_le_mul_left _ hd
  rw [←abs_change,← mul_div_assoc,le_div_iff₀ hk,← abs_of_pos hk,← abs_mul,
    sub_mul,abs_le]
  constructor <;> nlinarith

theorem narrow_child {P : ℕ → ℝ} (h : Narrow a S J) (hk : 0 < K)
    (hK : K = J ∨ 2*J ≤ K) (hp : ∀ b ∈ S, P b < 2*J)
    (hz : ∀ b ∈ S, 0 < val (atGrid a b) z)
    (ht : ∀ b ∈ S, K ≤ peak (atGrid a b) (P b) z) : Narrow a S K := by
  rcases hK with rfl|hle
  · exact h
  refine narrow_row (z:=z) hk fun i hi => ⟨hz _ hi,?_⟩
  have hh := (hp i hi).trans_le hle
  exact (le_div_iff₀ (hz _ hi)).mp ((le_max_iff.mp (ht _ hi)).resolve_left hh.not_ge)

end ShortGCD.Recent
