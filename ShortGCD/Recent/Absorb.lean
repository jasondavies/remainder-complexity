module

public import ShortGCD.Recent.Forward
public import ShortGCD.Recent.Regular

@[expose] public section

/-! # Choosing the exponents and absorbing the common budget
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical

variable {w n : ℕ} {t P Q m η L Γ E B ρ : ℝ} {u : Store w}

structure Tuning (w : ℕ) (η : ℝ) where
  d : ℝ
  σ : ℝ
  ρ : ℝ
  hd : (w:ℝ) < d
  hs : 0 < σ
  hu : σ < 1
  hp : 0 < ρ
  hr : ρ < 1
  he : 0 ≤ η
  margin : d*(1+η-ρ) < σ

theorem tune (hw : 1 ≤ w) (he : 0 ≤ η) (hu : η < 1/(w:ℝ)) :
    Nonempty (Tuning w η) := by
  have h : 0 < (w:ℝ) := by exact_mod_cast hw
  obtain ⟨ρ,hp,hr⟩ := exists_between (show max 0 (1+η-1/(w:ℝ)) < 1 from
    max_lt zero_lt_one (by linarith))
  have hh : 0 < 1+η-ρ := by linarith
  have hi : (w:ℝ) < 1/(1+η-ρ) := by
    rw [lt_div_iff₀ hh,mul_comm]
    exact (lt_div_iff₀ h).mp (by linarith [le_max_right 0 (1+η-1/(w:ℝ))])
  obtain ⟨d,hd,hd'⟩ := exists_between hi
  obtain ⟨σ,hs,hs'⟩ := exists_between ((lt_div_iff₀ hh).mp hd')
  exact ⟨⟨d,σ,ρ,hd,(mul_pos (h.trans hd) hh).trans hs,hs',(le_max_left ..).trans_lt hp,
    hr,he,hs⟩⟩

namespace Tuning

variable (x : Tuning w η)

def Z := allowance w x.d
def R := rate x.d x.σ x.Z
def K := (1+x.R)/x.σ
def M := (x.d*(x.K+1)+x.K) / (x.σ - x.d*(1+η-x.ρ))
def C := (2+η)*x.M + x.K
def F := 2 + 5 * (1-shrink x.ρ)⁻¹

lemma positive : 0 < x.d := (Nat.cast_nonneg _).trans_lt x.hd

lemma valid : Valid x.d x.σ x.Z :=
  ⟨x.positive.le,x.hs,x.hu,(fees x.hd).1⟩

lemma rate_ge : 1 ≤ x.R := x.valid.ge
lemma K_ge : 1+x.R ≤ x.K := le_div_self (by linarith [x.rate_ge]) x.hs x.hu.le
lemma one : 1 ≤ x.K := by linarith [x.K_ge,x.rate_ge]
lemma key : x.σ*x.K = 1+x.R := by rw [K,mul_div_cancel₀ _ x.hs.ne']

lemma M_pos : 0 < x.M := by
  have hd := x.positive
  have hk := zero_lt_one.trans_le x.one
  have hm := sub_pos.mpr x.margin
  unfold M
  positivity

lemma C_ge : x.K ≤ x.C :=
  le_add_of_nonneg_left (mul_nonneg (by linarith [x.he]) x.M_pos.le)

lemma C_pos : 0 < x.C := (zero_lt_one.trans_le x.one).trans_le x.C_ge

lemma F_pos : 0 < x.F := by
  have h := sub_pos.mpr (shrink_lt x.hp x.hr)
  unfold F
  positivity

/-- One uniform allowance for the two moment estimates. -/
lemma charge {j : ℕ} (he : 0 ≤ E) (hb : 0 ≤ B) (hj : j ≤ n) :
    x.σ*E + B + x.R * (j+1) ≤ x.σ * (x.K * (E+B+(n+1))) := by
  rw [←mul_assoc,x.key]
  have hn : (j:ℝ) ≤ n := by exact_mod_cast hj
  have h := zero_le_one.trans x.rate_ge
  linarith [mul_nonneg h he,mul_nonneg h hb,Nat.cast_nonneg (α:=ℝ) n,
    mul_le_mul_of_nonneg_left hn h,mul_le_of_le_one_left he x.hu.le]

lemma charge' {j : ℕ} (he : 0 ≤ E) (hb : 0 ≤ B) (hj : j ≤ n) :
    B + x.R * (j+1) ≤ x.K * (E+B+(n+1)) := by
  have hn : (j:ℝ) ≤ n := by exact_mod_cast hj
  have hr := zero_le_one.trans x.rate_ge
  have hk := mul_le_mul_of_nonneg_right x.K_ge (by positivity : 0 ≤ E+B+((n:ℝ)+1))
  linarith [mul_nonneg hr he,mul_nonneg hr hb,Nat.cast_nonneg (α:=ℝ) n,
    mul_le_mul_of_nonneg_left hn hr]

variable {ℓ H : ℝ}

theorem absorb (hb : B ≤ H)
    (h₁ : (1+x.ρ)*ℓ - B ≤ Q)
    (h₂ : Q+Γ ≤ (2+η)*ℓ + x.K*H)
    (h₃ : x.σ*ℓ ≤ x.d*Γ + x.K*H) (h₄ : 0 ≤ Γ) :
    Q ≤ x.C*H := by
  have hg : Γ ≤ (1+η-x.ρ)*ℓ + (x.K+1)*H := by linarith
  have ht : ℓ ≤ x.M*H := by
    rw [M,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr x.margin)]
    linarith [mul_le_mul_of_nonneg_left hg x.positive.le]
  unfold C
  linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2+η by linarith [x.he])]

end Tuning

lemma Ready.regular (h : Ready t P m u) (hr : Regular ρ B t) :
    (1+ρ)*(-log m) - B ≤ log P := by
  obtain ⟨v,he,hc⟩ := h.witness
  have hf : 0 < val t v := he.symm ▸ h.pos
  have hg : val t v < 1 := he.symm ▸ h.lt
  have hd := log_le_log (zero_lt_one.trans_le (D_lower hf hg)) hc
  rw [log_mul h.positive.ne' h.pos.ne'] at hd
  have hi := hr v hf hg
  rw [he] at hi
  linarith

lemma Trace.nonneg (h : Trace w t η E n u P m L Γ) : 0 ≤ Γ := by
  induction h with
  | init => exact le_rfl
  | more prev s _ ih => exact add_nonneg ih (s.tax_nonneg prev.ready)

end ShortGCD.Recent
