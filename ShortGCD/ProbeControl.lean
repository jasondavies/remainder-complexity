module

public import ShortGCD.WordCalc
public import ShortGCD.WordWindow
public import ShortGCD.VerifiedDecrease

@[expose] public section

/-! # Choosing a phase and correcting quotients by order tests

We can use the first actual remainder to fix the dividend in a probe.
The measured word is either the floor or one too large. A comparison
with a product corrects it. The reader uses the same correction with
a test on raw values.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses.Control

variable {A D E U x δ z : ℝ} {L p q s : ℕ}

def residual (A D : ℝ) := A - ⌊A/D⌋₊ * D

theorem residual_eq (hd : 0 < D) (he : U = A - q*D) (hl : 0 ≤ U) (hu : U < D) :
    ⌊A/D⌋₊ = q ∧ residual A D = U := by
  have h : ⌊A/D⌋₊ = q := Nat.floor_eq_iff (by
    apply div_nonneg _ hd.le
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hd.le]) |>.mpr
      ⟨(le_div_iff₀ hd).mpr (by linarith),(div_lt_iff₀ hd).mpr (by linarith)⟩
  exact ⟨h,by rw [residual,h,he]⟩

/-- Pick the dividend by testing only an available remainder against
two clock values. -/
def chooseDividend (A Ω D : ℝ) :=
  if Ω/8 ≤ residual A D ∧ residual A D ≤ 7*Ω/8 then A else A+Ω/2

theorem shifted {Ω : ℝ} (ho : 0 < Ω) (hd : 15*Ω/16 ≤ D) (hd' : D ≤ Ω)
    (ha : 0 ≤ A) :
    let R := residual (chooseDividend A Ω D) D
    Ω/8 ≤ R ∧ R ≤ 7*Ω/8 := by
  have hp : 0 < D := by linarith
  let n := ⌊A/D⌋₊
  have hl : 0 ≤ residual A D := sub_nonneg.mpr
    ((le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ha hp.le)))
  have hu : residual A D < D := by
    unfold residual
    linarith [(div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (A/D))]
  unfold chooseDividend
  split_ifs with h
  · exact h
  by_cases ht : residual A D < Ω/8
  · have he : residual A D+Ω/2 = A+Ω/2 - n*D := by unfold residual n; ring
    have hh := residual_eq hp he (by linarith) (by linarith)
    dsimp only
    rw [hh.2]
    constructor <;> linarith
  · have ht' : 7*Ω/8 < residual A D := lt_of_not_ge fun hv => h ⟨le_of_not_gt ht,hv⟩
    have he : residual A D+Ω/2-D = A+Ω/2 - (↑(n+1:ℕ):ℝ)*D := by
      unfold residual n
      push_cast
      ring
    have hh := residual_eq hp he (by linarith) (by linarith)
    dsimp only
    rw [hh.2]
    constructor <;> linarith

private theorem off_by_one {Ω y : ℝ} (ho : 0 < Ω) (hy : 0 ≤ y)
    (hd : 0 ≤ δ) (hu : 16*(↑⌊y⌋₊+2:ℝ)*δ ≤ Ω)
    (he : (L:ℝ)*δ = y*Ω)
    (ha : ((L:ℝ)+1/4)*Ω ≤ A) (ha' : A ≤ ((L:ℝ)+3/4)*Ω) :
    let m := ⌊A/(Ω-δ)⌋₊
    L + ⌊y⌋₊ ≤ m ∧ m ≤ L + ⌊y⌋₊ + 1 ∧
      ((⌊y⌋₊:ℝ) = y → m = L + ⌊y⌋₊) := by
  have hp := Nat.cast_nonneg (α:=ℝ) ⌊y⌋₊
  have hd' : 0 < Ω-δ := by nlinarith
  have hlo := mul_le_mul_of_nonneg_right (Nat.floor_le hy) ho.le
  have hhi := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one y) ho
  have hx : 0 < A := lt_of_lt_of_le (by positivity) ha
  have h1 : L+⌊y⌋₊ ≤ ⌊A/(Ω-δ)⌋₊ := by
    refine Nat.le_floor ((le_div_iff₀ hd').mpr ?_)
    push_cast
    linarith [mul_nonneg hp hd]
  have lim (n : ℕ) (h : A < (n:ℝ)*(Ω-δ)) : ⌊A/(Ω-δ)⌋₊ < n :=
    (Nat.floor_lt (by positivity)).mpr ((div_lt_iff₀ hd').mpr h)
  refine ⟨h1,?_,?_⟩
  · apply Nat.le_of_lt_succ
    apply lim
    push_cast
    linarith
  · intro h
    apply h1.antisymm'
    apply Nat.le_of_lt_succ
    apply lim
    push_cast
    rw [← h] at he
    linarith

/-- The only branch affecting the probe is a test on the unshifted
remainder. The final branch tests the lifted word against the input. -/
def correct (x scale : ℝ) (m : ℕ) := if x < m*scale then m-1 else m

theorem correct_eq {scale : ℝ} (hx : 0 ≤ x) (hs : 0 < scale)
    (h₁ : ⌊x/scale⌋₊ ≤ p) (h₂ : p ≤ ⌊x/scale⌋₊+1) :
    correct x scale p = ⌊x/scale⌋₊ := by
  have h : ¬ x < p*scale ↔ p ≤ ⌊x/scale⌋₊ := by
    rw [not_lt,Nat.le_floor_iff (div_nonneg hx hs.le),le_div_iff₀ hs]
  unfold correct
  split_ifs with ht
  · have : ¬p ≤ ⌊x/scale⌋₊ := fun hp => h.mpr hp ht
    omega
  · exact Nat.le_antisymm (h.mp ht) h₁

/-- The actual (possibly shifted) dividend, chosen by a remainder test. -/
def pick (L : ℕ) (Ω δ : ℝ) := chooseDividend (((L:ℝ)+1/4)*Ω) Ω (Ω-δ)

/-- The probe with fixed offset L produces m as an encoded word. Its
lift to the original scale fits whenever the maximum input is an
integral multiple of s. -/
theorem controlled_floor {Ω : ℝ} (ho : 0 < Ω) (hs : 0 < s)
    (hx : 0 ≤ x) (hsmall : 16*(x+2)^2 ≤ (L:ℝ)*s)
    (hd : (L:ℝ)*s*δ = x*Ω) :
    let A := pick L Ω δ
    let q := ⌊A/(Ω-δ)⌋₊
    let m := q-L
    let R := A - q*(Ω-δ)
    Ω/8 ≤ R ∧ R + Ω/16 ≤ Ω-δ ∧ q = L+m ∧
      ⌊x/s⌋₊ ≤ m ∧ m ≤ ⌊x/s⌋₊+1 ∧
      correct x s m = ⌊x/s⌋₊ ∧
      (∀ k : ℕ, x ≤ k*(s:ℝ) → m ≤ k) := by
  intro A q m R
  have hprod : 0 < (L:ℝ)*s := by nlinarith
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_right (by rw [hd]; positivity) hprod
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  let y := x/s
  have hy : 0 ≤ y := by unfold y; positivity
  have hp := (Nat.floor_le hy).trans (div_le_self hx hs1)
  have he : (L:ℝ)*δ = y*Ω := by
    unfold y
    rw [div_mul_eq_mul_div,eq_div_iff (by positivity : (s:ℝ) ≠ 0),← hd]
    ring
  have hu : 16*(↑⌊y⌋₊+2:ℝ)*δ ≤ Ω := by
    have hi : 16*((↑⌊y⌋₊:ℝ)+2)*x ≤ (L:ℝ)*s := by nlinarith
    apply le_of_mul_le_mul_left _ hprod
    have hv := mul_le_mul_of_nonneg_right hi ho.le
    linear_combination hv + 16*((↑⌊y⌋₊:ℝ)+2)*hd
  have hl : 15*Ω/16 ≤ Ω-δ := by nlinarith [Nat.cast_nonneg (α:=ℝ) ⌊y⌋₊]
  have hb : Ω/8 ≤ R ∧ R ≤ 7*Ω/8 := shifted ho hl (by linarith) (by positivity)
  have ha : ((L:ℝ)+1/4)*Ω ≤ A ∧ A ≤ ((L:ℝ)+3/4)*Ω := by
    unfold A pick chooseDividend
    split <;> constructor <;> linarith
  obtain ⟨h₁,h₂,h₃⟩ := off_by_one ho hy hδ hu he ha.1 ha.2
  change L+⌊y⌋₊ ≤ q at h₁
  change q ≤ L+⌊y⌋₊+1 at h₂
  have hlo : ⌊y⌋₊ ≤ m := by unfold m; omega
  have hhi : m ≤ ⌊y⌋₊+1 := by unfold m; omega
  refine ⟨hb.1,by linarith [hb.2],(by unfold m; omega),hlo,hhi,
    correct_eq hx (by positivity) hlo hhi,?_⟩
  intro k hk
  have hv : y ≤ k := (div_le_iff₀ (by positivity : (0:ℝ) < s)).mpr hk
  rcases hv.eq_or_lt with hv|hv
  · have h : ⌊y⌋₊ = k := by rw [hv,Nat.floor_natCast]
    have hw : q = L+⌊y⌋₊ := h₃ (by rw [h,hv])
    unfold m
    omega
  · exact hhi.trans ((Nat.floor_lt hy).mpr hv)

/-- The low estimate from the division table is corrected by one
comparison of the candidate product with the dividend. -/
theorem digit_eq {y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (h₁ : p ≤ ⌊y/x⌋₊) (h₂ : ⌊y/x⌋₊ ≤ p+1) :
    (if ((p:ℝ)+1)*x ≤ y then p+1 else p) = ⌊y/x⌋₊ := by
  have h : ((p:ℝ)+1)*x ≤ y ↔ p+1 ≤ ⌊y/x⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg hy hx.le),le_div_iff₀ hx]
    push_cast
    rfl
  simp only [h]
  split <;> omega

/-- The reader can test its estimate on a displacement at scale Z.
This works also at an exact digit boundary. -/
theorem reader_eq {t Z : ℝ} {B : ℕ} (hb : 0 < B) (ht : 0 ≤ t)
    (hz : 0 < Z) (j : ℕ) :
    let T := Reader.window (Reader.place B t j)
    let p := ⌊(B:ℝ)^2/Reader.sample B t j⌋₊
    (if T*Z < p*(Z/B) then p-1 else p) = ⌊(B:ℝ)*T⌋₊ := by
  intro T p
  obtain ⟨h₁,h₂,-⟩ := Reader.reciprocal_bounds hb ht j
  have hT : 0 < T := Reader.window_pos (Reader.place_nonneg _ ht _)
  have he : T*Z/(Z/B) = (B:ℝ)*T := by field_simp
  have h₃ : ⌊T*Z/(Z/B)⌋₊ ≤ p := by rw [he]; exact h₁
  have h₄ : p ≤ ⌊T*Z/(Z/B)⌋₊+1 := by rw [he]; exact h₂
  have h := correct_eq (by positivity : 0 ≤ T*Z) (by positivity) h₃ h₄
  rw [he] at h
  exact h

end ShortGCD.FixedRegister.Pulses.Control
