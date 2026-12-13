module

public import ShortGCD.Deterministic.Shelf

@[expose] public section

/-! # Binning and division by a normalized divisor

One address calculation serves for the two gcd-preserving rows and
for division. The division comparison is made on the original common
scale, which can be one or the block radix.
-/

noncomputable section

namespace ShortGCD.Deterministic.Words

open FixedRegister.Pulses

namespace Package

variable (P : Package)

theorem real_pos : 0 < (P.D:ℝ) := by exact_mod_cast P.d_positive
theorem real_large : 16 ≤ (P.D:ℝ) := by exact_mod_cast P.radix
theorem realB : 1 ≤ (P.B:ℝ) := by exact_mod_cast P.bpos

theorem pow_le (i : ℕ) (hi : i ≤ 32) : (P.D:ℝ)^i ≤ P.B := by exact_mod_cast P.power hi

theorem square : P.B ≤ P.B^2 := Nat.le_self_pow (by decide) _
theorem nat_fit {i : ℕ} (hi : i ≤ 32) : P.D^i ≤ P.B^2 := (P.power hi).trans P.square

theorem cap_fit : Table.cap P.D ≤ P.B^2 := by
  have := P.radix
  unfold Table.cap
  exact (Nat.mul_le_mul_right _ (by omega : 5 ≤ P.D)).trans (by
    rw [← pow_succ']; exact P.nat_fit (by decide))

theorem next_power {i : ℕ} : P.D^i + 1 ≤ P.D^(i+1) :=
  Nat.pow_lt_pow_right (by have := P.radix; omega) (by omega)

end Package

def divisorScale (p : X → Stage) (b : Bool) (x : X) := scale ((p x).site 0) b
def scaled (p : X → Stage) (b : Bool) (f : X → ℝ) := fun x => f x/divisorScale p b x
def bin (p : X → Stage) (b : Bool) (f : X → ℝ) (x : X) :=
  Grid.bin (p x).P.D (scaled p b f x)
def address (p : X → Stage) (b : Bool) (f g : X → ℝ) (x : X) :=
  5*Grid.index (p x).P.D (scaled p b f x) (scaled p b g x)

variable {X : Type} {A : Encoding X} {p : X → Stage} {d i j : ℕ} {f g : X → ℝ}

theorem scale_bounds (b : Bool) (x : X) :
    (0:ℝ) < divisorScale p b x ∧ (divisorScale p b x:ℝ) ≤ (p x).P.B := by
  cases b
  · change (0:ℝ) < ↑(1:ℕ) ∧ (↑(1:ℕ):ℝ) ≤ (p x).P.B
    simpa using (p x).P.realB
  · exact ⟨by exact_mod_cast (p x).P.bpos,le_rfl⟩

theorem scale_same (p : X → Stage) (i : ℕ) (b : Bool) (x : X) :
    scale (sites p i x) b = divisorScale p b x := by cases b <;> rfl

@[simp] theorem unscaled (p : X → Stage) (f : X → ℝ) : scaled p false f = f := by
  funext x
  change f x / ↑(1:ℕ) = _
  simp

theorem scale_cast (b : Bool) (hf : ∀ x, 0 ≤ scaled p b f x) :
    ∀ x, 0 ≤ f x := by
  intro x
  simpa using (le_div_iff₀ (scale_bounds (p:=p) b x).1).mp (hf x)

theorem Word.bin (h : W A p i f) (H : Power A p d) (hi : i+2 ≤ d)
    (b : Bool) (hx : ∀ x, 0 ≤ scaled p b f x)
    (hx' : ∀ x, scaled p b f x ≤ ((p x).P.D:ℝ)^2) :
    N A p (i+2) (Words.bin p b f) := by
  have hn := scale_cast b hx
  have h₁ : N A p i (fun x => (p x).P.D^8) :=
    (H.atTime i (by omega)).letter (.inr (.inl 1))
  have hd (x : X) : 0 ≤ ((p x).P.D^8:ℕ)*f x := mul_nonneg (Nat.cast_nonneg _) (hn x)
  have h₂ := h₁.timesW h H (by omega) (fun x => by
    rw [abs_of_nonneg (hd x),Nat.cast_pow]
    obtain ⟨h₀,hs⟩ := scale_bounds (p:=p) b x
    have hz := (div_le_iff₀ h₀).mp (hx' x)
    calc
      _ ≤ ((p x).P.D:ℝ)^8*(((p x).P.D:ℝ)^2*(p x).P.B) :=
        mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
          (by positivity)
      _ = ((p x).P.D:ℝ)^10*(p x).P.B := by ring
      _ ≤ ((p x).P.B:ℝ)^2 := by rw [sq]; gcongr; exact (p x).P.pow_le _ (by decide))
  refine (h₂.trim H (by omega) b hd).congr ?_
  intro x
  unfold Words.bin Grid.bin scaled
  simp only [scale_same,Nat.cast_pow,mul_div_assoc]


theorem Word.access (h : W A p i f) (hg : W A p i g) (H : Power A p d) (hi : i+7 ≤ d)
    (b : Bool) (hb : ∀ x, Grid.Box (p x).P.D (scaled p b f x) (scaled p b g x))
    (j : ℕ) (hj : j < 5)
    (hs : ∀ x, (p x).P.entry (address p b f g x+j) ≤ (p x).P.B^2) :
    N A p (i+7) (fun x => (p x).P.entry (address p b f g x+j)) := by
  have hcap (x : X) : address p b f g x+j < Table.cap (p x).P.D := by
    have := Grid.index_lt (p x).P.radix (hb x)
    unfold address Table.cap
    omega
  have he (x : X) : 5*(Words.bin p b f x*(p x).P.D^12+Words.bin p b g x)+j ≤ (p x).P.B^2 :=
    (hcap x).le.trans (p x).P.cap_fit
  have h₁ := h.bin H (by omega) b (fun x => (hb x).1) (fun x => (hb x).2.1)
  have h₂ := hg.bin H (by omega) b (fun x => (hb x).2.2.1) (fun x => (hb x).2.2.2)
  have h₃ : N A p (i+2) (fun x => (p x).P.D^12) :=
    (H.atTime _ (by omega)).letter (.inr (.inl 2))
  have h₄ := h₁.mulN h₃ H (by omega) (fun x => by have := he x; omega)
  have h₅ := h₄.addN (h₂.delay H (i+3) (by omega) (by omega)) H (by omega)
    (fun x => by have := he x; omega)
  have h₆ := (H.digit (i+4) (by omega) 5 (by decide)).mulN h₅ H (by omega)
    (fun x => by have := he x; omega)
  have h₇ := h₆.addN (H.digit (i+5) (by omega) j (by omega)) H (by omega) he
  exact h₇.readLabel H (by omega) hcap hs


lemma digit_bounds {P : Package} {x y : ℝ} {b : ℝ} (hb : 0 < b) (hl : b ≤ (P.B:ℝ))
    (h : Grid.Quot P.D (x/b) (y/b)) :
    0 < x ∧ 0 ≤ y ∧ ⌊y/x⌋₊ ≤ P.D^2 ∧
    ((P.D:ℝ)^2+1)*x ≤ (P.B:ℝ)^2 := by
  have hx := h.1
  rw [le_div_iff₀ hb,one_mul] at hx
  have hy := (le_div_iff₀ hb).mp h.2.2.1
  rw [zero_mul] at hy
  have hh := h.bound
  rw [div_div_div_cancel_right₀ hb.ne'] at hh
  refine ⟨hb.trans_le hx,hy,hh,?_⟩
  have h₁ : (P.D:ℝ)^2+1 ≤ (P.D:ℝ)^3 := by exact_mod_cast P.next_power (i:=2)
  have h₂ := (div_le_iff₀ hb).mp h.2.1
  calc
    _ ≤ (P.D:ℝ)^3*(P.D*b) :=
      mul_le_mul h₁ h₂ (hb.trans_le hx).le (by positivity)
    _ = (P.D:ℝ)^4*b := by ring
    _ ≤ (P.B:ℝ)^2 := by rw [sq]; exact mul_le_mul (P.pow_le 4 (by decide)) hl hb.le (by positivity)

def lowDigit (p : X → Stage) (b : Bool) (f g : X → ℝ) (x : X) :=
  (p x).P.entry (address p b f g x+4)

theorem low_bounds (b : Bool)
    (h : ∀ x, Grid.Quot (p x).P.D (scaled p b f x) (scaled p b g x)) (x : X) :
    lowDigit p b f g x ≤ ⌊g x/f x⌋₊ ∧ ⌊g x/f x⌋₊ ≤ lowDigit p b f g x+1 := by
  have hv := (p x).P.table.divide _ _ (h x)
  dsimp only [scaled] at hv
  rw [div_div_div_cancel_right₀ (scale_bounds (p:=p) b x).1.ne'] at hv
  exact hv

theorem digit_spec (b : Bool)
    (h : ∀ x, Grid.Quot (p x).P.D (scaled p b f x) (scaled p b g x)) (x : X) :
    0 < f x ∧ 0 ≤ g x ∧ ⌊g x/f x⌋₊ ≤ (p x).P.D^2 ∧
    (((p x).P.D:ℝ)^2+1)*f x ≤ ((p x).P.B:ℝ)^2 :=
  digit_bounds (scale_bounds (p:=p) b x).1 (scale_bounds (p:=p) b x).2 (h x)

theorem Word.quotient (h : W A p i f) (hg : W A p i g) (H : Power A p d) (hi : i+9 ≤ d)
    (b : Bool) (hb : ∀ x, Grid.Quot (p x).P.D (scaled p b f x) (scaled p b g x)) :
    N A p (i+9) (fun x => ⌊g x/f x⌋₊) := by
  let v := lowDigit p b f g
  have hbound (x : X) : v x ≤ (p x).P.D^2 :=
    (low_bounds b hb x).1.trans (digit_spec b hb x).2.2.1
  have hk : N A p (i+7) v := h.access hg H (by omega) b (fun x => (hb x).box) 4
    (by decide) (fun x => (hbound x).trans ((p x).P.nat_fit (by decide)))
  have hk' := hk.addN (H.digit (i+7) (by omega) 1 (by decide)) H (by omega) (fun x =>
    (Nat.add_le_add_right (hbound x) 1).trans
      ((p x).P.next_power.trans ((p x).P.nat_fit (by decide))))
  have hprod := hk'.timesW (h.delay H (i+8) (by omega) (by omega)) H (by omega) (fun x => by
    have hx := (digit_spec b hb x).1
    rw [abs_of_nonneg (by positivity),Nat.cast_add,Nat.cast_one]
    exact (mul_le_mul_of_nonneg_right (add_le_add_left
      (by exact_mod_cast (hbound x) : (v x:ℝ) ≤ ((p x).P.D:ℝ)^2) _) hx.le).trans
        (digit_spec b hb x).2.2.2)
  have ht := hprod.le (hg.delay H (i+9) (by omega) hi)
  refine ((hk'.delay H (i+9) (by omega) hi).choose (hk.delay H _ (by omega) hi) ht).congr ?_
  intro x
  have he := Control.digit_eq (digit_spec b hb x).1 (digit_spec b hb x).2.1
    (low_bounds b hb x).1 (low_bounds b hb x).2
  simp only [Nat.cast_add,Nat.cast_one,v]
  rw [← he]
  split <;> simp


lemma residue_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    0 ≤ residue y x ∧ residue y x < x := by
  have h := (Nat.floor_eq_iff (div_nonneg hy hx.le)).mp rfl
  rw [le_div_iff₀ hx,div_lt_iff₀ hx] at h
  unfold residue
  constructor <;> linarith

lemma quotient_eq {x y z : ℝ} (k : ℕ) (hx : 0 < x) (hy : 0 ≤ y)
    (he : z = y - k*x) (hz : 0 ≤ z) (hz' : z < x) : ⌊y/x⌋₊ = k := by
  apply (Nat.floor_eq_iff (div_nonneg hy hx.le)).mpr
  rw [le_div_iff₀ hx,div_lt_iff₀ hx]
  constructor <;> linarith

theorem Word.residual (h : W A p i f) (hg : W A p i g) (H : Power A p d) (hi : i+11 ≤ d)
    (b : Bool) (hb : ∀ x, Grid.Quot (p x).P.D (scaled p b f x) (scaled p b g x)) :
    W A p (i+11) (fun x => residue (g x) (f x)) := by
  have hk := h.quotient hg H (by omega) b hb
  have hbound (x : X) := residue_bounds (digit_spec b hb x).1 (digit_spec b hb x).2.1
  have hv := hk.timesW (h.delay H (i+9) (by omega) (by omega)) H (by omega) (fun x => by
    have hx := (digit_spec b hb x).1
    rw [abs_of_nonneg (by positivity)]
    exact (sub_nonneg.mp (hbound x).1).trans (abs_le.mp (hg.fits x)).2)
  exact (hg.delay H (i+10) (by omega) (by omega)).minus hv H (by omega) (fun x => by
    change |residue (g x) (f x)| ≤ _
    rw [abs_of_nonneg (hbound x).1]
    exact (hbound x).2.le.trans (abs_le.mp (h.fits x)).2)

def rowEntry (p : X → Stage) (f g : X → ℝ) (j : ℕ) (x : X) :=
  (p x).P.entry (5*Grid.index (p x).P.D (f x) (g x)+j)

theorem rowEntry_bound (hb : ∀ x, Grid.Near (p x).P.D (f x) (g x)) (j : ℕ) (hj : j < 4) (x : X) :
    rowEntry p f g j x ≤ (p x).P.D^4 := by
  obtain ⟨h,h'⟩ := (p x).P.table.approx _ _ (hb x)
  have hu : (p x).P.D^3 + 1 ≤ (p x).P.D^4 := (p x).P.next_power (i:=3)
  have hq := h.2.1
  have hp := h.2.2.1
  have hr := h'.bound
  have hs := h'.companion
  unfold rowEntry
  interval_cases j <;> first | omega | rw [Nat.add_zero]; omega

theorem Word.row (h : W A p i f) (hg : W A p i g) (H : Power A p d) (hi : i+7 ≤ d)
    (hb : ∀ x, Grid.Near (p x).P.D (f x) (g x)) (j : ℕ) (hj : j < 4) :
    N A p (i+7) (rowEntry p f g j) := by
  have he : address p false f g = fun x => 5*Grid.index (p x).P.D (f x) (g x) := by
    funext
    simp only [address,unscaled]
  have hq := h.access hg H hi false (by simp only [unscaled]; exact fun x => (hb x).quot.box)
    j (by omega) (fun x => by
      rw [he]
      exact (rowEntry_bound hb j hj x).trans ((p x).P.nat_fit (i:=4) (by decide)))
  rw [he] at hq
  exact hq

end ShortGCD.Deterministic.Words
