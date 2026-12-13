module

public import ShortGCD.SlopeEnvelope
public import ShortGCD.Derivation

@[expose] public section

/-! # Affine rows for positive remainder paths -/
namespace ShortGCD.Slope

open Real Finset
noncomputable section

abbrev Row := ℤ × ℤ
def val (t : ℝ) (x : Row) : ℝ := x.1 + x.2 * t
def D (x : Row) : ℝ := |(x.2 : ℝ)|
def out (x y : Row) (q : ℕ) : Row := (x.1 - q*y.1, x.2 - q*y.2)
def base : Finset Row := {(1,0), (0,1)}

lemma val_out (t : ℝ) (x y : Row) (q : ℕ) :
    val t (out x y q) = val t x - q * val t y := by
  simp only [val, out]; push_cast; ring

lemma D_nonneg (x : Row) : 0 ≤ D x := abs_nonneg _

lemma D_lower {t : ℝ} {x : Row} (hx : 0 < val t x) (hu : val t x < 1) : 1 ≤ D x := by
  by_cases h : x.2 = 0
  · simp [val, h] at hx hu
    norm_cast at hu
    omega
  · unfold D
    exact_mod_cast (show 1 ≤ |x.2| by rw [abs_eq_max_neg]; omega)

lemma abs_change (t s : ℝ) (x : Row) :
    |val t x - val s x| = D x * |t-s| := by
  rw [show val t x - val s x = (x.2:ℝ)*(t-s) by unfold val; ring, abs_mul]; rfl

structure Call (t : ℝ) (x y : Row) (q : ℕ) : Prop where
  quot : 1 ≤ q
  upper : val t x ≤ 1
  pos : 0 < val t (out x y q)
  lt : val t (out x y q) < val t y

variable {t s A H P L B Z : ℝ} {n k : ℕ} {S : Finset Row} {x y : Row} {q : ℕ}

lemma Call.divisor (c : Call t x y q) : 0 < val t y := c.pos.trans c.lt
lemma Call.small (c : Call t x y q) : val t (out x y q) < 1 := by
  have he := val_out t x y q
  have hq : (1:ℝ) ≤ q := by exact_mod_cast c.quot
  nlinarith [c.lt,c.divisor,c.pos,c.upper]

/-- All earlier rows stay in the store, including any no longer in use. -/
inductive Path (t : ℝ) : ℕ → Finset Row → Prop
  | start : Path t 0 base
  | step {n : ℕ} {S : Finset Row} {x y : Row} {q : ℕ} : Path t n S → x ∈ S → y ∈ S → Call t x y q →
      Path t (n+1) (insert (out x y q) S)

def Cap (t P : ℝ) (S : Finset Row) : Prop := ∀ x ∈ S, D x ≤ P * val t x
def Floor (t L : ℝ) (S : Finset Row) : Prop := ∀ x ∈ S, 1 ≤ L * val t x
def Ahead (t L : ℝ) (S : Finset Row) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ q, Call t x y q → 1 ≤ L * val t (out x y q)

lemma Path.pos (h : Path t n S) (ht : 0 < t) : ∀ z ∈ S, 0 < val t z := by
  induction h with
  | start => simp [base, val, ht]
  | step _ _ _ c ih =>
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact c.pos
    · exact ih z h

lemma Path.size (h : Path t n S) : S.card ≤ n+2 := by
  induction h with
  | start => decide
  | step _ _ _ _ ih => exact (card_insert_le _ _).trans (by omega)

lemma Cap.mono (h : Cap t P S) (hp : ∀ z ∈ S, 0 < val t z) (he : P ≤ H) :
    Cap t H S := fun x hx => (h x hx).trans (by gcongr; exact (hp x hx).le)

lemma Floor.mono (h : Floor t P S) (hp : ∀ z ∈ S, 0 < val t z) (he : P ≤ H) :
    Floor t H S := fun x hx => (h x hx).trans (by gcongr; exact (hp x hx).le)

lemma Call.slope (c : Call t x y q) (hp : 0 ≤ P) (hx : D x ≤ P * val t x)
    (hy : D y ≤ P * val t y) : D (out x y q) ≤ 2*P := by
  have hd : D (out x y q) ≤ D x + q*D y := by
    unfold D out
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    simpa [abs_mul] using abs_sub (x.2:ℝ) ((q:ℝ)*y.2)
  have hxy : (q:ℝ)*val t y ≤ 1 := by linarith [c.pos, val_out t x y q, c.upper]
  nlinarith [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg q), mul_le_mul_of_nonneg_left hxy hp, c.upper]

/-- Regularity is needed only up to Z. Zero is included to rule out a
small-denominator ratio at the end of a successful computation. -/
def Regular (t B Z : ℝ) : Prop :=
  ∀ z : Row, 1 ≤ D z → D z ≤ Z → 0 ≤ val t z → 1 ≤ B * D z * val t z

/-- The final slope is tested relative to the divisor, before division by the
new output. This is the only additional grid estimate used in the proof. -/
def Controlled (t B Z : ℝ) (k : ℕ) : Prop :=
  ∀ n ≤ k, ∀ S, Path t n S → ∀ P, 1 ≤ P → P ≤ Z → Cap t P S →
    ∀ x ∈ S, ∀ y ∈ S, ∀ q, Call t x y q → D (out x y q) ≤ P * val t y →
      D (out x y q) ≤ B * P * val t (out x y q)

lemma estimate (h : Controlled t B Z k) (ht : 0 < t) (hk : n ≤ k)
    (hs : Path t n S) (hp : 1 ≤ P) (hb : P ≤ Z) (cap : Cap t P S)
    (hx : x ∈ S) (hy : y ∈ S) (c : Call t x y q) (hz : D (out x y q) ≤ Z * val t y) :
    D (out x y q) ≤ B * P * val t (out x y q) ∨ 1 ≤ B * val t (out x y q) / val t y := by
  rcases le_total (D (out x y q)) (P * val t y) with hu|hu
  · exact .inl (h n hk S hs P hp hb cap x hx y hy q c hu)
  right
  let z := out x y q
  have hd : 0 < D z := lt_of_lt_of_le zero_lt_one (D_lower c.pos c.small)
  have hv := c.divisor
  have hm := (le_div_iff₀ hv).mpr hu
  have he := h n hk S hs (D z / val t y) (hp.trans hm) ((div_le_iff₀ hv).mpr hz)
    (cap.mono (hs.pos ht) hm) x hx y hy q c (by rw [div_mul_cancel₀ _ hv.ne'])
  apply le_of_mul_le_mul_left _ hd
  calc D z * 1 = D z := mul_one _
       _ ≤ _ := he
       _ = _ := by unfold z; ring

lemma Call.loss (c : Call t x y q) (hB : 0 < B) (hp : P * val t y ≤ 2 * D (out x y q))
    (he : D (out x y q) ≤ B * P * val t (out x y q) ∨
       1 ≤ B * val t (out x y q) / val t y) :
    val t y ≤ 2 * B * val t (out x y q) := by
  rcases he with he|he
  · have hd := D_lower c.pos c.small
    have hz := c.pos
    have hy := c.divisor
    have hP : 0 < P := pos_of_mul_pos_left (by linarith : 0 < P * (B * val t (out x y q)))
      (mul_pos hB hz).le
    apply le_of_mul_le_mul_left _ hP
    nlinarith
  · rw [le_div_iff₀ c.divisor] at he
    nlinarith [c.pos]

end
end ShortGCD.Slope
