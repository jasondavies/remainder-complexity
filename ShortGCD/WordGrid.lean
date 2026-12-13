module

public import ShortGCD.WordTable

@[expose] public section

/-! # Circuits for accessing the two parts of the table -/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item

variable {M : Device} {D d j p q r a b : ℕ} {S : Finset Item} {x y : ℝ}

namespace Device.Reach

theorem addN (h : M.Reach S d (word a)) (g : M.Reach S d (word b))
    (hs : a+b ≤ M.B^2) : M.Reach S (d+1) (word ↑(a+b)) := by
  rw [Nat.cast_add]
  exact h.addW g (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hs)

theorem mulN (h : M.Reach S d (word a)) (g : M.Reach S d (word b))
    (hs : a*b ≤ M.B^2) : M.Reach S (d+1) (word ↑(a*b)) := by
  rw [Nat.cast_mul]
  exact h.mulW g (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hs)

theorem subN (h : M.Reach S d (word a)) (g : M.Reach S d (word b))
    (hle : b ≤ a) (hs : a-b ≤ M.B^2) : M.Reach S (d+1) (word ↑(a-b:ℕ)) := by
  have hb : (b:ℝ) ≤ a := by exact_mod_cast hle
  rw [Nat.cast_sub hle]
  refine h.subW g ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hb),← Nat.cast_sub hle]
  exact_mod_cast hs

end Device.Reach

def constants (D B : ℕ) : Finset ℕ := {0,1,2,3,D,D^8,D^12,B,B/2}

/-- Interface between numerical table operations and the rest of the circuit. -/
structure Fast (M : Device) (D : ℕ) : Prop where
  large : 16 ≤ D
  room : D^32 ≤ M.B
  consts : constants D M.B ⊆ M.consts
  cap : Grid.size D ≤ M.cap
  good : Grid.Table D M.table

namespace Fast

variable (F : Fast M D)

include F

theorem D_pos : 0 < D := by have := F.large; omega

theorem B_pos : 0 < M.B := lt_of_lt_of_le (pow_pos F.D_pos _) F.room

theorem room_sq : M.B ≤ M.B^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ F.B_pos

theorem power (h : j ≤ 32) : D^j ≤ M.B := (Nat.pow_le_pow_right F.D_pos h).trans F.room

theorem powerR (h : j ≤ 32) : (D:ℝ)^j ≤ M.B := by exact_mod_cast F.power h

theorem size : Grid.size D ≤ M.B^2 := by
  have h₁ : 3 ≤ D := le_trans (by decide) F.large
  unfold Grid.size
  exact (Nat.mul_le_mul h₁ (F.power (by decide))).trans
    (by rw [sq]; exact Nat.mul_le_mul (by simpa using F.power (j:=1) (by decide)) le_rfl)

theorem load (h : a ∈ constants D M.B) : M.Reach S d (word a) := .const (F.consts h)

theorem correct {m : ℕ} (h : M.Reach S d (word a)) (h₁ : a ≤ m) (h₂ : m ≤ a+1)
    (h₃ : m ≤ M.B^2) : M.Reach S (d+1) (word m) := by
  rcases h₁.eq_or_lt with e|e
  · subst m; exact h.depth (by omega)
  · have he : m = a+1 := by omega
    subst m
    exact h.addN (F.load (by simp [constants])) h₃


theorem bin {k : ℕ} (hk : k = 1 ∨ k = M.B)
    (h : M.Reach S d (word x)) (h0 : 0 ≤ x/k) (h1 : x/k ≤ (D:ℝ)^2) :
    M.Reach S (d+2) (word (Grid.bin D (x/k))) := by
  have hp := F.B_pos
  have hk' : (0:ℝ) < k := by rcases hk with rfl|rfl <;> positivity
  have hkp : (k:ℝ) ≤ M.B := by exact_mod_cast (show k ≤ M.B by omega)
  have hx : 0 ≤ x := by simpa using (le_div_iff₀ hk').mp h0
  have hsize : |(↑(D^8:ℕ):ℝ)*x| ≤ (M.B:ℝ)^2 := by
    rw [abs_of_nonneg (by positivity),Nat.cast_pow]
    calc
      _ ≤ (D:ℝ)^8*(D^2*k) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hk').mp h1) (by positivity)
      _ = (D:ℝ)^10*k := by ring
      _ ≤ (M.B:ℝ)*(M.B:ℝ) := mul_le_mul (F.powerR (by decide)) hkp hk'.le (by positivity)
      _ = _ := (sq _).symm
  have he := (F.load (a:=D^8) (S:=S) (d:=d) (by simp [constants])).mulW h hsize
  have hle := (Grid.bin_lt F.large h0 h1).le.trans ((F.power (by decide)).trans F.room_sq)
  unfold Grid.bin at *
  rw [← mul_div_assoc,← Nat.cast_pow] at hle ⊢
  exact he.extract (by positivity) hk hle

theorem lookup {k : ℕ} (hk : k = 1 ∨ k = M.B)
    (hu : M.Reach S d (word x)) (hv : M.Reach S d (word y))
    (h : Grid.Box D (x/k) (y/k)) (hj : j ≤ 2)
    (hsize : M.table (3*Grid.index D (x/k) (y/k)+j) ≤ M.B^2) :
    M.Reach S (d+7) (word (M.table (3*Grid.index D (x/k) (y/k)+j))) := by
  have h1 := F.bin hk hu h.1 h.2.1
  have h2 := F.bin hk hv h.2.2.1 h.2.2.2
  let u := Grid.bin D (x/k)
  let v := Grid.bin D (y/k)
  let i := Grid.index D (x/k) (y/k)
  have hc : 3*i+j < Grid.size D := by
    have ht : i < D^24 := Grid.index_lt F.large h
    unfold Grid.size
    omega
  have hb := hc.le.trans F.size
  have hi : u*D^12+v = i := rfl
  have h3 := h1.mulN (F.load (a:=D^12) (by simp [constants])) (by change u*D^12 ≤ _; omega)
  have h4 : M.Reach S (d+4) (word i) :=
    h3.addN (h2.depth (by omega)) (by change u*D^12+v ≤ _; omega)
  have h5 := (F.load (a:=3) (by simp [constants])).mulN h4 (by omega)
  have hm : j ∈ constants D M.B := by
    interval_cases j <;> simp [constants]
  have h6 := h5.addN (F.load hm) hb
  exact h6.lookup (hc.trans_le F.cap) hsize


theorem approximation (hu : M.Reach S d (word x)) (hv : M.Reach S d (word y))
    (h : Grid.Near D x y) : ∃ p q : ℕ, Grid.Short D x y p q ∧
      M.Reach S (d+7) (word p) ∧ M.Reach S (d+7) (word q) := by
  have ha := F.good.approx x y h
  refine ⟨_,_,ha,?_,?_⟩
  · have hsize := ha.2.2.1.trans ((F.power (by decide)).trans F.room_sq)
    simpa using F.lookup (k:=1) (j:=0) (.inl rfl) hu hv (by simpa using h.quot.box)
      (by decide) (by simpa using hsize)
  · have hsize := ha.2.1.trans ((F.power (by decide)).trans F.room_sq)
    simpa using F.lookup (k:=1) (j:=1) (.inl rfl) hu hv (by simpa using h.quot.box)
      (by decide) (by simpa using hsize)

theorem quotient {k : ℕ} (hk : k = 1 ∨ k = M.B)
    (hu : M.Reach S d (word x)) (hv : M.Reach S d (word y))
    (h : Grid.Quot D (x/k) (y/k)) :
    M.Reach S (d+8) (word ⌊y/x⌋₊) := by
  have hp := F.B_pos
  have hk' : (k:ℝ) ≠ 0 := by rcases hk with rfl|rfl <;> positivity
  have hbound := h.bound.trans ((F.power (by decide)).trans F.room_sq)
  have hdiv := F.good.divide _ _ h
  dsimp only at hdiv
  rw [div_div_div_cancel_right₀ hk'] at hbound hdiv
  obtain ⟨hle,hge⟩ := hdiv
  exact F.correct (F.lookup hk hu hv h.box (by decide : 2 ≤ 2) (hle.trans hbound))
    hle hge hbound

end Fast

end ShortGCD.FixedRegister.Pulses
