module

public import ShortGCD.WordFlow
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

@[expose] public section

/-! # A single table for approximations and long division

The first two entries at a grid point choose a short integer combination
of the two coordinates. The third entry determines one quotient digit
up to adding one. All estimates are uniform on the entire cell, including
its lower edges.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

namespace Grid

variable {D i j p q : ℕ} {x x' y y' : ℝ}

def bin (D : ℕ) (x : ℝ) : ℕ := ⌊(D:ℝ)^8*x⌋₊
def index (D : ℕ) (x y : ℝ) : ℕ := bin D x * D^12 + bin D y
def size (D : ℕ) := 3*D^24

def Box (D : ℕ) (x y : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ (D:ℝ)^2 ∧ 0 ≤ y ∧ y ≤ (D:ℝ)^2

def Near (D : ℕ) (x y : ℝ) : Prop := 1 ≤ x ∧ x ≤ D ∧ 0 ≤ y ∧ y ≤ x

def Quot (D : ℕ) (x y : ℝ) : Prop :=
  1 ≤ x ∧ x ≤ D ∧ 0 ≤ y ∧ y ≤ (D:ℝ)^2

def Short (D : ℕ) (x y : ℝ) (p q : ℕ) : Prop :=
  0 < q ∧ q ≤ D^3 ∧ p ≤ D^3 ∧ |(q:ℝ)*y-p*x| < 1

structure Table (D : ℕ) (f : ℕ → ℕ) : Prop where
  approx : ∀ x y, Near D x y →
    Short D x y (f (3*index D x y)) (f (3*index D x y+1))
  divide : ∀ x y, Quot D x y →
    let u := f (3*index D x y+2)
    u ≤ ⌊y/x⌋₊ ∧ ⌊y/x⌋₊ ≤ u+1

lemma Near.quot (h : Near D x y) : Quot D x y := by
  obtain ⟨hx,hx',hy,hy'⟩ := h
  exact ⟨hx,hx',hy,by nlinarith⟩

lemma Quot.box (h : Quot D x y) : Box D x y := by
  obtain ⟨hx,hx',hy,hy'⟩ := h
  exact ⟨by linarith,by nlinarith,hy,hy'⟩

lemma Quot.bound (h : Quot D x y) : ⌊y/x⌋₊ ≤ D^2 := by
  have ht : y/x ≤ (D:ℝ)^2 := (div_le_self h.2.2.1 h.1).trans h.2.2.2
  exact_mod_cast (Nat.floor_le (by have := h.1; have := h.2.2.1; positivity : 0 ≤ y/x)).trans ht

variable (hD : 16 ≤ D)
include hD

lemma bin_lt (hx0 : 0 ≤ x) (hx : x ≤ (D:ℝ)^2) : bin D x < D^12 := by
  have hpos : (1:ℝ) < D := by exact_mod_cast (show 1 < D by omega)
  have ht : (D:ℝ)^8*x < D^12 := calc
    _ ≤ (D:ℝ)^8*D^2 := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = (D:ℝ)^(8+2) := (pow_add ..).symm
    _ < _ := pow_lt_pow_right₀ hpos (by decide)
  exact (Nat.floor_lt (by positivity)).mpr (by push_cast; exact ht)

lemma index_lt (h : Box D x y) : index D x y < D^24 := by
  have hx := bin_lt hD h.1 h.2.1
  have hy := bin_lt hD h.2.2.1 h.2.2.2
  have h₁ := Nat.mul_le_mul_right (D^12) hx
  rw [Nat.succ_mul,← pow_add] at h₁
  change _ ≤ D^24 at h₁
  unfold index
  omega

lemma index_injective (h : Box D x y) (h' : Box D x' y') (hi : index D x y = index D x' y') :
    bin D x = bin D x' ∧ bin D y = bin D y' := by
  have hy := bin_lt hD h.2.2.1 h.2.2.2
  have hy' := bin_lt hD h'.2.2.1 h'.2.2.2
  unfold index at hi
  have he := congrArg (· % D^12) hi
  simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hy'] at he
  refine ⟨?_,he⟩
  rw [he] at hi
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_right_cancel hi)


private lemma same_bin (hx : 0 ≤ x) (hx' : 0 ≤ x') (he : bin D x = bin D x')
    (hp : p ≤ D^3) : |(p:ℝ)*(x-x')| < 1/4 := by
  have hd : (16:ℝ) ≤ D := by exact_mod_cast hD
  have h1 := Nat.floor_le (by positivity : 0 ≤ (D:ℝ)^8*x)
  have h2 := Nat.floor_le (by positivity : 0 ≤ (D:ℝ)^8*x')
  have h3 := Nat.lt_floor_add_one ((D:ℝ)^8*x)
  have h4 := Nat.lt_floor_add_one ((D:ℝ)^8*x')
  unfold bin at he
  rw [he] at h1 h3
  have h : (D:ℝ)^8*|x-x'| < 1 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (D:ℝ)^8),← abs_mul,abs_lt]
    constructor <;> linarith
  have hb : (4:ℝ)*p ≤ (D:ℝ)^8 := by
    calc (4:ℝ)*p
      _ ≤ (D:ℝ)*D^3 := mul_le_mul (by linarith) (by exact_mod_cast hp) (by positivity) (by positivity)
      _ = (D:ℝ)^4 := (pow_succ' ..).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  rw [abs_mul,Nat.abs_cast]
  linarith [mul_le_mul_of_nonneg_right hb (abs_nonneg (x-x'))]

private lemma linear_close (h : Box D x y) (h' : Box D x' y')
    (hi : index D x y = index D x' y') (hp : p ≤ D^3) (hq : q ≤ D^3) :
    |((q:ℝ)*y-p*x)-(q*y'-p*x')| < 1/2 := by
  obtain ⟨he,he'⟩ := index_injective hD h h' hi
  have hx := abs_lt.mp (same_bin hD h.1 h'.1 he hp)
  have hy := abs_lt.mp (same_bin hD h.2.2.1 h'.2.2.1 he' hq)
  rw [abs_lt]
  constructor <;> linarith

private lemma digit_close (h : Quot D x y) (h' : Quot D x' y')
    (hi : index D x y = index D x' y') :
    ⌊y/x⌋₊ ≤ ⌊y'/x'⌋₊+1 := by
  let p := ⌊y'/x'⌋₊+1
  have hp : p ≤ D^3 := by
    have hD' := Nat.mul_le_mul_left (D^2) (show 2 ≤ D by omega)
    have hp : 0 < D^2 := by positivity
    have hq := h'.bound
    unfold p
    rw [show D^3 = D^2*D from pow_succ D 2]
    omega
  have h1 := linear_close hD h.box h'.box hi hp (show 1 ≤ D^3 from Nat.pos_of_ne_zero (by positivity))
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one h.1
  have hx' : 0 < x' := lt_of_lt_of_le zero_lt_one h'.1
  have h2 : y' < (p:ℝ)*x' := (div_lt_iff₀ hx').mp (by
    unfold p
    push_cast
    exact Nat.lt_floor_add_one _)
  have h3 : y/x < (p:ℝ)+1 := (div_lt_iff₀ hx).mpr (by
    norm_num at h1
    linarith [le_abs_self (y-(p:ℝ)*x-(y'-p*x')),h.1])
  change ⌊y/x⌋₊ ≤ p
  exact Nat.le_of_lt_succ ((Nat.floor_lt (div_nonneg h.2.2.1 hx.le)).mpr
    (by push_cast; exact h3))


private lemma short_at (h : Near D x y) :
    ∃ p q : ℕ, 0 < q ∧ q ≤ D^3 ∧ p ≤ D^3 ∧ |(q:ℝ)*y-p*x| < 1/2 := by
  obtain ⟨hx,hx',hy,hy'⟩ := h
  have hpos : 0 < x := by linarith
  obtain ⟨a,b,hb,hb',he⟩ := Real.exists_int_int_abs_mul_sub_le (y/x)
    (by positivity : 0 < D^3)
  push_cast at he
  have hd : (16:ℝ) ≤ D := by exact_mod_cast hD
  have hD' : (D:ℝ)^2 ≤ (D:ℝ)^3 := pow_le_pow_right₀ (by linarith) (by decide)
  have h1 : 1/((D:ℝ)^3+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith [pow_pos (by linarith : (0:ℝ) < D) 3])
  have hr := abs_lt.mp (he.trans_lt h1)
  have hq : (0:ℝ) < b := by exact_mod_cast hb
  have hlo : (0:ℤ) ≤ a := by
    by_contra! h
    have ha : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    linarith [mul_nonneg hq.le (div_nonneg hy hpos.le)]
  have hhi : a ≤ b := by
    by_contra! h
    have ha : (b:ℝ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a by omega)
    linarith [mul_le_of_le_one_right hq.le ((div_le_one hpos).mpr hy')]
  refine ⟨a.toNat,b.toNat,by omega,by omega,by omega,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hb.le,← Int.cast_natCast,Int.toNat_of_nonneg hlo]
  have h2 : (1/((D:ℝ)^3+1))*x < 1/2 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  have h3 := (mul_le_mul_of_nonneg_right he hpos.le).trans_lt h2
  rw [← abs_of_pos hpos,← abs_mul,sub_mul,mul_assoc] at h3
  rw [abs_of_pos hpos,div_mul_cancel₀ _ hpos.ne'] at h3
  exact h3

private lemma approximation_cell (j : ℕ) :
    ∃ p q : ℕ, ∀ x y, Near D x y → index D x y = j → Short D x y p q := by
  by_cases h : ∃ x y, Near D x y ∧ index D x y = j
  · obtain ⟨x,y,hn,rfl⟩ := h
    obtain ⟨p,q,hq,hq',hp,hshort⟩ := short_at hD hn
    refine ⟨p,q,?_⟩
    intro u v hu hi
    have hclose := linear_close hD hu.quot.box hn.quot.box hi hp hq'
    exact ⟨hq,hq',hp,by
      rw [abs_lt]
      constructor <;> linarith [abs_lt.mp hclose,abs_lt.mp hshort]⟩
  exact ⟨0,0,fun x y h₁ h₂ => (h ⟨x,y,h₁,h₂⟩).elim⟩

private lemma quotient_cell (j : ℕ) :
    ∃ a : ℕ, ∀ x y, Quot D x y → index D x y = j →
      a ≤ ⌊y/x⌋₊ ∧ ⌊y/x⌋₊ ≤ a+1 := by
  classical
  let P := fun a => ∃ x y, Quot D x y ∧ index D x y = j ∧ ⌊y/x⌋₊ = a
  by_cases h : ∃ a, P a
  · obtain ⟨x,y,h₁,h₂,h₃⟩ := Nat.find_spec h
    refine ⟨Nat.find h,?_⟩
    intro u v hu hi
    refine ⟨Nat.find_min' h (show P ⌊v/u⌋₊ from ⟨u,v,hu,hi,rfl⟩),?_⟩
    rw [← h₃]
    exact digit_close hD hu h₁ (hi.trans h₂.symm)
  exact ⟨0,fun x y h₁ h₂ => (h ⟨_,x,y,h₁,h₂,rfl⟩).elim⟩


/-- One numerical table, encoded by triples of adjacent entries. -/
theorem exists_table : ∃ f : ℕ → ℕ, Table D f := by
  choose p q hp using approximation_cell hD
  choose u hu using quotient_cell hD
  let f := fun j => if j%3 = 0 then p (j/3) else if j%3 = 1 then q (j/3) else u (j/3)
  have h₀ (j : ℕ) : f (3*j) = p j := by
    unfold f
    rw [show 3*j%3 = 0 by omega,show 3*j/3 = j by omega]
    simp
  have h₁ (j : ℕ) : f (3*j+1) = q j := by
    unfold f
    rw [show (3*j+1)%3 = 1 by omega,show (3*j+1)/3 = j by omega]
    simp
  have h₂ (j : ℕ) : f (3*j+2) = u j := by
    unfold f
    rw [show (3*j+2)%3 = 2 by omega,show (3*j+2)/3 = j by omega]
    simp
  refine ⟨f,⟨?_,?_⟩⟩
  · intro x y h
    rw [h₀,h₁]
    exact hp _ x y h rfl
  · intro x y h
    rw [h₂]
    exact hu _ x y h rfl

end Grid

end ShortGCD.FixedRegister.Pulses
