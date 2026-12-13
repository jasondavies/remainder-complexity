module

public import ShortGCD.WordTable
public import Mathlib.Data.Int.GCD

@[expose] public section

/-! # A gcd-preserving choice of table entries

A second row with determinant one gives an integer descent, including
inputs of rational slope. The real bounds hold throughout each cell,
so the same five entries suffice at every point of the cell.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses.Grid

variable {D p q r s u v : ℕ} {x y : ℝ}

structure Frame (p q r s : ℕ) : Prop where
  companion : s < q
  bound : r ≤ p+1
  det : q*r = p*s+1

theorem frame_of_coprime (h : p.Coprime q) (hq : 0 < q) : ∃ r s, Frame p q r s := by
  obtain ⟨s,hs,he⟩ := Nat.exists_mul_mod_eq_of_coprime (q-1) h hq.ne'
  rw [Nat.mod_eq_of_lt (show q-1 < q by omega)] at he
  refine ⟨p*s/q+1,s,hs,?_,?_⟩
  · have hl : p*s ≤ p*q := Nat.mul_le_mul_left p hs.le
    simpa [Nat.mul_div_cancel _ hq] using Nat.add_le_add_right (show p*s/q ≤ p*q/q from Nat.div_le_div_right hl) 1
  · rw [mul_add,mul_one]
    have hh := Nat.mod_add_div (p*s) q
    omega

/-- This is the absolute value of the row applied to (u,v). -/
def row (p q u v : ℕ) : ℕ := ((q:ℤ)*v-p*u).natAbs

private theorem divides_iff {d : ℕ} :
    d ∣ row p q u v ↔ (d:ℤ) ∣ (q:ℤ)*v-p*u := by
  rw [row,← Int.natCast_dvd_natCast,Int.dvd_natAbs]

theorem Frame.preserve (h : Frame p q r s) (u v : ℕ) :
    Nat.gcd (row p q u v) (row r s u v) = Nat.gcd u v := by
  have hc (d : ℕ) :
      d ∣ row p q u v ∧ d ∣ row r s u v ↔ d ∣ u ∧ d ∣ v := by
    rw [divides_iff,divides_iff,← Int.natCast_dvd_natCast (m:=d) (n:=u),
      ← Int.natCast_dvd_natCast (m:=d) (n:=v)]
    have he : (q:ℤ)*r-p*s = 1 := by
      have hd : (q:ℤ)*r=p*s+1 := by exact_mod_cast h.det
      omega
    constructor
    · rintro ⟨ha,hb⟩
      have H (x : ℤ) : ((q:ℤ)*r-p*s)*x = x := by rw [he,one_mul]
      constructor
      · convert dvd_sub (dvd_mul_of_dvd_right ha (s:ℤ)) (dvd_mul_of_dvd_right hb (q:ℤ)) using 1
        linear_combination -H u
      · convert dvd_sub (dvd_mul_of_dvd_right ha (r:ℤ)) (dvd_mul_of_dvd_right hb (p:ℤ)) using 1
        linear_combination -H v
    · rintro ⟨hu,hv⟩
      exact ⟨dvd_sub (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hu _),
        dvd_sub (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_right hu _)⟩
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd_iff.mpr ((hc _).mp (Nat.dvd_gcd_iff.mp dvd_rfl)))
    (Nat.dvd_gcd_iff.mpr ((hc _).mpr (Nat.dvd_gcd_iff.mp dvd_rfl)))

theorem Frame.reduce (h : Frame p q r s) (u v : ℕ) :
    Nat.gcd (row p q u v) (row r s u v % row p q u v) = Nat.gcd u v := by
  rw [Nat.gcd_comm,← Nat.gcd_rec,h.preserve]

theorem Frame.small (h : Frame p q r s) (hx : 0 < x) (hz : |(q:ℝ)*y-p*x| < x) :
    |(s:ℝ)*y-r*x| < 2*x := by
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt h.companion
  have hd : (q:ℝ)*r = p*s + 1 := by exact_mod_cast h.det
  have hs : (s:ℝ)+1 ≤ q := by exact_mod_cast h.companion
  have hid : (q:ℝ)*(s*y-r*x) = s*(q*y-p*x)-x := by linear_combination -x*hd
  apply lt_of_mul_lt_mul_left _ hq.le
  rw [← abs_of_pos hq,← abs_mul,hid,abs_of_pos hq]
  apply lt_of_le_of_lt (abs_sub _ _)
  rw [abs_mul,Nat.abs_cast,abs_of_pos hx]
  nlinarith [mul_le_mul_of_nonneg_left hz.le (by positivity : (0:ℝ) ≤ s)]

theorem row_scaled (p q u v : ℕ) {a : ℝ} (ha : 0 < a) :
    |(q:ℝ)*(a*v)-p*(a*u)| = a*row p q u v := by
  have h : (↑(row p q u v):ℝ) = |(q:ℝ)*v-p*u| := by
    rw [row,← Int.cast_natCast,Int.natCast_natAbs]
    push_cast
    rfl
  rw [h,show (q:ℝ)*(a*v)-p*(a*u) = a*(q*v-p*u) by ring,abs_mul,abs_of_pos ha]

private theorem shorten_primitive (h : Short D x y p q) :
    Short D x y (p / p.gcd q) (q / p.gcd q) := by
  let g := p.gcd q
  obtain ⟨hq,hqD,hpD,hz⟩ := h
  have hg := Nat.gcd_pos_of_pos_right p hq
  have gp : g*(p/g) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have gq : g*(q/g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine ⟨Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _)) hg,
    (Nat.div_le_self _ _).trans hqD,(Nat.div_le_self _ _).trans hpD,?_⟩
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  apply lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hg')
  rw [← abs_of_pos (show (0:ℝ) < g by linarith),← abs_mul,mul_sub,← mul_assoc,← mul_assoc,
    ← Nat.cast_mul,← Nat.cast_mul,gq,gp]
  exact hz

/-- Four entries for the two rows, then the ordinary division digit. -/
structure IntegralTable (D : ℕ) (f : ℕ → ℕ) : Prop where
  approx : ∀ x y, Near D x y →
    let j := 5*index D x y
    Short D x y (f j) (f (j+1)) ∧ Frame (f j) (f (j+1)) (f (j+2)) (f (j+3))
  divide : ∀ x y, Quot D x y →
    let a := f (5*index D x y + 4)
    a ≤ ⌊y/x⌋₊ ∧ ⌊y/x⌋₊ ≤ a+1

theorem integral_table (hD : 16 ≤ D) : ∃ f, IntegralTable D f := by
  obtain ⟨g,hg⟩ := exists_table hD
  have cell (j : ℕ) : ∃ p q r s, ∀ x y, Near D x y → index D x y = j →
      Short D x y p q ∧ Frame p q r s := by
    by_cases hj : ∃ x y, Near D x y ∧ index D x y = j
    · obtain ⟨x,y,hn,rfl⟩ := hj
      have h := hg.approx x y hn
      have hc := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ h.1)
        (m := g (3*index D x y))
      obtain ⟨r,s,hrs⟩ := frame_of_coprime hc (shorten_primitive h).1
      refine ⟨_,_,r,s,fun u v hv hi => ⟨?_,hrs⟩⟩
      have hu := shorten_primitive (hg.approx u v hv)
      rw [hi] at hu
      exact hu
    · exact ⟨0,0,0,0,fun x y hn hi => (hj ⟨x,y,hn,hi⟩).elim⟩
  choose p q r s h using cell
  let f := fun j : ℕ =>
    if j%5 = 0 then p (j/5) else if j%5 = 1 then q (j/5) else
    if j%5 = 2 then r (j/5) else if j%5 = 3 then s (j/5) else g (3*(j/5)+2)
  have h0 (j : ℕ) : f (5*j) = p j := by
    unfold f
    rw [show 5*j%5 = 0 by omega,show 5*j/5 = j by omega]
    simp
  have h1 (j : ℕ) : f (5*j+1) = q j := by
    unfold f
    rw [show (5*j+1)%5 = 1 by omega,show (5*j+1)/5 = j by omega]
    simp
  have h2 (j : ℕ) : f (5*j+2) = r j := by
    unfold f
    rw [show (5*j+2)%5 = 2 by omega,show (5*j+2)/5 = j by omega]
    simp
  have h3 (j : ℕ) : f (5*j+3) = s j := by
    unfold f
    rw [show (5*j+3)%5 = 3 by omega,show (5*j+3)/5 = j by omega]
    simp
  have h4 (j : ℕ) : f (5*j+4) = g (3*j+2) := by
    unfold f
    rw [show (5*j+4)%5 = 4 by omega,show (5*j+4)/5 = j by omega]
    simp
  refine ⟨f,⟨?_,?_⟩⟩
  · intro x y hn
    simpa only [h0,h1,h2,h3] using h _ x y hn rfl
  · intro x y hq
    simpa only [h4] using hg.divide x y hq

/-- An actual call at scale a on integer arguments. No irrationality assumption. -/
theorem IntegralTable.round {f : ℕ → ℕ} (F : IntegralTable D f)
    {a : ℝ} (ha : 0 < a) (hn : Near D (a*u) (a*v)) :
    let i := 5*index D (a*u) (a*v)
    let z := row (f i) (f (i+1)) u v
    let c := row (f (i+2)) (f (i+3)) u v
    a*z < 1 ∧ z < u ∧ c < 2*u ∧ Nat.gcd z c = Nat.gcd u v ∧
      Nat.gcd z (c%z) = Nat.gcd u v := by
  intro i z c
  obtain ⟨hs,hf⟩ := F.approx _ _ hn
  have hz := hs.2.2.2
  have hc := hf.small (zero_lt_one.trans_le hn.1) (hz.trans_le hn.1)
  rw [row_scaled _ _ _ _ ha] at hc hz
  refine ⟨hz,?_,?_,hf.preserve _ _,hf.reduce _ _⟩
  · exact_mod_cast lt_of_mul_lt_mul_left (hz.trans_le hn.1) ha.le
  · rw [mul_left_comm] at hc
    exact_mod_cast lt_of_mul_lt_mul_left hc ha.le

end ShortGCD.FixedRegister.Pulses.Grid
