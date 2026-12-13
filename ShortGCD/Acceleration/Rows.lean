module

public import ShortGCD.Acceleration.Pivot
public import ShortGCD.Deterministic.LocalHeight

@[expose] public section

/-! # A bound on a gcd from one signed coefficient

Every Euclidean operand to the left of the cut, and every expression
obtained from these by remainders, lies in the integer span of the
adjacent pair at the cut.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {i j n h N U V x y d W t b c A M X : ℕ} {p q : ℤ}


def Row (U V x : ℕ) (p : ℤ) : Prop :=
  ∃ z : ℤ, (x:ℤ) = p*V + z*U

namespace Row

theorem mod (ha : Row U V x p) : Row U V (x%U) p := by
  obtain ⟨a,ha⟩ := ha
  refine ⟨a-↑(x/U),?_⟩
  have hv : (↑(x%U):ℤ) + ↑(x/U)*(U:ℤ) = x := by
    exact_mod_cast (by rw [mul_comm _ U,Nat.mod_add_div] : x%U + x/U*U = x)
  linear_combination hv + ha

theorem sub (ha : Row U V x p) (hb : Row U V y q) (hle : y ≤ x) : Row U V (x-y) (p-q) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  refine ⟨a-b,?_⟩
  rw [Nat.cast_sub hle]
  linear_combination ha - hb

theorem adjust (ha : Row U V x p) (hb : Row U V y q)
    (he : X + b*y = M*x) : Row U V X ((M:ℤ)*p-b*q) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨c,hb⟩ := hb
  refine ⟨M*a-b*c,?_⟩
  have h : (X:ℤ)+b*y=M*x := by exact_mod_cast he
  linear_combination h + M*ha - b*hb

private theorem div_abs {D : ℤ} (h : (d:ℤ) ∣ D * x) : d ∣ D.natAbs * x := by
  obtain ⟨t,ht⟩ := h
  have he := congrArg Int.natAbs ht
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
  exact ⟨_,he⟩

theorem small (hx : Row U V x p) (hy : Row U V y q)
    (hu : 0 < U) (hx' : x ≤ U) (hy' : y ≤ U)
    (hp : p.natAbs ≤ W) (hq : q.natAbs ≤ W)
    (hne : q.natAbs*x ≠ p.natAbs*y) :
    Nat.gcd x y ≤ (W+W)*Nat.gcd V U := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  let D := q*a-p*b
  have he : D*U = q*x-p*y := by rw [ha,hb]; dsimp [D]; ring
  have he' : D*V = a*y-b*x := by rw [ha,hb]; dsimp [D]; ring
  have hn : D ≠ 0 := by
    intro h
    rw [h,zero_mul,eq_comm,sub_eq_zero] at he
    have := congrArg Int.natAbs he
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at this
    exact hne this
  have h₁ : D.natAbs ≤ W+W := by
    apply Nat.le_of_mul_le_mul_right _ hu
    rw [← Int.natAbs_natCast U,← Int.natAbs_mul,he]
    refine (Int.natAbs_sub_le ..).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hq hx') (Nat.mul_le_mul hp hy')
  have hd : (Nat.gcd x y:ℤ) ∣ (x:ℤ) := by exact_mod_cast Nat.gcd_dvd_left x y
  have hd' : (Nat.gcd x y:ℤ) ∣ (y:ℤ) := by exact_mod_cast Nat.gcd_dvd_right x y
  have h₂ : Nat.gcd x y ∣ D.natAbs * U :=
    div_abs (he.symm ▸ dvd_sub (dvd_mul_of_dvd_right hd q) (dvd_mul_of_dvd_right hd' p))
  have h₃ : Nat.gcd x y ∣ D.natAbs * V :=
    div_abs (he'.symm ▸ dvd_sub (dvd_mul_of_dvd_right hd' a) (dvd_mul_of_dvd_right hd b))
  have hh := Nat.dvd_gcd h₃ h₂
  rw [Nat.gcd_mul_left] at hh
  refine (Nat.le_of_dvd ?_ hh).trans (Nat.mul_le_mul_right _ h₁)
  exact Nat.mul_pos (Int.natAbs_pos.mpr hn) (Nat.gcd_pos_of_pos_right _ hu)

end Row


/-- The nonnegative coefficients of the original entries are ordered by
their position in the segment. -/
def prev (e : ℕ → ℕ) (h : ℕ) := e (h-1)

structure Coefficient (e : ℕ → ℕ) (h i b : ℕ) : Prop where
  pos : 0 < b
  lower : b * prev e h ≤ e i
  upper : e i ≤ 2*b * prev e h
  row : Row (e h) (prev e h) (e i) b

theorem coefficient (s : Segment e N) (hi : i < h) (hh : h ≤ N) :
    ∃ b, Coefficient e h i b := by
  obtain ⟨b,c,he,hc⟩ := s.basis (j:=h-1) (i:=i) (by omega) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ h by omega)] at he
  change e i = b*prev e h + c*e h at he
  have hu : e h ≤ prev e h := s.mono (Nat.sub_le ..) hh
  have hp := s.pos i (by omega)
  have ht := Nat.mul_le_mul hc hu
  have hb : 0 < b := by
    by_contra! hf
    rw [show b = 0 by omega,zero_mul] at he ht
    omega
  refine ⟨b,hb,by omega,by rw [mul_assoc]; omega,c,by exact_mod_cast he⟩

theorem Coefficient.bound (f : Coefficient e h i b)
    (s : Segment e N) (hh : h ≤ N) (ht : e i ≤ W * e h) : b ≤ W := by
  have hv : e h ≤ prev e h := s.mono (Nat.sub_le ..) hh
  exact Nat.le_of_mul_le_mul_right
    (((Nat.mul_le_mul_left _ hv).trans f.lower).trans ht) (s.pos _ hh)

theorem Coefficient.jump (f : Coefficient e h i b)
    (g : Coefficient e h j c) (s : Segment e N) (hh : h ≤ N)
    (ht : 2^t * (2*e j) ≤ e i) : 2^t * c ≤ b := by
  have hv : 0 < prev e h := s.pos _ (by omega)
  have hs := (Nat.mul_le_mul_left (2^t) (Nat.mul_le_mul_left 2 g.lower)).trans
    (ht.trans f.upper)
  rw [mul_left_comm _ 2,← mul_assoc (2^t),mul_assoc 2 b] at hs
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left hs (by decide)) hv

theorem Coefficient.residue (f : Coefficient e h i b) :
    Row (e h) (prev e h) (e i%e h) b := f.row.mod

theorem gcd_at (s : Segment e N) (hh : 0 < h) (hn : h ≤ N) :
    Nat.gcd (prev e h) (e h) = Nat.gcd (e 0) (e 1) := by
  have := s.gcd (h-1) (by omega)
  rwa [Nat.sub_add_cancel hh] at this

end ShortGCD.Acceleration
