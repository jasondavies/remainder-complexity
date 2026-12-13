module

public import ShortGCD.Acceleration.Substitution

@[expose] public section

/-! # Bounding the gcd of two differences by their determinant
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {C n N d j i t x y z a b q H : ℕ}
variable {u v : ℤ × ℤ}

variable {T : Finset ℕ} {f : Formula} {F P M : ℕ → Formula}

variable {B r s : ℕ}

private theorem dvd_abs {g x : ℕ} {z : ℤ} (h : (g:ℤ) ∣ z * x) : g ∣ z.natAbs * x := by
  obtain ⟨t,ht⟩ := h
  have he := congrArg Int.natAbs ht
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
  exact ⟨_,he⟩

theorem gcd_det (ha : 0 < a) (hu : small u (2^B)) (hv : small v (2^B))
    (hx : value a b u = x) (hy : value a b v = y) (hd : det u v ≠ 0) :
    Nat.gcd x y ≤ 2^(B+B+1) * Nat.gcd a b := by
  have ht : (det u v).natAbs ≤ 2^(B+B+1) := by
    apply le_trans (Int.natAbs_sub_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_mul,pow_succ',pow_add,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hu.1 hv.2) (Nat.mul_le_mul hu.2 hv.1)
  have hx' := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left x y)
  have hy' := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right x y)
  have h₁ : Nat.gcd x y ∣ (det u v).natAbs * a := by
    apply dvd_abs
    rw [show det u v*a = v.2*x-u.2*y by rw [← hx,← hy]; unfold det value; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hx' v.2) (dvd_mul_of_dvd_right hy' u.2)
  have h₂ : Nat.gcd x y ∣ (det u v).natAbs * b := by
    apply dvd_abs
    rw [show det u v*b = u.1*y-v.1*x by rw [← hx,← hy]; unfold det value; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hy' u.1) (dvd_mul_of_dvd_right hx' v.1)
  have hm := Nat.dvd_gcd h₁ h₂
  rw [Nat.gcd_mul_left] at hm
  exact (Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr hd)
    (Nat.gcd_pos_of_pos_left b ha)) hm).trans (Nat.mul_le_mul_right _ ht)

def gapRow (e : ℕ → ℕ) (F : ℕ → Formula) (a b : ℕ) :=
  submul ((F b).row e) ((F a).row e) 1

/-- Rows of the two positive differences from disjoint pairs. -/
def DisjointGaps (e : ℕ → ℕ) (T : Finset ℕ) (F : ℕ → Formula) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a < b → ∀ x ∈ T, x ≠ a → x ≠ b →
    ∀ y ∈ T, y ≠ a → y ≠ b → x < y →
    det (gapRow e F a b) (gapRow e F x y) ≠ 0

theorem height_mono (hc : 0 < C) (n : ℕ) : Monotone (height C n) :=
  monotone_nat_of_le_succ (height_increase hc n)

theorem Available.gap (p : Available e n d T F)
    (hc : 0 < C) (s : Window.Bounded C e N)
    (hr : EnoughRoom C n t N) (ht : d+1 ≤ t)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a < b) :
    small (gapRow e F a b) (2^height C n t) ∧
    value (e 0) (e 1) (gapRow e F a b) = ↑(b-a:ℕ) := by
  have hl := height_lower hc n t
  unfold EnoughRoom at hr
  have hn : n ≤ N := by omega
  have hd := height_mono hc n (show d ≤ t by omega)
  have hi : 2*(height C n d+1)+1 ≤ N := by omega
  have h₁ := p.legal a ha
  have h₂ := p.legal b hb
  constructor
  · have hu := (h₂.bound hc s hi).submul (h₁.bound hc s hi) (le_refl 1)
    rw [show 1+1 = 2 by rfl,← pow_succ'] at hu
    have := height_next hc n d
    exact hu.mono (exp_le ((show height C n d+1 ≤ height C n (d+1) by omega).trans
      (height_mono hc n ht)))
  · rw [gapRow,value_submul,h₁.value s.toSegment hn,h₂.value s.toSegment hn,
      p.run a ha,p.run b hb,Nat.cast_sub hab.le,Nat.cast_one,one_mul]
theorem Available.pair_bound (p : Available e n d T F)
    (hc : 0 < C) (s : Window.Bounded C e N)
    (hr : EnoughRoom C n t N) (ht : d+1 ≤ t)
    (h : DisjointGaps e T F) (ha : a ∈ T) (hb : b ∈ T) (hab : a < b)
    (hx : x ∈ T) (hxa : x ≠ a) (hxb : x ≠ b)
    (hy : y ∈ T) (hya : y ≠ a) (hyb : y ≠ b) (hne : x ≠ y) :
    Nat.gcd (b-a) (Nat.dist x y) ≤ cost (height C n t) (Nat.gcd (e 0) (e 1)) := by
  obtain ⟨hu,he⟩ := p.gap hc s hr ht ha hb hab
  have hp := s.pos 0 (Nat.zero_le _)
  rw [cost,← two_mul,← pow_succ']
  rcases lt_or_gt_of_ne hne with hxy|hxy
  · rw [Nat.dist_eq_sub_of_le hxy.le]
    obtain ⟨hv,hf⟩ := p.gap hc s hr ht hx hy hxy
    exact gcd_det hp hu hv he hf (h _ ha _ hb hab _ hx hxa hxb _ hy hya hyb hxy)
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hxy.le]
    obtain ⟨hv,hf⟩ := p.gap hc s hr ht hy hx hxy
    exact gcd_det hp hu hv he hf (h _ ha _ hb hab _ hy hya hyb _ hx hxa hxb hxy)

/-- A cap on the ratio of any point to the smallest gap. It depends on
the height available in the reserve, even for an arbitrarily loose
input precision parameter. -/
theorem Available.ratio (p : Available e n d T F)
    (hc : 0 < C) (s : Window.Bounded C e N)
    (hr : EnoughRoom C n t N) (ht : d+2 ≤ t)
    (hx : x ∈ T) (ha : a ∈ T) (hb : b ∈ T) (hab : a < b) (h : b < 2*a) :
    x ≤ 2^height C n t * (b-a) := by
  have hl := height_lower hc n t
  unfold EnoughRoom at hr
  have hn : n ≤ N := by omega
  have get {y} (hy : y ∈ T) : Get (Entries e n) d y := by
    simpa only [p.run _ hy] using (p.legal _ hy).get
  have hu : x ≤ e 0 := (get hx).le (by
    rintro _ ⟨i,hi,rfl⟩
    exact s.toSegment.mono (Nat.zero_le _) (hi.trans hn))
  have hg : Get (Entries e n) (d+1) (b-a) :=
    (get hb).difference (get ha) (by omega) (by omega)
  let j := 2*(height C n (d+1)+1)+1
  have hd := height_mono hc n (show d+1 ≤ t by omega)
  have hj : j ≤ N := by unfold j; omega
  have hv := positive_later s.toSegment hj (height_of_get hc s hj hg) (Nat.sub_pos_of_lt hab)
  have hz : C*j ≤ height C n t := by
    have := height_next hc n (d+1)
    exact (show C*j ≤ height C n (d+1+1) by unfold j; omega).trans (height_mono hc n ht)
  exact hu.trans ((s.bound _ hj).trans (Nat.mul_le_mul (exp_le hz) hv))

end ShortGCD.Acceleration.Formal
