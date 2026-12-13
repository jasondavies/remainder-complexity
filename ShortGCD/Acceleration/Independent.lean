module

public import ShortGCD.Acceleration.Guard

@[expose] public section

/-! # A small gcd forces independence of the generated rows
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {C n N d j i t x y z a b q H : ℕ}
variable {u v : ℤ × ℤ}

variable {f g : Formula}

/-- If the row of y is short and y/gcd(x,y) is long, any row of x is
independent of that row of y. -/
theorem independent (hx : value a b u = x) (hy : value a b v = y)
    (hv : small v H) (hg : Nat.gcd x y * H < y) : det u v ≠ 0 := by
  have hp : 0 < y := by omega
  have vanish {r s : ℤ} (hs : s.natAbs ≤ H) (he : r*y = s*x) : s = 0 := by
    have hd : y ∣ x * s.natAbs := by
      have h := congrArg Int.natAbs he
      simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
      rw [mul_comm x,← h]
      exact dvd_mul_left _ _
    have h := Nat.dvd_gcd_mul_iff_dvd_mul.mpr hd
    rw [Nat.gcd_comm] at h
    by_contra hne
    have ht := Nat.mul_pos (Nat.gcd_pos_of_pos_right x hp) (Int.natAbs_pos.mpr hne)
    exact hg.not_ge ((Nat.le_of_dvd ht h).trans (Nat.mul_le_mul_left _ hs))
  intro hd
  unfold det at hd
  have h₁ := vanish (r:=u.1) hv.1 (by
    rw [← hx,← hy]; unfold value; linear_combination (b:ℤ)*hd)
  have h₂ := vanish (r:=u.2) hv.2 (by
    rw [← hx,← hy]; unfold value; linear_combination -(a:ℤ)*hd)
  simp [value,h₁,h₂] at hy
  omega

/-- The guard leaves enough room for the product of two bounds, one
on the gcd and the other on the height of a row. -/
theorem margin (s : Window.Bounded C e N) (hc : 0 < C)
    (hr : EnoughRoom C n d N) (hg : Get (Entries e n) d y) (hy : 0 < y)
    (h : Nat.gcd x y ≤ cost (C*n) (Nat.gcd (e 0) (e 1))) :
    Nat.gcd x y * 2^height C n d < y := by
  have hl := height_lower hc n d
  unfold EnoughRoom at hr
  let i := 2*(height C n d+1)+1
  have hi : i ≤ N := by unfold i; omega
  have hb := positive_later s.toSegment hi (height_of_get hc s hi hg) hy
  apply (Nat.mul_le_mul_right _ h).trans_lt
  rw [cost,← two_mul,← pow_succ',mul_right_comm,← pow_add]
  exact (buffer s.toSegment (i:=i) (by unfold i; omega)).trans_le hb

theorem formula_independent (s : Window.Bounded C e N) (hc : 0 < C)
    (hr : EnoughRoom C n d N) (hf : Formula.Legal e n d f) (hg : Formula.Legal e n d g)
    (hy : 0 < g.run e)
    (h : Nat.gcd (f.run e) (g.run e) ≤ cost (C*n) (Nat.gcd (e 0) (e 1))) :
    det (f.row e) (g.row e) ≠ 0 := by
  have hgap := margin s hc hr hg.get hy h
  have hl := height_lower hc n d
  unfold EnoughRoom at hr
  have hn : n ≤ N := by omega
  exact independent (hf.value s.toSegment hn) (hg.value s.toSegment hn)
    (hg.bound hc s (by omega)) hgap

end ShortGCD.Acceleration.Formal
