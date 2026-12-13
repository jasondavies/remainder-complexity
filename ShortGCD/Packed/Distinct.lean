module

public import ShortGCD.Packed.Group

@[expose] public section

/-! # Residues on a clear side of the prefix -/

noncomputable section

namespace ShortGCD.Packed

open Finset

namespace Prefix

variable {u v p x y : Point} {a b H L M m r s : ℕ} {i : Bool}
    {T : Finset Point}

def val (m : ℕ) (u : Point) := (u false % (m:ℤ)).toNat

theorem val_nat (he : u false = ↑a) : val m u = a%m := by
  rw [val,he,←Int.natCast_mod,Int.toNat_natCast]

theorem val_lt (hm : 0 < m) (u : Point) : val m u < m := by
  have h := Int.emod_lt_of_pos (u false) (show (0:ℤ) < m by positivity)
  unfold val
  omega

theorem val_eq (hm : 0 < m) (u : Point) : ∃ t : ℤ, u false = val m u + (m:ℤ)*t := by
  have hp := Int.emod_nonneg (u false) (show (m:ℤ) ≠ 0 by positivity)
  exact ⟨u false / m,by rw [val,Int.toNat_of_nonneg hp,Int.emod_add_mul_ediv]⟩

theorem val_diff (hm : 0 < m) (h : val m v ≤ val m u) :
    ∃ t : ℤ, difference u v false = ↑(val m u-val m v:ℕ)+(m:ℤ)*t := by
  obtain ⟨c,hc⟩ := val_eq hm u
  obtain ⟨d,hd⟩ := val_eq hm v
  refine ⟨c-d,?_⟩
  rw [difference,hc,hd,Nat.cast_sub h]
  ring

theorem val_mix (hm : 0 < m) (h₁ : val m v ≤ val m u) (h₂ : val m y ≤ val m x)
    (he : r*(val m u-val m v) = s*(val m x-val m y)) :
    (m:ℤ) ∣ combine r s (difference u v) (difference x y) false := by
  obtain ⟨c,hc⟩ := val_diff hm h₁
  obtain ⟨d,hd⟩ := val_diff hm h₂
  refine ⟨r*c-s*d,?_⟩
  rw [combine,hc,hd]
  have he' : (r:ℤ)*↑(val m u-val m v:ℕ) = s*↑(val m x-val m y:ℕ) := by
    exact_mod_cast he
  linear_combination he'

def cutoff (H L : ℕ) := 2*L*(2*H)

namespace Group

variable (G : Group a b H M p i T) (C : Clear a b (cutoff H L) m p i)
include G C

theorem nonzero (hm : 0 < m) (hl : 0 < L) (hu : u ∈ T) : 0 < val m u := by
  have h : 2*H ≤ cutoff H L := Nat.le_mul_of_pos_left _ (by positivity)
  by_contra! he
  apply C _ ((G.rows _ hu).enlarge (by omega)) (G.single hu)
  obtain ⟨c,hc⟩ := val_eq hm u
  exact ⟨c,by simpa [Nat.eq_zero_of_le_zero he] using hc⟩

theorem injective (hm : 0 < m) (hl : 0 < L) : Set.InjOn (val m) T := by
  intro u hu v hv he
  by_contra hn
  have h : 2*H ≤ cutoff H L := Nat.le_mul_of_pos_left _ (by positivity)
  apply C _ (((G.rows _ hu).sub (G.rows _ hv)).enlarge h) (G.two hu hv hn)
  obtain ⟨c,hc⟩ := val_diff hm he.ge
  exact ⟨c,by simpa [he] using hc⟩

end Group

end Prefix

end ShortGCD.Packed
