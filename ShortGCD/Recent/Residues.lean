module

public import ShortGCD.Recent.Adaptive

@[expose] public section

/-! # Residues for a fixed signed slope
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical


variable {a b b' q g : ℕ} {p d : ℤ} {S : Finset ℕ} {s : ℝ}

lemma reduced (ha : 0 < a) (d : ℤ) :
    ∃ (g q : ℕ) (p : ℤ), 0 < g ∧ 0 < q ∧ a = g*q ∧ d = p*g ∧ Int.gcd q p = 1 := by
  let g := Int.gcd (a:ℤ) d
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_left d (by positivity)
  have he : g ∣ a := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left ..)
  refine ⟨g,a/g,d/g,hg,Nat.div_pos (Nat.le_of_dvd ha he) hg,(Nat.mul_div_cancel' he).symm,
    (Int.ediv_mul_cancel (Int.gcd_dvd_right ..)).symm,?_⟩
  rw [Int.natCast_ediv]
  exact Int.gcd_div_gcd_div_gcd hg

def numer (q : ℕ) (p c : ℤ) (b : ℕ) : ℤ := q*c+p*b

lemma eval_numer (hg : 0 < g) (hq : 0 < q) (c p : ℤ) (b : ℕ) :
    (numer q p c b:ℝ) = q * val (atGrid (g*q) b) (c,p*g) := by
  simp only [numer,val,atGrid]
  push_cast
  field_simp

lemma numer_injective (hc : Int.gcd q p = 1) {c c' : ℤ}
    (h : numer q p c b = numer q p c' b') (he : b/q = b'/q) : b = b' := by
  have hd : (q:ℤ) ∣ p*((b:ℤ) - b') := by
    unfold numer at h
    exact ⟨c'-c, by linear_combination h⟩
  have hm : b' ≡ b [MOD q] :=
    Nat.modEq_iff_dvd.mpr (Int.dvd_of_dvd_mul_right_of_gcd_one hd hc)
  have h₁ := Nat.div_add_mod b q
  have h₂ := Nat.div_add_mod b' q
  unfold Nat.ModEq at hm
  rw [he] at h₁
  omega

/-- All grid points with a fixed slope. Only positive residues are counted. -/
theorem fixed_slope (ha : 0 < a) (hs : 0 ≤ s) (hS : S ⊆ grid a) (d : ℤ)
    (h : ∀ i ∈ S, ∃ c : ℤ, 0 < val (atGrid a i) (c,d) ∧ val (atGrid a i) (c,d) ≤ s) :
    (#S:ℝ) ≤ a*s := by
  obtain ⟨g,q,p,hg,hq,rfl,rfl,hc⟩ := reduced ha d
  choose! c hpos hle using h
  let r := fun i => numer q p (c i) i
  have hr (i : ℕ) (hi : i ∈ S) : 0 < r i := by
    have ht : 0 < (r i:ℝ) := (eval_numer hg hq _ p i).symm ▸
      mul_pos (by positivity) (hpos i hi)
    exact_mod_cast ht
  have hu : #S ≤ #(range g ×ˢ Icc 1 ⌊(q:ℝ)*s⌋₊) := by
    apply card_le_card_of_injOn (fun i => (i/q,(r i).toNat))
    · intro i hi
      have hi' := hr i hi
      refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr
        (mem_Ico.mp (hS hi)).2),mem_Icc.mpr ⟨by dsimp; omega,Nat.le_floor ?_⟩⟩
      change ((r i).toNat:ℝ) ≤ (q:ℝ)*s
      rw [←Int.cast_natCast,Int.toNat_of_nonneg hi'.le]
      unfold r
      rw [eval_numer hg hq]
      exact mul_le_mul_of_nonneg_left (hle i hi) (Nat.cast_nonneg _)
    intro i hi j hj he
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    have hr₁ := hr i hi
    have hr₂ := hr j hj
    exact numer_injective (c:=c i) (c':=c j) hc (show r i = r j by omega) he₁
  rw [card_product, card_range, Nat.card_Icc, Nat.add_sub_cancel] at hu
  apply (Nat.cast_le.mpr hu : (#S:ℝ) ≤ _).trans
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)

end ShortGCD.Recent
