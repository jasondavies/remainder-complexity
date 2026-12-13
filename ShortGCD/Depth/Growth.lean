module

public import ShortGCD.Depth.Separation

@[expose] public section

/-! # Cubic growth of affine height

Small divisors change denominators. Large divisors make the quotient a
small constant and the remainder a controlled linear combination.
-/

namespace ShortGCD.ClosureDepth.Pell

variable {x y B u v : ℤ}

namespace Form

lemma quotient_bound (U : Form x y B u)
    (h : Pair x y) (hv : y ≤ 6*B*|v|) (hn : v ≠ 0) :
    |U.d|^2 * |iq u v| ≤ 64*B^2 := by
  have hB := U.one
  have hy := h.pos
  have hr := rem_abs u hn
  have hm : |iq u v| * |v| ≤ |u| + |v| := by
    rw [← abs_mul, show iq u v * v = u - rem u v by unfold rem; ring]
    exact (abs_sub _ _).trans (add_le_add_right hr.le _)
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hn)
  calc
    _ ≤ |U.d|^2 * (|u| + |v|) := by rw [mul_assoc]; gcongr
    _ = |U.d|^2 * |u| + |U.d|^2 * |v| := mul_add _ _ _
    _ ≤ 4*B*y + B * |v| :=
      add_le_add (U.upper h) (mul_le_mul_of_nonneg_right U.ds (abs_nonneg _))
    _ ≤ 4*B*(6*B*|v|) + B^2 * |v| := by
      have hsq := le_sq hB
      gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg B) (abs_nonneg v)]

theorem division (U : Form x y B u) (V : Form x y B v) (h : Pair x y)
    (hb : 8*B^2 ≤ y) :
    Nonempty (Form x y (step B) (iq u v)) ∧ Nonempty (Form x y (step B) (rem u v)) := by
  have hB := U.one
  have hs := le_step hB
  have hs' : 1 ≤ step B := hB.trans hs
  by_cases hn : v = 0
  · subst v
    simp only [rem, iq, ite_true, zero_mul, sub_zero]
    exact ⟨⟨U.weaken hs⟩, ⟨U.weaken hs⟩⟩
  rcases V.gap h hb with hv | hv
  · have hr := (rem_abs u hn).le.trans hv
    exact ⟨⟨U.smallDiv hn hv hr rfl⟩, ⟨const x y hs' (hr.trans hs)⟩⟩
  · have hq := U.quotient_bound h hv hn
    have h1 : 1 ≤ |U.d|^2 := (Int.one_le_abs U.nz).trans (le_sq (Int.one_le_abs U.nz))
    have hk : |iq u v| ≤ step B := by
      apply (le_mul_of_one_le_left (abs_nonneg _) h1).trans
      apply hq.trans
      unfold step
      nlinarith [mul_le_mul_of_nonneg_left hB (sq_nonneg B)]
    refine ⟨⟨const x y hs' hk⟩, ?_⟩
    rw [show rem u v = u + (-iq u v)*v by unfold rem; ring]
    exact ⟨U.blend V _ (by rw [abs_neg]; exact hq)⟩

end Form

def height : ℕ → ℤ
  | 0 => 1
  | j+1 => step (height j)

lemma height_pos (j : ℕ) : 1 ≤ height j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (le_step ih)

lemma height_mono : Monotone height := monotone_nat_of_le_succ (fun j => le_step (height_pos j))

theorem height_formula (j : ℕ) : 128 * (height j)^2 = 128^(3^j) := by
  induction j with
  | zero => norm_num [height]
  | succ j ih =>
    rw [pow_succ 3 j, pow_mul, ← ih, height, step]
    ring

theorem covers (h : Pair x y) (j : ℕ) (hb : 8*(height j)^2 ≤ y) {z : ℤ}
    (hz : z ∈ stage (x+1) y j) : Nonempty (Form x y (height j) z) := by
  induction j generalizing z with
  | zero =>
    simp only [stage, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨Form.const x y (height_pos _) (by decide)⟩
    · exact ⟨Form.const x y (height_pos _) (by decide)⟩
    · exact ⟨⟨1,1,0,1,by decide,by decide,by decide,by decide,by decide,by ring⟩⟩
    · exact ⟨⟨1,0,1,0,by decide,by decide,by decide,by decide,by decide,by ring⟩⟩
  | succ j ih =>
    have hB := height_pos j
    have hs := le_step hB
    have hp : 8*(height j)^2 ≤ y := by
      apply le_trans _ hb
      gcongr
      exact hs
    rcases hz with hz | ⟨u, hu, v, hv, he⟩
    · obtain ⟨U⟩ := ih hp hz
      exact ⟨U.weaken hs⟩
    obtain ⟨U⟩ := ih hp hu
    obtain ⟨V⟩ := ih hp hv
    have hk : |U.d|^2 ≤ 64*(height j)^2 := U.ds.trans (by nlinarith [le_sq hB])
    rcases he with rfl | rfl | rfl | rfl
    · simpa only [one_mul, height] using
        (show Nonempty (Form x y (step (height j)) (u + 1*v)) from
          ⟨U.blend V 1 (by simpa using hk)⟩)
    · rw [sub_eq_add_neg, ← neg_one_mul v]
      exact ⟨U.blend V (-1) (by simpa using hk)⟩
    · exact (U.division V h hp).1
    · exact (U.division V h hp).2

end ShortGCD.ClosureDepth.Pell
