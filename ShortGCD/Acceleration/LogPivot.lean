module

public import ShortGCD.Acceleration.LogMass

@[expose] public section

/-! # Lifting a pivot from logarithmic lengths to integer lengths
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

open Real

variable {S : ℕ → Prop} {e : ℕ → ℕ} {i j N n k l h t a b H w g x y P : ℕ}

/-- An edge is measured from its nearer endpoint to the pivot. -/
structure Controlled (e : ℕ → ℕ) (n h k l : ℕ) : Prop where
  loc : h ≤ n
  back : ∀ i < h, width e i (i+1) ≤ (k:ℝ) + l*(k + width e (i+1) h)
  front : ∀ i, h ≤ i → i < n → width e i (i+1) ≤ (k:ℝ) + l*(k + width e h i)

theorem round_edge (s : Segment e n) (hi : i < n) (hab : a ≤ b) (hb : b ≤ n)
    (he : width e i (i+1) ≤ (k:ℝ) + l*(k + width e a b)) :
    edge e i ≤ k+1 + l*(k+1+(lg (e a) - lg (e b))) := by
  have hu : (edge e i:ℝ) < width e i (i+1)+1 :=
    (width_round s (Nat.le_succ i) hi).2
  have hh := mul_le_mul_of_nonneg_left (width_round s hab hb).1.le (Nat.cast_nonneg (α:=ℝ) l)
  have ht : (edge e i:ℝ) ≤ (k:ℝ)+1+l*(k+1+↑(lg (e a) - lg (e b):ℕ)) := by linarith
  exact_mod_cast ht

theorem Controlled.pivot (p : Controlled e n h k l)
    (s : Segment e n) (hl : 1024 ≤ l) (hk : l ≤ k) : Pivot e n h (k+1) l where
  seg := s
  loc := p.loc
  large := hl
  size := by omega
  back _ hi := round_edge s (hi.trans_le p.loc) hi p.loc (p.back _ hi)
  front _ hi hj := round_edge s hj hi hj.le (p.front _ hi hj)

theorem length_lower (s : Segment e n) (hi : i ≤ j) (hj : j ≤ n)
    (h : (P:ℝ) ≤ width e i j) : P ≤ lg (e i) - lg (e j) := by
  have h' : (P:ℝ) < ↑(lg (e i)-lg (e j):ℕ) + (1:ℝ) :=
    h.trans_lt (width_round s hi hj).1
  exact Nat.le_of_lt_succ (by exact_mod_cast h')

theorem separated_lg (s : Segment e n) (hh : h ≤ n) (hi : i < h) (hj : j < h)
    (ht : 4 ≤ |width e i h - width e j h|) : 4 ≤ Nat.dist (lg (e i)) (lg (e j)) := by
  rw [width_eq s (hi.le.trans hh) hh, width_eq s (hj.le.trans hh) hh,sub_sub_sub_cancel_right]
    at ht
  obtain ⟨ha,hb⟩ := lg_bounds (s.pos _ (hi.le.trans hh))
  obtain ⟨hc,hd⟩ := lg_bounds (s.pos _ (hj.le.trans hh))
  rw [Nat.dist]
  rcases le_abs.mp ht with ht|ht
  · have he : (lg (e j):ℝ)+3 < lg (e i) := by linarith
    have he' : lg (e j)+3 < lg (e i) := by exact_mod_cast he
    omega
  · have he : (lg (e i):ℝ)+3 < lg (e j) := by linarith
    have he' : lg (e i)+3 < lg (e j) := by exact_mod_cast he
    omega

/-- The endpoint represents the unit after normalization. -/
def point (e : ℕ → ℕ) (h i : ℕ) := if i = h then e h else e i % e h

theorem point_le (e : ℕ → ℕ) (h i : ℕ) (hh : 0 < e h) : point e h i ≤ e h := by
  unfold point
  split
  · exact le_rfl
  · exact (Nat.mod_lt _ hh).le

theorem gap_scale (ha : 1 ≤ a) (hl : 2 ≤ l) (t : ℕ) :
    (a+1)*l^t ≤ a*l^(t+1) := by
  rw [pow_succ,mul_left_comm, mul_comm (l^t)]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end ShortGCD.Acceleration.Formal
