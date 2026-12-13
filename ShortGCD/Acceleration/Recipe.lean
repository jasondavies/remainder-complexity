module

public import ShortGCD.Acceleration.Independent

@[expose] public section

/-! # Independent opening lists with a bound on total work
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset GreedyProbe Deterministic Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {C n N d j i t x y z a b q H : ℕ}
variable {u v : ℤ × ℤ}

variable {P M : ℕ → Formula}

/-- The lists are indexed respectively by 1 through H and 0 through H.
Their first entries give the two rows whose determinant is tested. -/
structure Recipe (e : ℕ → ℕ) (n d H x y : ℕ) (P M : ℕ → Formula) : Prop where
  pure : ∀ k ∈ Icc 1 H, Formula.Legal e n d (P k) ∧ (P k).run e = k*x
  mixed : ∀ k ∈ Icc 0 H, Formula.Legal e n d (M k) ∧ (M k).run e = y+k*x
  ind : det ((P 1).row e) ((M 0).row e) ≠ 0

theorem Recipe.shift (h : Recipe (Window.shift e j) n d H x y P M) (hj : j+n ≤ N) :
    Recipe e N d H x y (fun k => (P k).liftBy j) (fun k => (M k).liftBy j) where
  pure k hk := ⟨(h.pure k hk).1.lift hj,(Formula.run_lift e j _).trans (h.pure k hk).2⟩
  mixed k hk := ⟨(h.mixed k hk).1.lift hj,(Formula.run_lift e j _).trans (h.mixed k hk).2⟩
  ind := by
    rw [Formula.row_lift,Formula.row_lift,restore_det]
    exact mul_ne_zero (by simp) h.ind

theorem realize_family {I : Finset ℕ} {a : ℕ → ℕ}
    (h : ∀ k ∈ I, Get (Entries e n) d (a k)) :
    ∃ F : ℕ → Formula, ∀ k ∈ I, Formula.Legal e n d (F k) ∧ (F k).run e = a k := by
  have he (k : ℕ) : ∃ f : Formula, k ∈ I → Formula.Legal e n d f ∧ f.run e = a k := by
    by_cases hk : k ∈ I
    · obtain ⟨f,hf⟩ := Formula.realize (h k hk)
      exact ⟨f,fun _ => hf⟩
    · exact ⟨.leaf 0,fun h => (hk h).elim⟩
  exact Classical.axiomOfChoice he

theorem recipe_of_opening (hc : 0 < C) (hH : 0 < H)
    (s : Window.Bounded C e N) (hr : EnoughRoom C n (depth H) N)
    (ho : Opening (Entries e n) H (e N) (cost (C*n) (Nat.gcd (e 0) (e 1)))) :
    ∃ x y P M, e N ≤ y ∧ 0 < y ∧ y < x ∧ Recipe e n (depth H) H x y P M := by
  obtain ⟨x,y,hz,hy,hxy,hg,ha,hu⟩ := ho
  obtain ⟨P,hP⟩ := realize_family (a:=fun k => k*x) (I:=Icc 1 H)
    (e:=e) (n:=n) (d:=depth H)
    (fun k hk => ha k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
  obtain ⟨M,hM⟩ := realize_family (a:=fun k => y+k*x) (I:=Icc 0 H)
    (e:=e) (n:=n) (d:=depth H) (fun k hk => hu k (mem_Icc.mp hk).2)
  refine ⟨x,y,P,M,hz,hy,hxy,hP,hM,?_⟩
  obtain ⟨hp,h₁⟩ := hP 1 (mem_Icc.mpr ⟨le_rfl,hH⟩)
  obtain ⟨hm,h₂⟩ := hM 0 (mem_Icc.mpr ⟨le_rfl,Nat.zero_le _⟩)
  apply formula_independent s hc hr hp hm
  · simpa [h₂] using hy
  · simpa [h₁,h₂] using hg

theorem recipe_of_room (hc : 0 < C) (hH : 0 < H)
    (s : Window.Bounded C e N) (hn : 2^(rate H*C) ≤ n) (hr : EnoughRoom C n (depth H) N) :
    ∃ x y P M, e N ≤ y ∧ 0 < y ∧ y < x ∧ Recipe e n (depth H) H x y P M := by
  exact recipe_of_opening hc hH s hr (opening_of_room hc hH s hn hr)

/-- This budget pays for every operand occurrence, allowing all evaluations
to be performed separately. Sharing intermediate values only lowers it. -/
def budget (H : ℕ) := (H + (H+1))*2^depth H

def total (c : Formula → ℕ) (H : ℕ) (P M : ℕ → Formula) :=
  (∑ k ∈ Icc 1 H, c (P k)) + ∑ k ∈ Icc 0 H, c (M k)

theorem Recipe.total_le (h : Recipe e n (depth H) H x y P M) {c : Formula → ℕ}
    (hc : ∀ f, Formula.Legal e n (depth H) f → c f ≤ 2^depth H) :
    total c H P M ≤ budget H := by
  have hp := sum_le_sum (s:=Icc 1 H) (fun i hi => hc (P i) (h.pure _ hi).1)
  have hm := sum_le_sum (s:=Icc 0 H) (fun i hi => hc (M i) (h.mixed _ hi).1)
  apply (Nat.add_le_add hp hm).trans
  simp [sum_const,Nat.card_Icc,budget,add_mul]

theorem Recipe.sizes (h : Recipe e n (depth H) H x y P M) :
    total Formula.leaves H P M ≤ budget H ∧ total Formula.gates H P M ≤ budget H :=
  ⟨h.total_le (fun _ hf => hf.bill.2),h.total_le
    (fun _ hf => (Nat.le_succ _).trans (hf.bill.1.le.trans hf.bill.2))⟩

theorem Recipe.floor (h : Recipe e n d H x y P M) (hz : z ≤ y) (hy : y < x) :
    (∀ k ∈ Icc 1 H, (P k).above e z) ∧ (∀ k ∈ Icc 0 H, (M k).above e z) := by
  constructor
  · intro k hk
    apply (h.pure k hk).1.above
    rw [(h.pure k hk).2]
    exact hz.trans (hy.le.trans (Nat.le_mul_of_pos_left _ (mem_Icc.mp hk).1))
  · intro k hk
    apply (h.mixed k hk).1.above
    rw [(h.mixed k hk).2]
    exact hz.trans (Nat.le_add_right ..)

end ShortGCD.Acceleration.Formal
