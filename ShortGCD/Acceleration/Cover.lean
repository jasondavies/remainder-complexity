module

public import ShortGCD.Acceleration.Productive
public import ShortGCD.Acceleration.Allowance

@[expose] public section

/-! # A bound for neighborhoods of productive positions
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {S : ℕ → Prop} {N h k l a H i j w g t u : ℕ}


theorem separated_cover (e : ℕ → ℕ) (T : Finset ℕ) (u : ℕ) (hu : 0 < u) :
    ∃ A ⊆ T, Separated e A u ∧ ∀ i ∈ T, ∃ j ∈ A, Nat.dist (lg (e i)) (lg (e j)) < u := by
  let P := {A ∈ T.powerset | Separated e A u}
  have he : P.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Separated]⟩⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image P card he
  obtain ⟨ha,hb⟩ := mem_filter.mp hA
  have hs := mem_powerset.mp ha
  refine ⟨A,hs,hb,?_⟩
  intro i hi
  by_contra! hf
  have hne : i ∉ A := fun h => by have := hf i h; simp at this; omega
  have hp : insert i A ∈ P := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hs),?_⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
    · contradiction
    · exact hf _ hy'
    · rw [Nat.dist_comm]
      exact hf _ hx'
    · exact hb x hx' y hy' hxy
  have := hmax _ hp
  rw [card_insert_of_notMem hne] at this
  omega

structure Cover (e : ℕ → ℕ) (h a L : ℕ) (f : ℕ → ℕ) : Prop where
  mono : Monotone f
  bound : ∀ x, f x ≤ L
  near : ∀ i, Rich e h a i → ∀ x,
    lg (e i) ≤ x → x ≤ lg (e i)+20*a → f (lg (e i)) + (x-lg (e i)) ≤ f x

def fee (H a l t : ℕ) := (a+1)*(sparseSize H*(t+1))*(4*(a*l^strength H+4))

theorem Sample.cover (s : Sample S e N w g) (f : Pivot e N h k l) (ha : k ≤ a)
    (hH : H+2 ≤ k) (hl : a*l^strength H ≤ left e h 0)
    (hr : a*l^strength H ≤ right e h N) (hno : ¬Success S H w g)
    (ht : a*l^strength H ≤ 2^t) : ∃ F, Cover e h a (fee H a l t) F := by
  let T := {i ∈ range h | Rich e h a i}
  let u := a*l^strength H+4
  obtain ⟨A,hA,hs,hc⟩ := separated_cover e T u (by unfold u; omega)
  have ha' : ∀ i ∈ A, Rich e h a i := fun i hi => (mem_filter.mp (hA hi)).2
  have hn := s.rich_card f ha hH hl hr hno ha' hs ht
  let b := fun j => lg (e j)-u
  refine ⟨allowance A b (fun _ => 4*u),allowance_mono ..,fun x =>
    (allowance_const ..).trans (Nat.mul_le_mul_right _ hn.le),?_⟩
  intro i hi x hx hx'
  obtain ⟨j,hj,hd⟩ := hc i (mem_filter.mpr ⟨mem_range.mpr hi.1,hi⟩)
  have hw : 20*a ≤ u := by
    have := increase (a:=a) f.large (show 0 < strength H by unfold strength; omega)
    simp only [pow_zero,mul_one] at this
    unfold u
    omega
  unfold Nat.dist at hd
  apply allowance_growth hj _ hx <;> dsimp [b] <;> omega

end ShortGCD.Acceleration
