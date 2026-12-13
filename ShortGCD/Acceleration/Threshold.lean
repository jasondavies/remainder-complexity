module

public import ShortGCD.Acceleration.Pivot

@[expose] public section

/-! # Choosing a cut by charging the small edges

The one-sided inequalities test every interval up to an edge.
Failure on either side costs at most the total weight above the
threshold. A first crossing argument ensures room on both sides.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic.Initialization
open scoped Classical

variable {e : ℕ → ℕ} {N i j n k l h L P : ℕ}


def below (k : ℕ) (e : ℕ → ℕ) (i : ℕ) := if edge e i ≤ k then edge e i else 0
def above (k : ℕ) (e : ℕ → ℕ) (i : ℕ) := if k < edge e i then edge e i else 0
abbrev low (k : ℕ) (e : ℕ → ℕ) := mass (below k e)
abbrev high (k : ℕ) (e : ℕ → ℕ) := mass (above k e)

theorem below_bound : below k e i ≤ k := by unfold below; split <;> omega
theorem below_le : below k e i ≤ edge e i := by unfold below; split <;> omega
theorem above_le : above k e i ≤ edge e i := by unfold above; split <;> omega
theorem balance : below k e i + above k e i = edge e i := by
  unfold below above
  split_ifs <;> omega

theorem total_edge (k N : ℕ) (e : ℕ → ℕ) :
    low k e N + high k e N = mass (edge e) N := by
  rw [low,high,← mass_add]
  simp only [balance]

theorem edge_total (s : Segment e N) (hi : i ≤ N) :
    mass (edge e) i + lg (e i) = lg (e 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := ih (by omega)
    have := shrink_lg s (show i ≤ i+1 by omega) hi
    change mass (edge e) (i+1) + lg (e (i+1)) = _
    rw [mass_succ,edge]
    omega

theorem mass_gap (s : Segment e N) (k : ℕ) (hi : i ≤ j) (hj : j ≤ N) :
    low k e j + lg (e j) ≤ low k e i + lg (e i) := by
  have := edge_total s hj
  have := edge_total s (hi.trans hj)
  have := mass_interval (f:=below k e) (g:=edge e) hi (fun _ _ _ => below_le)
  unfold low
  omega

abbrev charges (k l : ℕ) (e : ℕ → ℕ) (i : ℕ) := l*below k e i

theorem charges_mass (k l n : ℕ) (e : ℕ → ℕ) :
    mass (charges k l e) n = l*low k e n := mass_scale ..

theorem pivot_of_pass (s : Segment e N) (hl : 1024 ≤ l) (hk : l ≤ k)
    (hi : h < N) (hc : 0 < below k e h)
    (ha : PassLeft (charges k l e) (above k e) h)
    (hb : PassRight (charges k l e) (above k e) N h) :
    Pivot e N h k l := by
  have hw : edge e h ≤ k := by unfold below at hc; split at hc <;> omega
  refine ⟨s,hi.le,hl,hk,?_,?_⟩
  · intro i hj
    by_cases he : edge e i ≤ k
    · omega
    have hu := ha i (by omega)
    have hx := mass_mono (above k e) (show i+1 ≤ h+1 by omega)
    rw [mass_succ] at hx
    rw [charges_mass,charges_mass] at hu
    have ht : low k e (h+1) ≤ low k e i + (k+left e h (i+1)) := by
      have hv' := mass_gap s k (show i+1 ≤ h+1 by omega) hi
      have he' : low k e (i+1) = low k e i := by
        rw [low,mass_succ,below,ite_eq_right he,add_zero]
      unfold edge at hw
      unfold left
      omega
    have := Nat.mul_le_mul_left l ht
    rw [Nat.mul_add] at this
    rw [above,ite_eq_left (lt_of_not_ge he)] at hx
    omega
  · intro i hj hn
    by_cases he : edge e i ≤ k
    · omega
    have hu := hb (i+1) (by omega) hn
    have hx := mass_mono (above k e) hj
    rw [mass_succ (above k e),charges_mass,charges_mass,above,ite_eq_left (lt_of_not_ge he)] at hu
    have hv := mass_gap s k hj (by omega : i ≤ N)
    have ht : low k e (i+1) ≤ low k e h + (k+right e h i) := by
      have he' : low k e (i+1) = low k e i := by
        rw [low,mass_succ,below,ite_eq_right he,add_zero]
      unfold right
      omega
    have := Nat.mul_le_mul_left l ht
    rw [Nat.mul_add] at this
    omega


theorem from_pivots (s : Segment e N) (hl : 1024 ≤ l) (hk : l ≤ k)
    (hp : ∀ h, Pivot e N h k l → L ≤ left e h 0 → L ≤ right e h N →
      l*low k e h ≤ P) :
    l*low k e N ≤ P + l*(2*L+k) + 2*high k e N := by
  let u := charges k l e
  let v := above k e
  let a := lost u (PassLeft u v)
  let b := lost u (PassRight u v N)
  have hs : ∀ i ≤ N, mass a i + mass b i ≤ 2*high k e N := by
    intro i hi
    have h₁ : mass a i ≤ high k e N := (mass_mono a hi).trans (lost_left u v N)
    have h₂ : mass b i ≤ high k e N := (mass_mono b hi).trans (lost_right u v N)
    omega
  let Z := P + l*L + l*k
  by_contra! hf
  rw [Nat.mul_add,mul_left_comm l 2] at hf
  have hh : ∃ j, Z + mass a j + mass b j < mass u j := by
    refine ⟨N,?_⟩
    have := hs N le_rfl
    unfold Z u
    rw [charges_mass]
    omega
  let j := Nat.find hh
  have hj : Z + mass a j + mass b j < mass u j := Nat.find_spec hh
  have hj' : j ≤ N := Nat.find_min' hh (by
    have := hs N le_rfl
    unfold Z u
    rw [charges_mass]
    omega)
  have hj₀ : j ≠ 0 := fun he => by rw [he,mass_zero u] at hj; omega
  let i := j-1
  have hi : i < j := by unfold i; omega
  have hmin : mass u i ≤ Z + mass a i + mass b i := le_of_not_gt (Nat.find_min hh hi)
  rw [show j = i+1 by unfold i; omega,mass_succ,mass_succ,mass_succ] at hj
  have h₁ : PassLeft u v i := by
    by_contra h
    have he : a i = u i := ite_eq_right h
    omega
  have h₂ : PassRight u v N i := by
    by_contra h
    have he : b i = u i := ite_eq_right h
    omega
  have hi' : i < N := by omega
  have hpos : 0 < u i := by omega
  have h₃ : u i ≤ l*k := Nat.mul_le_mul_left _ below_bound
  have hs' := hs i hi'.le
  have hc : 0 < below k e i := Nat.pos_of_mul_pos_left hpos
  have hq : mass u i = l*low k e i := charges_mass ..
  have hl' : P < l*low k e i := by unfold Z at *; omega
  have ho : L ≤ low k e i := by
    exact (Nat.lt_of_mul_lt_mul_left (show l*L < l*low k e i by unfold Z at *; omega)).le
  have hw : low k e i + L ≤ low k e N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < l by omega)
    rw [Nat.mul_add]
    unfold Z at *
    omega
  apply hl'.not_ge
  apply hp i (pivot_of_pass s hl hk hi' hc h₁ h₂)
  · have := mass_gap s k (Nat.zero_le i) hi'.le
    rw [low,mass_zero] at this
    unfold left
    unfold low at ho
    omega
  · have := mass_gap s k hi'.le le_rfl
    unfold right
    omega

end ShortGCD.Acceleration
