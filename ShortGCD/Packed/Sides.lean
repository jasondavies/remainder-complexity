module

public import ShortGCD.Packed.Cluster
public import ShortGCD.Packed.Indexed

@[expose] public section

/-! # Sampling both sides of a Euclidean prefix -/

noncomputable section

namespace ShortGCD.Packed

open Finset

namespace Prefix

open GreedyProbe Acceleration

variable {e : ℕ → ℕ} {N H n d L m : ℕ}

def side (n : ℕ) (i : Bool) : Finset ℕ := if i then Icc (n+1) (2*n) else range n

theorem side_card (n : ℕ) (i : Bool) : #(side n i) = n := by
  cases i <;> simp [side]
  omega

lemma side_index {i : Bool} {j : ℕ} (h : j ∈ side n i) :
    j ≤ 2*n ∧ (if i then n < j else j < n) := by
  cases i <;> simp [side] at h ⊢ <;> omega

theorem sample (s : Segment e N)
    (hl : 2*n*stride d+1 ≤ N) (i : Bool) (f : ℕ → Point)
    (hf : ∀ j ≤ 2*n, Indexed e H (j*stride d) (f j)) :
    Group (e 0) (e 1) H (2^d) (f n) i ((side n i).image f) ∧
      #((side n i).image f) = n := by
  classical
  have separated (j k : ℕ) (hj : j < k) (hk : k ≤ 2*n) :
      32*2^d*weight (f k) false ≤ weight (f j) false ∧
        32*2^d*weight (f j) true ≤ weight (f k) true := by
    apply both s (hf j (hj.le.trans hk)) (hf k hk)
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _).trans hl
    · simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (stride d) hj
  have pos := hf n (by omega)
  have peak (j : ℕ) (hj : j ∈ side n i) :
      32*2^d*weight (f n) i ≤ weight (f j) i ∧ weight (f j) (!i) ≤ weight (f n) (!i) := by
    obtain ⟨hk,h⟩ := side_index hj
    cases i
    · have hv := separated j n h (by omega)
      exact ⟨hv.1,(Nat.le_mul_of_pos_left _ (by positivity)).trans hv.2⟩
    · have hv := separated n j h hk
      exact ⟨hv.2,(Nat.le_mul_of_pos_left _ (by positivity)).trans hv.1⟩
  constructor
  · refine ⟨pos.pos,by positivity,?_,?_,?_,?_⟩
    · intro u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      exact (hf j (side_index hj).1).row
    · intro u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      exact (peak j hj).1
    · intro u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      exact (peak j hj).2
    · intro u hu v hv h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
      rcases lt_or_gt_of_ne (ne_of_apply_ne f h) with hl|hl
      · have hh := separated j k hl (side_index hk).1
        cases i
        · exact .inr hh.1
        · exact .inl hh.2
      · have hh := separated k j hl (side_index hj).1
        cases i
        · exact .inl hh.1
        · exact .inr hh.2
  · rw [card_image_of_injOn,side_card]
    have strict (j k : ℕ) (h : j < k) (hk : k ≤ 2*n) : f j ≠ f k := by
      have ht := (separated j k h hk).1
      intro he
      rw [he] at ht
      have h₁ : 1 < 32*2^d :=
        lt_of_lt_of_le (by decide : 1 < 32) (Nat.le_mul_of_pos_right _ (by positivity))
      exact (lt_mul_of_one_lt_left ((hf k hk).pos false) h₁).not_ge ht
    intro j hj k hk he
    exact le_antisymm (le_of_not_gt fun h => strict k j h (side_index hj).1 he.symm)
      (le_of_not_gt fun h => strict j k h (side_index hk).1 he)

def prefixLength (n d : ℕ) := 2*sampleCount n d*stride d+1

theorem opening_list (s : Segment e N) (hn : e 0 ≤ H*e N)
    (hl : prefixLength n d ≤ N) (hc : (e 0).Coprime (e 1))
    (hL : 0 < L) (hm : 2*(cutoff H L)^2 < m) :
    ∃ U : Finset ℕ, (∀ x ∈ U, ∃ j ≤ N, x = e j%m) ∧
      (Quick U m d ∨ Ready (· ∈ U) (n+5) n (2^d*(m/L))) := by
  classical
  let u := sampleCount n d
  have h₁ (j : ℕ) (hj : j ≤ 2*u) : j*stride d+1 ≤ N :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) _).trans hl
  choose! f hf using fun j hj => indexed s hn (h₁ j hj)
  obtain ⟨i,hi⟩ : ∃ i, Clear (e 0) (e 1) (cutoff H L) m (f u) i := by
    rcases clear_side (s.pos 0 (Nat.zero_le _)) hc hm (f u) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨G,ht⟩ := sample s hl i f hf
  refine ⟨_,?_,G.cluster hi (Nat.zero_lt_of_lt hm) hL ht.ge⟩
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  have hh := (side_index hj).1
  exact ⟨_,h₁ j hh,val_nat (hf j hh).value⟩

end Prefix

end ShortGCD.Packed
