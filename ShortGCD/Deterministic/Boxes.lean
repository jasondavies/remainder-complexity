module

public import ShortGCD.Deterministic.Carry

@[expose] public section

/-! # Three nearby residues at separated indices

There is a usable residue in each of a prescribed collection of
disjoint index ranges. Partitioning the values into equal intervals
then gives three in one interval.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open scoped Classical

variable {e : ℕ → ℕ} {k h N i j l n t Q : ℕ}

def Far (k i j : ℕ) := i + 2*(precision k i + 3) ≤ j
def level (k n : ℕ) := stride k ^ (4*n+1)
def bucket (Q u x : ℕ) := Q*x / u

lemma Far.lt (h : Far k i j) : i < j := by unfold Far at h; omega

lemma far_enough (hk : 4 ≤ k) (h : stride k * (i+1) ≤ j+1) : Far k i j := by
  have hl := Nat.le_mul_of_pos_left (i+1) (show 0 < k^2 by positivity)
  rw [stride,mul_assoc] at h
  rw [Far,precision,mul_assoc 100]
  omega

lemma next_level (hk : 4 ≤ k) (hn : n < t)
    (hi : stride k * (i+1) ≤ stride k ^ (4*n+3))
    (hj : level k t ≤ stride k * (j+1)) : Far k i j := by
  have hp := stride_pos (show 0 < k by omega)
  apply far_enough hk
  apply Nat.le_of_mul_le_mul_left _ hp
  refine (Nat.mul_le_mul_left _ hi).trans (le_trans ?_ hj)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right hp (by omega)

lemma levels_fit (hk : 4 ≤ k) (hn : n ≤ 2*boxes k) :
    stride k ≤ level k n ∧ k * (level k n+1)+1 ≤ stride k * level k n ∧
    stride k ^ (4*n+3) ≤ width k := by
  have hp := stride_pos (show 0 < k by omega)
  have hl : 0 < level k n := pow_pos hp _
  refine ⟨Nat.le_self_pow (by omega) _,?_,Nat.pow_le_pow_right hp (by omega)⟩
  have h₁ := Nat.mul_le_mul_right (level k n) (stride_big (show 0 < k by omega))
  have h₂ := Nat.le_mul_of_pos_right k hl
  rw [mul_assoc] at h₁
  rw [Nat.mul_succ]
  omega

lemma trial_triple (s : Finset ℕ) (hs : 2 < #s) :
    ∃ i ∈ s, ∃ j ∈ s, ∃ l ∈ s, i < j ∧ j < l := by
  have h₀ : s.Nonempty := card_pos.mp (by omega)
  let i := s.min' h₀
  let l := s.max' h₀
  have hc : #({i,l} : Finset ℕ) ≤ 2 := by
    exact (card_insert_le ..).trans (by simp)
  obtain ⟨j,hj,h⟩ := exists_mem_notMem_of_card_lt_card (hc.trans_lt hs)
  have h₁ : i ≤ j := s.min'_le j hj
  have h₂ : j ≤ l := s.le_max' j hj
  simp only [mem_insert,mem_singleton] at h
  exact ⟨i,s.min'_mem h₀,j,hj,l,s.max'_mem h₀,by omega,by omega⟩

lemma pigeonhole_three (f : ℕ → ℕ) (hf : ∀ i ≤ 2*Q, f i < Q) :
    ∃ i j l, i < j ∧ j < l ∧ l ≤ 2*Q ∧ f i = f j ∧ f j = f l := by
  obtain ⟨u,_,hu⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s:=range (2*Q+1)) (t:=range Q) (f:=f) (n:=2)
    (fun i hi => mem_range.mpr (hf _ (Nat.le_of_lt_succ (mem_range.mp hi))))
    (by rw [card_range,card_range]; omega)
  obtain ⟨i,hi,j,hj,l,hl,h₁,h₂⟩ := trial_triple _ hu
  simp only [mem_filter,mem_range] at hi hj hl
  exact ⟨i,j,l,h₁,h₂,by omega,hi.2.trans hj.2.symm,hj.2.trans hl.2.symm⟩

lemma bucket_close {u x y : ℕ} (hu : 0 < u) (h : bucket Q u x = bucket Q u y) :
    Q*x < Q*y + u := by
  unfold bucket at h
  have h₁ := Nat.mod_lt (Q*x) hu
  have h₂ := Nat.div_add_mod (Q*x) u
  rw [h] at h₂
  have h₃ := Nat.div_add_mod (Q*y) u
  omega

local notation "U" => front e h 2
local notation "r" => residue e h

namespace Slice

variable (s : Slice e N k h)
include s

lemma sample (hn : n ≤ 2*boxes k) :
    ∃ i, Within k i ∧ level k n ≤ stride k*(i+1) ∧
      stride k*(i+1) ≤ stride k ^ (4*n+3) ∧ U ≤ 2^(4*k)*r i := by
  obtain ⟨h₁,h₂,h₃⟩ := levels_fit s.large hn
  have hp := stride_pos s.pos
  have hc : stride k * (stride k * level k n) = stride k ^ (4*n+3) := by
    rw [level,← pow_succ',← pow_succ']
  have h₄ : stride k * level k n ≤ width k :=
    (Nat.le_mul_of_pos_left _ hp).trans (hc.le.trans h₃)
  obtain ⟨g,hg,hg',hs⟩ := s.backward.next s.pos (show k*(level k n+1) ≤ width k by omega)
  have ha : stride k * (g+1+1) ≤ stride k ^ (4*n+3) :=
    (Nat.mul_le_mul_left _ (by omega : g+1+1 ≤ stride k * level k n)).trans hc.le
  have hb : Within k (g+1) := ha.trans h₃
  obtain ⟨i,hi,hi',hu⟩ := s.large_residue hb (h₁.trans hg) hs
  exact ⟨i,hb.mono hi,hg.trans hi',(Nat.mul_le_mul_left _ (Nat.succ_le_succ hi)).trans ha,hu⟩

lemma three :
    ∃ i j l, Far k i j ∧ Far k j l ∧ Within k l ∧
      U ≤ 2^(4*k)*r i ∧ U ≤ 2^(4*k)*r j ∧ U ≤ 2^(4*k)*r l ∧
      bucket (boxes k) U (r i) = bucket (boxes k) U (r j) ∧
      bucket (boxes k) U (r j) = bucket (boxes k) U (r l) := by
  choose! f hw hl hu hd using (fun n hn => s.sample (n:=n) hn)
  obtain ⟨a,b,c,h₁,h₂,h₃,h₄,h₅⟩ := pigeonhole_three (Q:=boxes k)
    (fun n => bucket (boxes k) U (r (f n))) (fun n _ =>
      (Nat.div_lt_iff_lt_mul s.upos).mpr
        (Nat.mul_lt_mul_of_pos_left (s.res_lt _) (boxes_pos _)))
  exact ⟨f a,f b,f c,
    next_level s.large h₁ (hu a (by omega)) (hl b (by omega)),
    next_level s.large h₂ (hu b (by omega)) (hl c h₃),hw c h₃,
    hd a (by omega),hd b (by omega),hd c h₃,h₄,h₅⟩

end Slice

end ShortGCD.Deterministic.Initialization
