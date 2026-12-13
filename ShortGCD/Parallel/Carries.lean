module

public import ShortGCD.Parallel.Columns

@[expose] public section

/-! # Simultaneous carry tests
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

variable {α : Type} [Fintype α] {v : α → ℕ} {C : ℕ → ℕ} {B j i n : ℕ}

variable {f : ℕ → ℕ}

def passes (B : ℕ) (f : ℕ → ℕ) (i j : ℕ) : Prop :=
  i < j ∧ B ≤ f i ∧ ∀ l, i < l → l < j → B ≤ f l + 1

theorem carry_pos (hb : 0 < B) (hf : ∀ i, f i + 1 < 2*B) (j : ℕ) :
    0 < carry B f j ↔ ∃ i, passes B f i j := by
  induction j with
  | zero => simp [carry,passes]
  | succ j ih =>
    have he : 0 < carry B f (j+1) ↔ B ≤ f j + carry B f j := by
      rw [carry]
      change 1 ≤ _ ↔ _
      rw [Nat.le_div_iff_mul_le hb,one_mul]
    rw [he]
    have ht := carry_bit hb hf j
    constructor
    · intro h
      rcases le_or_gt B (f j) with h₁|h₁
      · exact ⟨j,by omega,h₁,fun l _ _ => by omega⟩
      obtain ⟨i,hi,hg,hp⟩ := ih.mp (by omega)
      refine ⟨i,by omega,hg,?_⟩
      intro l hl hl'
      rcases eq_or_ne l j with rfl|hne
      · omega
      exact hp l hl (by omega)
    · rintro ⟨i,hi,hg,hp⟩
      rcases eq_or_ne i j with rfl|hne
      · omega
      have hi' : i < j := by omega
      have := ih.mpr ⟨i,hi',hg,fun l hl hlt => hp l hl (by omega)⟩
      have := hp j hi' (by omega)
      omega

def reject (B i j l r : ℕ) :=
  if (l = i → B ≤ r) ∧ (i < l → l < j → B ≤ r+1) then 0 else 1

def failures (B : ℕ) (f : ℕ → ℕ) (i j : Fin n) :=
  ∑ l : Fin n, reject B i j l (f l)

def found (B : ℕ) (f : ℕ → ℕ) (j i : Fin n) :=
  if i < j ∧ failures B f i j = 0 then 1 else 0

def count (B : ℕ) (f : ℕ → ℕ) (j : Fin n) := ∑ i : Fin n, found B f j i

theorem failures_bound (B : ℕ) (f : ℕ → ℕ) (i j : Fin n) :
    failures B f i j ≤ n := by
  have hf (l : Fin n) (_ : l ∈ (univ : Finset (Fin n))) :
      reject B i j l (f l) ≤ 1 := by unfold reject; split <;> omega
  simpa [failures] using sum_le_sum hf

theorem count_bound (B : ℕ) (f : ℕ → ℕ) (j : Fin n) : count B f j ≤ n := by
  have hf (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) : found B f j i ≤ 1 := by
    unfold found; split <;> omega
  simpa [count] using sum_le_sum hf

theorem found_iff (B : ℕ) (f : ℕ → ℕ) (i j : Fin n) :
    0 < found B f j i ↔ passes B f i j := by
  have hh : 0 < found B f j i ↔ i < j ∧ failures B f i j = 0 := by
    unfold found; split <;> simp_all
  rw [hh,failures,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [mem_univ,forall_true_left,reject,ite_eq_left_iff,one_ne_zero,imp_false,not_not,passes]
  constructor
  · rintro ⟨hi,h⟩
    exact ⟨hi,(h i).1 rfl,fun l hl hj => (h ⟨l,by omega⟩).2 hl hj⟩
  · rintro ⟨hi,hg,h⟩
    refine ⟨hi,fun l => ⟨fun he => he ▸ hg,h l⟩⟩

theorem count_carry (hb : 0 < B) (hf : ∀ i, f i + 1 < 2*B) (j : Fin n) :
    (if 0 < count B f j then 1 else 0) = carry B f j := by
  have hh : 0 < count B f j ↔ 0 < carry B f j := by
    rw [carry_pos hb hf]
    constructor
    · intro h
      by_contra! hn
      have h₀ (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) : found B f j i = 0 :=
        Nat.eq_zero_of_not_pos (fun he => hn i ((found_iff ..).mp he))
      exact h.ne' (sum_eq_zero h₀)
    · rintro ⟨i,hi⟩
      let l : Fin n := ⟨i,hi.1.trans j.isLt⟩
      exact ((found_iff B f l j).mpr hi).trans_le
        (single_le_sum (f:=found B f j) (fun _ _ => Nat.zero_le _) (mem_univ l))
  have := carry_bit hb hf j
  split <;> omega

end ShortGCD.Parallel
