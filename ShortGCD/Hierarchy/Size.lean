module

public import ShortGCD.Search.Diagram

@[expose] public section

/-! # Size control in the realization of strict remainder tables

Take each CRT solution a bounded factor above the product of
the smaller labels. One more row approximately doubles the
logarithm of their product.
-/

namespace ShortGCD.Hierarchy
open Search Finset

variable {R : ℕ → ℕ → ℕ} {B N t i j : ℕ} {E : ℕ → ℕ}

def total (E : ℕ → ℕ) (t N : ℕ) := ∏ i ∈ Icc t N, E i

lemma total_lower (h : Diagram R B N t E) : 0 < total E t N := by
  apply prod_pos
  intro j hj
  obtain ⟨a,b⟩ := mem_Icc.mp hj
  exact (Nat.succ_pos B).trans (h.large a b)

lemma partial_dvd (h : t ≤ i) (e : i ≤ N) : E i ∣ total E t N :=
  dvd_prod_of_mem _ (mem_Icc.mpr ⟨h,e⟩)

lemma smaller (h : Diagram R B N (t+1) E) (ht : t ≤ N)
    (hr : ∀ i j, i < j → j ≤ N → j < R i j) :
    ∃ F, Diagram R B N t F ∧ (B+2)*total E (t+1) N ≤ F t ∧
      F t < (B+3)*total E (t+1) N ∧ total F t N = F t * total E (t+1) N := by
  obtain ⟨p,_,hp⟩ := h.next hr
  let P := total E (t+1) N
  let q := (B+2)*P+p%P
  have hP : 0 < P := total_lower h
  have hq : (B+2)*P ≤ q := Nat.le_add_right ..
  have hq' : q < (B+3)*P := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left (Nat.mod_lt _ hP) _
  let F (i : ℕ) := if i = t then q else E i
  have he : F t = q := ite_eq_left rfl
  have ho {i} (hi : t < i) : F i = E i := ite_eq_right hi.ne'
  refine ⟨F,?_,by rw [he]; exact hq,by rw [he]; exact hq',?_⟩
  · have hc {j : ℕ} (hj : t < j) (hn : j ≤ N) : q ≡ p [MOD E j] := by
      have hd : E j ∣ P := partial_dvd hj hn
      have hmod : q ≡ p [MOD P] := by simp [q,Nat.ModEq]
      exact hmod.of_dvd hd
    constructor
    · intro i hi hn
      rcases hi.eq_or_lt with rfl|hi
      · have := Nat.le_mul_of_pos_right (B+2) hP
        rw [he]
        omega
      rw [ho hi]
      exact h.large hi hn
    · intro i j hi hij hj
      rw [ho (hi.trans_lt hij)]
      rcases hi.eq_or_lt with rfl|hi
      · rw [he]
        have := Nat.le_of_dvd hP (partial_dvd (E:=E) hij hj)
        have hh := Nat.mul_le_mul_right P (show 2 ≤ B+2 by omega)
        omega
      rw [ho hi]
      exact h.order hi hij hj
    · intro i j hi hij hj
      rw [ho (hi.trans_lt hij)]
      rcases hi.eq_or_lt with rfl|hi
      · rw [he,Nat.coprime_iff_gcd_eq_one,(hc hij hj).gcd_eq]
        exact (hp j hij hj).1.gcd_eq_one
      rw [ho hi]
      exact h.cop hi hij hj
    intro i j hi hij hj
    rw [ho (hi.trans_lt hij),ho ((hi.trans_lt hij).trans (hr _ _ hij hj))]
    rcases hi.eq_or_lt with rfl|hi
    · rw [he]
      exact Eq.trans (hc hij hj) (hp j hij hj).2
    rw [ho hi]
    exact h.rem hi hij hj
  have heq : Icc t N = insert t (Icc (t+1) N) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  rw [total,heq,prod_insert (by simp)]
  exact congrArg (F t * ·) (prod_congr rfl (fun i hi => ho (mem_Icc.mp hi).1))

end ShortGCD.Hierarchy
