module

public import ShortGCD.Hierarchy.Size

@[expose] public section

/-! # Realizations of controlled size -/

namespace ShortGCD.Hierarchy

open Finset

open Search
variable {R : ℕ → ℕ → ℕ} {B N t i j : ℕ} {E : ℕ → ℕ}

lemma budget (B N : ℕ) (R : ℕ → ℕ → ℕ)
    (hr : ∀ i j, i < j → j ≤ N → j < R i j) (t : ℕ) (ht : t ≤ N+1) :
    ∃ E, Diagram R B N t E ∧ (B+3)*total E t N ≤ (B+3)^(2^(N+1-t)) := by
  induction ht using Nat.decreasingInduction with
  | self =>
    refine ⟨fun _ => 0,by constructor <;> intros <;> omega,?_⟩
    simp [total]
  | of_succ i hi ih =>
    obtain ⟨E,h,he⟩ := ih
    obtain ⟨F,hf,_,hg,eq⟩ := smaller h (by omega) hr
    refine ⟨F,hf,?_⟩
    rw [eq, show N+1-i = N+1-(i+1)+1 by omega, pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left he 2)
    rw [sq]
    calc
      _ ≤ (B+3)*(((B+3)*total E (i+1) N)*total E (i+1) N) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg.le)
      _ = _ := by ring

theorem realize_small (B N : ℕ) (R : ℕ → ℕ → ℕ)
    (hr : ∀ i j, i < j → j ≤ N → j < R i j) :
    ∃ E, Diagram R B N 0 E ∧ E 0 < (B+3)^(2^(N+1)) := by
  obtain ⟨E,h,he⟩ := budget B N R hr 0 (Nat.zero_le _)
  have hp := total_lower h
  refine ⟨E,h,lt_of_lt_of_le ?_ he⟩
  have hm := Nat.le_of_dvd hp (partial_dvd le_rfl (Nat.zero_le N))
  exact hm.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_right (show 1 < B+3 by omega) hp)

lemma enlarge (h : Diagram R B N 0 E) (m : ℕ)
    (hm : (B+3)*total E 0 N ≤ 2^m) :
    ∃ F, Diagram R B N 0 F ∧ 2^m < F 0 ∧ F 0 < 2^(m+1) := by
  let P := total E 0 N
  let a := E 0 + (2^m / P + 1) * P
  have hp : 0 < P := total_lower h
  have ha : E 0 < a := Nat.lt_add_of_pos_right (by exact Nat.mul_pos (Nat.succ_pos _) hp)
  let F (i : ℕ) := if i = 0 then a else E i
  have eq : F 0 = a := ite_eq_left rfl
  have rest {i} (hi : 0 < i) : F i = E i := ite_eq_right hi.ne'
  have cong {i} (hi : 0 < i) (hn : i ≤ N) : a ≡ E 0 [MOD E i] := by
    have ha' : a ≡ E 0 [MOD P] := by simp [a,Nat.ModEq]
    exact ha'.of_dvd (partial_dvd hi.le hn)
  refine ⟨F,?_,?_,?_⟩
  · constructor
    · intro i hi hn
      rcases hi.eq_or_lt with rfl|hi
      · rw [eq]
        exact (h.large le_rfl hn).trans ha
      rw [rest hi]
      exact h.large hi.le hn
    · intro i j hi hij hn
      rw [rest (hi.trans_lt hij)]
      rcases hi.eq_or_lt with rfl|hi
      · rw [eq]
        exact (h.order le_rfl hij hn).trans ha
      rw [rest hi]
      exact h.order hi.le hij hn
    · intro i j hi hij hn
      rw [rest (hi.trans_lt hij)]
      rcases hi.eq_or_lt with rfl|hi
      · rw [eq,Nat.coprime_iff_gcd_eq_one,(cong hij hn).gcd_eq]
        exact (h.cop le_rfl hij hn).gcd_eq_one
      rw [rest hi]
      exact h.cop hi.le hij hn
    intro i j hi hij hn
    have e : F i % F j = E i % E j := by
      rw [rest (hi.trans_lt hij)]
      rcases hi.eq_or_lt with rfl|hi
      · rw [eq]
        exact cong hij hn
      rw [rest hi]
    rw [e,h.rem hi hij hn]
    by_cases hr : R i j = 0
    · have := h.rem hi hij hn
      rw [hr,ite_eq_left (Nat.zero_le N)] at this
      have h1 : 0 < E j := (Nat.succ_pos _).trans (h.large (Nat.zero_le _) hn)
      have he := Nat.mod_lt (E i) h1
      have hv := h.order (Nat.zero_le _) (hi.trans_lt hij) hn
      omega
    rw [rest (Nat.pos_of_ne_zero hr)]
  · rw [eq]
    have hu := Nat.div_add_mod (2^m) P
    have hl := Nat.mod_lt (2^m) hp
    unfold a
    rw [Nat.succ_mul,Nat.mul_comm (2^m/P)]
    omega
  rw [eq,pow_succ]
  have he : E 0 ≤ P := Nat.le_of_dvd hp (partial_dvd le_rfl (Nat.zero_le N))
  have hb : 3*P ≤ 2^m := (Nat.mul_le_mul_right P (by omega : 3 ≤ B+3)).trans hm
  have hu := Nat.div_mul_le_self (2^m) P
  unfold a
  rw [Nat.succ_mul]
  omega

theorem exact_width (B N m : ℕ) (R : ℕ → ℕ → ℕ)
    (hr : ∀ i j, i < j → j ≤ N → j < R i j)
    (hm : (B+3)^(2^(N+1)) ≤ 2^m) :
    ∃ E, Diagram R B N 0 E ∧ 2^m < E 0 ∧ E 0 < 2^(m+1) := by
  obtain ⟨E,h,he⟩ := budget B N R hr 0 (Nat.zero_le _)
  exact enlarge h m (he.trans hm)

end ShortGCD.Hierarchy
