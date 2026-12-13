module

public import ShortGCD.TwoSlots.Paired

@[expose] public section

/-! # Ternary descent with two working registers

With gap `d` one operation on the index decreases it by one. Another
divides it by three when exact, changing the gap to `3*d`. Each of
these operations costs two ordinary remainders.
-/

namespace ShortGCD.TwoSlots

open Finset

open Hierarchy Solo

variable {m j d a b u t k : ℕ}

/-- Two successive register overwrites. -/
lemma pair_move (h : 0 < b) (h' : 0 < a%b) (hu : u = a ∨ u = b) :
    Trace remGate ∅ 2 {a,b} 2 {u,u%(a%b)} := by
  have h₁ : Trace remGate ∅ 2 {a,b} 0 {a,b} :=
    .start _ ((card_insert_le ..).trans (by simp))
  have hu' : u ∈ ({a,b} : Finset ℕ) := by simpa
  have h₂ : Trace remGate ∅ 2 {a,b} 1 {u,a%b} :=
    h₁.step (by simp) (by simp) (show remGate a b (a%b) from ⟨h,rfl⟩)
      (insert_subset (by simp [hu']) (singleton_subset_iff.mpr (by simp)))
      ((card_insert_le ..).trans (by simp))
  exact h₂.step (by simp) (by simp) (show remGate u (a%b) (u%(a%b)) from ⟨h',rfl⟩)
    (insert_subset (by simp) (singleton_subset_iff.mpr (by simp)))
    ((card_insert_le ..).trans (by simp))

def row (m d : ℕ) : Finset ℕ := {E (m*d),E ((m-1)*d)}
def Gets (m d k : ℕ) := Hierarchy.Reach remGate (row m d) ∅ 2 k 2

lemma shift (hd : 0 < d) (hm : 0 < m) :
    Trace remGate ∅ 2 (row (m+1) d) 2 (row m d) := by
  let A := E ((m+1)*d)
  let B := E (m*d)
  let C := E ((m-1)*d)
  have hv : (m-1)*d+d = m*d := by
    rw [Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hm)]
  have hu : (m-1)*d+2*d = (m+1)*d := by rw [add_mul]; omega
  have he : B*E d = A+C := by simpa only [hv,hu] using E_product ((m-1)*d) d
  have hs : 2*C < B := E_doubles (by omega)
  have hc : 0 < C := lt_trans Nat.one_pos (hard_properties _).1
  have hq := (hard_properties d).1
  have heq : A = (E d-1)*B + (B-C) := by
    have hba : B ≤ A+C := he ▸ Nat.le_mul_of_pos_right B (by omega : 0 < E d)
    rw [Nat.sub_mul,one_mul,mul_comm (E d),he]
    omega
  have hr : A%B = B-C := by
    rw [heq,mul_comm, Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have hlast : B%(A%B) = C := by
    rw [hr]
    calc
      _ = ((B-C)+C)%(B-C) := congrArg (· % (B-C)) (by omega)
      _ = _ := by rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  have ht := pair_move (by omega : 0 < B) (by omega : 0 < A%B) (Or.inr rfl : B = A ∨ B = B)
  rw [hlast] at ht
  exact ht

lemma triple (hd : 0 < d) (hm : 0 < m) :
    Trace remGate ∅ 2 (row (3*m) d) 2 (row m (3*d)) := by
  let j := (m-1)*(3*d)
  have hs : j+3*d = 3*m*d := by
    dsimp [j]
    rw [Nat.sub_mul, one_mul]
    have h : 3*d ≤ m*(3*d) := Nat.le_mul_of_pos_left _ hm
    rw [Nat.sub_add_cancel h]
    ring
  have ht : j+2*d = (3*m-1)*d := by
    rw [Nat.sub_mul,one_mul]
    omega
  obtain ⟨he,hr⟩ := triple_gap (j:=j) hd
  have h' : 0 < E (j+3*d)%E (j+2*d) := by
    rw [he]
    exact Nat.sub_pos_of_lt (E_strictMono (by omega))
  have hb := (hard_properties (j+2*d)).1
  have e := pair_move (by omega : 0 < E (j+2*d)) h' (Or.inl rfl)
  rw [hr,hs,ht] at e
  simpa only [row,j,show m*(3*d) = 3*m*d by ring] using e

lemma Gets.le (h : Gets m d k) (hk : k ≤ t) : Gets m d t := by
  obtain ⟨i,hi,P,hp,he⟩ := h
  exact ⟨i,hi.trans hk,P,hp,he⟩

lemma Gets.pre {m' d' : ℕ} (h : Gets m d k)
    (ht : Trace remGate ∅ 2 (row m' d') 2 (row m d)) : Gets m' d' (k+2) := by
  obtain ⟨i,hi,P,hp,he⟩ := h
  exact ⟨2+i,by omega,P,ht.trans hp,he⟩

lemma one (d : ℕ) : Gets 1 d 0 := by
  refine ⟨0,le_rfl,_,.start _ ((card_insert_le ..).trans (by simp)),?_⟩
  simp [row]

theorem ternary (hd : 0 < d) (hm : 0 < m) (h : ℕ) (hh : m < 3^(h+1)) :
    Gets m d (6*h+2) := by
  induction h generalizing m d with
  | zero =>
    have : m = 1 ∨ m = 2 := by norm_num at hh; omega
    rcases this with rfl|rfl
    · exact (one d).le (by omega)
    exact (one d).pre (shift hd (by decide))
  | succ h ih =>
    by_cases hl : m < 3
    · exact (ih hd hm (hl.trans_le
        (Nat.le_self_pow (by omega : h+1 ≠ 0) 3))).le (by omega)
    let p := m/3
    have hp : 0 < p := by unfold p; omega
    have he : p < 3^(h+1) := by rw [pow_succ _ (h+1)] at hh; unfold p; omega
    have hg := (ih (show 0 < 3*d by omega) hp he).pre (triple hd hp)
    have hr : m = 3*p ∨ m = 3*p+1 ∨ m = 3*p+1+1 := by unfold p; omega
    rcases hr with hr|hr|hr <;> rw [hr]
    · exact hg.le (by omega)
    · exact (hg.pre (shift hd (by omega))).le (by omega)
    · exact ((hg.pre (shift hd (by omega))).pre (shift hd (by omega))).le (by omega)

theorem powers (p : ℕ) (hd : 0 < d) : Gets (3^p) d (2*p) := by
  induction p generalizing d with
  | zero => exact one d
  | succ p ih =>
    rw [pow_succ',mul_add,mul_one]
    exact (ih (d:=3*d) (by omega)).pre (triple hd (by positivity))

end ShortGCD.TwoSlots
