module

public import Mathlib

@[expose] public section

/-! # A positive fraction of the multipliers hit a prescribed set

For a reduced p/q, each complete q-block visits the whole grid.
In each selected interval use interior grid points, leaving room to
transfer the hit to a different slope approximated by p/q.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset

variable {T p q L D : ℕ} {s : Finset ℕ}

def Interior (T p q r i : ℕ) : Prop :=
  q*i + T ≤ T*(p*r%q) ∧ T*(p*r%q)+T ≤ q*(i+1)

instance (T p q r i : ℕ) : Decidable (Interior T p q r i) := by
  unfold Interior
  infer_instance

def trials (T L : ℕ) (s : Finset ℕ) (u : ℕ × ℕ) :=
  (range L).filter fun r => ∃ i ∈ s, Interior T u.1 u.2 r i

private def slot (T q : ℕ) (i j : ℕ) := q*i/T + 3 + j

private theorem slot_bounds (ht : 0 < T) (hq : 16*T ≤ q) {i j : ℕ}
    (hi : i < T) (hj : j < q/(2*T)) :
    q*i + T ≤ T * slot T q i j ∧ T * slot T q i j + T ≤ q*(i+1) ∧ slot T q i j < q := by
  unfold slot
  have h₁ := Nat.div_add_mod (q*i) T
  have h₂ := Nat.mod_lt (q*i) ht
  have h₃ := Nat.mul_le_of_le_div _ _ _ hj.le
  have hl : q*i + T ≤ T*(q*i/T+3+j) := by nlinarith
  have hu : T*(q*i/T+3+j)+T ≤ q*(i+1) := by linarith [Nat.mul_div_le (q*i) T]
  refine ⟨hl,hu,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=T)
  nlinarith [Nat.mul_le_mul_left q hi]

lemma Interior.unique {r i j : ℕ} (ht : 0 < T)
    (h : Interior T p q r i) (k : Interior T p q r j) : i = j := by
  rcases h with ⟨h₁,h₂⟩
  rcases k with ⟨k₁,k₂⟩
  rcases lt_trichotomy i j with hl|hl|hl
  · exact False.elim (by linarith [Nat.mul_le_mul_left q hl])
  · exact hl
  · exact False.elim (by linarith [Nat.mul_le_mul_left q hl])

lemma grid_hits (ht : 0 < T) (hq : 16*T ≤ q) (hpq : p.Coprime q)
    (hs : s ⊆ range T) :
    #s * (q/(2*T)) * (L/q) ≤ #(trials T L s (p,q)) := by
  have hqp : 0 < q := by omega
  choose inv hinv he using fun i : ℕ => Nat.exists_mul_mod_eq_of_coprime i hpq hqp.ne'
  let f (u : (ℕ × ℕ) × ℕ) := inv (slot T q u.1.1 u.1.2) + (u.2*q)
  let V := (s ×ˢ range (q/(2*T))) ×ˢ range (L/q)
  have bounds (u : (ℕ × ℕ) × ℕ) (hu : u ∈ V) :
      u.1.1 ∈ s ∧ f u < L ∧ p*f u % q = slot T q u.1.1 u.1.2 ∧
      Interior T p q (f u) u.1.1 := by
    rcases u with ⟨⟨i,j⟩,l⟩
    simp only [V,mem_product,mem_range] at hu
    obtain ⟨hl,hu',hk⟩ := slot_bounds ht hq (mem_range.mp (hs hu.1.1)) hu.1.2
    have hm : inv (slot T q i j)+l*q < L := by
      have := Nat.mul_le_of_le_div _ _ _ hu.2
      nlinarith [hinv (slot T q i j)]
    have hr : p * (inv (slot T q i j)+l*q) % q = slot T q i j := by
      rw [mul_add,← mul_assoc, Nat.add_mul_mod_self_right, he, Nat.mod_eq_of_lt hk]
    refine ⟨hu.1.1,hm,hr,?_⟩
    change Interior T p q (inv (slot T q i j)+l*q) i
    unfold Interior
    rwa [hr, and_iff_right hl]
  have hv : #V = #s * (q/(2*T)) * (L/q) := by simp [V]
  rw [← hv]
  apply card_le_card_of_injOn f
  · intro u hu
    obtain ⟨h₁,h₂,_,h₃⟩ := bounds u hu
    exact mem_filter.mpr ⟨mem_range.mpr h₂,_,h₁,h₃⟩
  · intro u hu v hv heq
    obtain ⟨_,_,h₁,h₂⟩ := bounds u hu
    obtain ⟨_,_,h₃,h₄⟩ := bounds v hv
    rw [heq] at h₁ h₂
    have h₅ := h₂.unique ht h₄
    have h₆ : u.1.2 = v.1.2 := by unfold slot at h₁ h₃; rw [h₅] at h₁; omega
    unfold f at heq
    rw [h₅,h₆] at heq
    have h₇ := Nat.eq_of_mul_eq_mul_right hqp (Nat.add_left_cancel heq)
    exact Prod.ext (Prod.ext h₅ h₆) h₇


lemma many_trials (ht : 0 < T) (hq : 16*T ≤ q) (hpq : p.Coprime q)
    (hl : q ≤ L) (hs : s ⊆ range T) (hd : T ≤ D * #s) :
    L ≤ (8*D) * #(trials T L s (p,q)) := by
  have hqp : 0 < q := by omega
  have h₁ : q ≤ 4*T * (q/(2*T)) := by
    linarith [Nat.lt_mul_div_succ q (by omega : 0 < 2*T)]
  have h₂ : L ≤ 2*q * (L/q) := by
    linarith [Nat.lt_mul_div_succ L hqp,Nat.mul_le_mul_left q (Nat.div_pos hl hqp)]
  calc
    _ ≤ 2*q * (L/q) := h₂
    _ ≤ 2*(4*(D*#s) * (q/(2*T))) * (L/q) := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      exact h₁.trans (by gcongr)
    _ = 8*D * (#s * (q/(2*T)) * (L/q)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (grid_hits ht hq hpq hs)

theorem Interior.pos {r i : ℕ} (ht : 0 < T) (h : Interior T p q r i) : 0 < r := by
  by_contra! he
  have := h.1
  simp [Nat.eq_zero_of_le_zero he] at this
  omega

theorem Interior.transfer {r i v w : ℕ} (ht : 0 < T) (h : Interior T p q r i)
    (hi : i < T) (hr : r < L) (hw : 0 < w)
    (h₁ : L*(q*v) ≤ L*(p*w) + w) (h₂ : L*(p*w) ≤ L*(q*v) + w) :
    T*r*v/w % T = i := by
  have e := Nat.mod_add_div (p*r) q
  have hq : 0 < q := by
    have := h.2
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at this
    omega
  have lower : T*r*p + T ≤ q*(T*(p*r/q)+i+1) := by
    linarith [congrArg (T * ·) e, h.2]
  have upper : q*(T*(p*r/q)+i) + T ≤ T*r*p := by
    linarith [congrArg (T * ·) e, h.1]
  have h₃ : r*(q*v) < r*(p*w)+w := by
    apply Nat.lt_of_mul_lt_mul_left (a:=L)
    linarith [Nat.mul_le_mul_left r h₁, Nat.mul_lt_mul_of_pos_right hr hw]
  have h₄ : r*(p*w) < r*(q*v)+w := by
    apply Nat.lt_of_mul_lt_mul_left (a:=L)
    linarith [Nat.mul_le_mul_left r h₂, Nat.mul_lt_mul_of_pos_right hr hw]
  have hdiv : T*r*v/w = T*(p*r/q)+i := by
    apply Nat.div_eq_of_lt_le
    · apply Nat.le_of_mul_le_mul_left _ hq
      linarith [Nat.mul_le_mul_right w upper, Nat.mul_lt_mul_of_pos_left h₄ ht]
    · apply Nat.lt_of_mul_lt_mul_left (a:=q)
      linarith [Nat.mul_le_mul_right w lower,Nat.mul_lt_mul_of_pos_left h₃ ht]
  rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

end ShortGCD.Packed
