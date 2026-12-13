module

public import ShortGCD.Deterministic.Approximation

@[expose] public section

/-! # A remainder update with two margins

The approximation tests prevent the new center from being too
close to either endpoint of its remainder interval. Both margins
will be needed for transporting positive shifts.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open scoped Classical

variable {A C T M X H q b l : ℕ}

lemma succ_power {n : ℕ} (ht : 2 ≤ T) (h : l ≤ T^n) : l+1 ≤ T^(n+1) := by
  have hp : 0 < T := by omega
  have h₁ := pow_pos hp n
  have h₂ := Nat.mul_le_mul_right (T^n) ht
  rw [pow_succ']
  omega

structure Move (C A T M X : ℕ) : Prop where
  pos : 0 < M
  bound : M ≤ T^12
  drops : 2*X < C
  margin : C ≤ T^41 * X
  data : ∃ q b H, 0 < q ∧ 0 < b ∧ M = q*b ∧ q ≤ T^3 ∧
    A = q*C + H ∧ H < C ∧ C = b*H + X ∧ C ≤ T^41 * (H-X)

lemma Move.mono {S : ℕ} (h : Move C A T M X) (ht : T ≤ S) : Move C A S M X := by
  obtain ⟨q,b,H,hq,hb,hm,h₂,ha,hl,hc,h₃⟩ := h.data
  exact ⟨h.pos,h.bound.trans (Nat.pow_le_pow_left ht _),h.drops,
    h.margin.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)),q,b,H,hq,hb,hm,
    h₂.trans (Nat.pow_le_pow_left ht _),ha,hl,hc,
    h₃.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _))⟩

namespace Viable

variable (h : Viable C T A) (ht : 2 ≤ T) (hc : 0 < C) (hq : 0 < q)
  (hq' : q ≤ T^3) (ha : A = q*C + H)

include h hq hq' ha in
lemma first : C ≤ T^9 * H := by
  by_contra! hf
  apply h.1
  refine ⟨1,q,by decide,by simp,hq,hq',?_,?_⟩
  · rw [one_mul,ha,mul_add]
    omega
  · rw [one_mul,ha,mul_add]
    omega

include h ht hq' in
lemma second (hl : 0 < l) (hl' : l ≤ T^10) :
    T^41 * (l*A) + C ≤ T^41 * ((q*l+1)*C) ∨
    T^41 * ((q*l+1)*C) + C ≤ T^41 * (l*A) := by
  have h₀ : q*l ≤ T^(3+10) := (Nat.mul_le_mul hq' hl').trans (pow_add ..).ge
  by_contra! hf
  exact h.2 ⟨l,q*l+1,hl,hl',by omega,succ_power ht h₀,hf.2,hf.1⟩

include h ht hc hq' ha in
lemma margins (hb : 0 < b) (hb' : b ≤ T^9) (he : C = b*H + X) (hx : X < H) :
    C ≤ T^41 * X ∧ C ≤ T^41 * (H-X) := by
  have h₁ := h.second ht hq' hb (le_trans hb' (Nat.pow_le_pow_right (by omega) (by decide)))
  have h₂ := h.second ht hq' (show 0 < b+1 by omega) (succ_power ht hb')
  have h₃ : b*A + X = (q*b+1)*C := by
    rw [ha]
    linear_combination -he
  have h₄ : (b+1)*A = (q*(b+1)+1)*C + (H-X) := by
    have hs := Nat.sub_add_cancel hx.le
    rw [ha]
    linear_combination -he - hs
  rw [← h₃,mul_add] at h₁
  rw [h₄,mul_add] at h₂
  omega

include h ht hc in
theorem exists_move (hl : C ≤ A) (hu : A ≤ T^3*C) : ∃ M X, Move C A T M X := by
  let q := A/C
  let H := A%C
  let b := C/H
  let X := C%H
  have hq : 0 < q := Nat.div_pos hl hc
  have hq' : q ≤ T^3 :=
    Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans hu) hc
  have ha : A = q*C+H := by rw [mul_comm q]; exact (Nat.div_add_mod A C).symm
  have hh := h.first hq hq' ha
  have hp : 0 < H := Nat.pos_of_mul_pos_left (hc.trans_le hh)
  have hH : H < C := Nat.mod_lt _ hc
  have hb : 0 < b := Nat.div_pos hH.le hp
  have hb' : b ≤ T^9 :=
    Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans hh) hp
  have he : C = b*H+X := by rw [mul_comm b]; exact (Nat.div_add_mod C H).symm
  have hx : X < H := Nat.mod_lt _ hp
  obtain ⟨h₀,h₁⟩ := h.margins ht hc hq' ha hb hb' he hx
  have hm : q*b ≤ T^12 := (Nat.mul_le_mul hq' hb').trans (pow_add T 3 9).ge
  refine ⟨q*b,X,Nat.mul_pos hq hb,hm,?_,h₀,q,b,H,hq,hb,rfl,hq',ha,hH,he,h₁⟩
  have := Nat.le_mul_of_pos_left H hb
  omega

end Viable

theorem Vicinity.move {v : ℕ → ℕ} {k i g D : ℕ} (H : Vicinity v k C i g D) :
    ∃ j M X, i ≤ j ∧ j ≤ i+2 ∧ Move C (v j) (2^D) M X := by
  obtain ⟨j,hl,hu,h⟩ := H.candidate
  have h₁ := H.high.trans (H.seg.mono hu (by have := H.index; omega))
  have h₂ := (H.seg.mono hl (by have := H.index; omega)).trans H.comparable.le
  obtain ⟨M,X,hM⟩ := h.exists_move H.base H.pos h₁ h₂
  exact ⟨j,M,X,hl,hu,hM⟩

end ShortGCD.Deterministic.Initialization
