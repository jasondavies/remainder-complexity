module

public import ShortGCD.Deterministic.Slice

@[expose] public section

/-! # Spacing of the backward residues

Write each earlier value in the basis of two adjacent Euclidean
values. Only the coefficient of the first one survives reduction
modulo the second. Its growth follows from halving in the original
sequence.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset GreedyProbe
open scoped Classical

variable {e : ℕ → ℕ} {i j n k h b c x y N : ℕ}

def residue (e : ℕ → ℕ) (h j : ℕ) := back e h j % front e h 2
def precision (k j : ℕ) := 100 * k^2 * (j+1)
def horizon (k j : ℕ) := 2 * (k*(j+3)+1) + 1

local notation "V" => front e h 1
local notation "U" => front e h 2
local notation "W" => back e h
local notation "r" => residue e h

structure Basis (e : ℕ → ℕ) (h j b : ℕ) : Prop where
  pos : 0 < b
  lower : b * front e h 1 ≤ back e h j
  upper : back e h j ≤ 2 * b * front e h 1
  eq : residue e h j = b * front e h 1 % front e h 2

def Within (k j : ℕ) := stride k * (j+1) ≤ width k

lemma Within.le (hj : Within k j) (hk : 4 ≤ k) : j ≤ width k :=
  (Nat.le_succ j).trans ((Nat.le_mul_of_pos_left _ (stride_pos (by omega))).trans hj)

lemma Within.mono (hj : Within k j) (hi : i ≤ j) : Within k i :=
  (Nat.mul_le_mul_left _ (Nat.succ_le_succ hi)).trans hj

lemma precision_bound (hk : 4 ≤ k) :
    k * (horizon k j + 1) ≤ precision k j := by
  have h₁ : j+3 ≤ 3*(j+1) := by omega
  have h₂ := Nat.mul_le_mul_left k h₁
  have h₃ : 1 ≤ k*(j+1) := Nat.mul_pos (by omega) (by omega)
  unfold horizon precision
  apply le_trans (b:=k*(100*(k*(j+1))))
  · apply Nat.mul_le_mul_left
    rw [mul_left_comm k 3] at h₂
    omega
  · exact le_of_eq (by ring)

lemma precision_le (k j : ℕ) : precision k j ≤ stride k * (j+1) := by
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (k^2) (by decide : 100 ≤ 10000))

namespace Slice

variable (s : Slice e N k h)
include s

lemma vpos : 0 < V := s.front_segment.pos 1 (by omega)
lemma upos : 0 < U := s.front_segment.pos 2 (by have := s.space; have := s.pos; omega)
lemma uv : U < V := s.front_segment.desc 1 (by have := s.space; have := s.pos; omega)
lemma vbound : V ≤ 2^(k*2) * U :=
  (s.front_segment.mono (Nat.zero_le 1) (by omega)).trans
    (s.front_bound (i:=2) (by have := s.space; have := s.pos; omega))

lemma res_lt (j : ℕ) : r j < U := Nat.mod_lt _ s.upos

lemma basis (hj : j ≤ width k) : ∃ b, Basis e h j b := by
  have h₁ := s.before
  have h₂ := s.after
  obtain ⟨b,c,he,hc⟩ := s.seg.basis (show h+1-j ≤ h+1 by omega) (by omega)
  change W j = b*V + c*U at he
  have h₃ : 0 < W j := s.seg.pos _ (by omega)
  have h₄ := Nat.mul_le_mul hc s.uv.le
  have hb : 0 < b := by
    by_contra! hf
    rw [show b = 0 by omega,zero_mul] at he h₄
    omega
  refine ⟨b,hb,by omega,?_,?_⟩
  · rw [mul_assoc]
    omega
  · rw [residue,he,Nat.add_mul_mod_self_right]

lemma b_bound (hb : Basis e h j b) (hj : j ≤ width k) : b ≤ 2^(k*(j+1)) :=
  Nat.le_of_mul_le_mul_right (hb.lower.trans (s.back_upper hj)) s.vpos

lemma a_bound (hb : Basis e h j b) (hj : j ≤ width k) : b*V/U ≤ 2^(k*(j+3)) := by
  apply Nat.le_of_mul_le_mul_right _ s.upos
  refine (Nat.div_mul_le_self _ _).trans ?_
  have h₀ := Nat.mul_le_mul (s.b_bound hb hj) s.vbound
  rwa [← Nat.mul_assoc,← pow_add,← Nat.mul_add,show j+1+2 = j+3 by omega] at h₀

lemma basis_jump (hb : Basis e h i b) (hc : Basis e h j c) (hj : j ≤ width k)
    (hi : i+2*(n+1) ≤ j) : 2^n * b ≤ c := by
  have h₁ := s.before
  have h₂ := s.after
  have h₃ : 2^(n+1)*W i ≤ W j :=
    decay s.seg (i:=h+1-j) (j:=h+1-i) (t:=n+1) (by omega) (by omega)
  have ht := (Nat.mul_le_mul_left _ hb.lower).trans (h₃.trans hc.upper)
  rw [pow_succ',← mul_assoc,mul_assoc 2 (2^n) b] at ht
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right ht s.vpos) (by decide)

lemma residue_separation (hj : Within k j) (hc : c ≤ 2^(k*(j+1))) (hb : b < c) :
    Apart U (2^precision k j * (b*V%U)) (2^precision k j * (c*V%U)) := by
  let l := horizon k j
  let B := c-b
  let A := c*V/U-b*V/U
  have hk := s.large
  have h₁ : k*(l+1) ≤ precision k j := precision_bound hk
  have h₂ : l+1 ≤ width k :=
    (Nat.le_mul_of_pos_left _ s.pos).trans
      (h₁.trans ((precision_le k j).trans hj))
  have h₃ : c*V/U ≤ 2^(k*(j+3)) := by
    apply Nat.le_of_mul_le_mul_right _ s.upos
    refine (Nat.div_mul_le_self _ _).trans ?_
    have hu := Nat.mul_le_mul hc s.vbound
    rwa [← Nat.mul_assoc,← pow_add,← Nat.mul_add,show j+1+2 = j+3 by omega] at hu
  have h₄ : A*front e h l < V := by
    have hl : 2^(k*(j+3)+1)*front e h l ≤ V := by
      apply decay s.front_segment _ (by omega)
      dsimp [l,horizon]
      omega
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (lt_of_le_of_lt ((Nat.sub_le ..).trans h₃) (exp_lt (Nat.lt_succ_self _)))
      (s.front_segment.pos _ (by omega))) hl
  have hv := separate s.front_segment (i:=1) (j:=l) (a:=B) (b:=A)
    (by dsimp [l,horizon]; omega) (by omega) (by dsimp [B]; omega) h₄
  change Apart (front e h (l+1)) (B*V) (A*U) at hv
  have hq : b*V/U ≤ c*V/U := Nat.div_le_div_right (Nat.mul_le_mul_right V hb.le)
  have h₅ : b*V%U + (b*V/U)*U = b*V := by rw [mul_comm _ U,Nat.mod_add_div]
  have h₆ : c*V%U + (c*V/U)*U = c*V := by rw [mul_comm _ U,Nat.mod_add_div]
  have h₇ : B*V + b*V = c*V := by rw [← add_mul,Nat.sub_add_cancel hb.le]
  have h₈ : A*U + (b*V/U)*U = (c*V/U)*U := by rw [← add_mul,Nat.sub_add_cancel hq]
  have ha : Apart (front e h (l+1)) (b*V%U) (c*V%U) := by
    unfold Apart at hv ⊢
    omega
  have hh : U ≤ 2^precision k j * front e h (l+1) :=
    (s.lower h₂).trans (Nat.mul_le_mul_right _ (exp_le h₁))
  rcases ha with ha|ha
  · left
    have ht := Nat.mul_le_mul_left (2^precision k j) ha
    rw [mul_add] at ht
    omega
  · right
    have ht := Nat.mul_le_mul_left (2^precision k j) ha
    rw [mul_add] at ht
    omega

lemma res_lower (hj : Within k j) : U ≤ 2^precision k j * r j := by
  obtain ⟨b,hb⟩ := s.basis (hj.le s.large)
  have ht := s.residue_separation hj (s.b_bound hb (hj.le s.large)) hb.pos
  rw [zero_mul,Nat.zero_mod,mul_zero,← hb.eq] at ht
  have := s.upos
  unfold Apart at ht
  omega

end Slice

end ShortGCD.Deterministic.Initialization
