module

public import ShortGCD.Bezout.Round

@[expose] public section

/-! # One table gives the packed contraction and the final halvings
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

variable {n m k L b d D T r s g H a : ℕ} {x u v : Row m}

open State

variable {table : Fin k → Row m} {z : State m} {p : Setting n}

def Fits (n : ℕ) (x : Row m) := ∀ i, x i < 2^n

def ratio (x : Row m) (z : State m) := z.w/gcd x

lemma size_ratio (hz : Valid a x z) :
    0 < gcd x ∧ z.w = gcd x * ratio x z ∧ 0 < ratio x z ∧ ratio x z ≤ a := by
  have hg := Nat.pos_of_dvd_of_pos hz.multiple hz.pos
  have he : z.w = gcd x * ratio x z := (Nat.mul_div_cancel' hz.multiple).symm
  exact ⟨hg,he,Nat.div_pos (Nat.le_of_dvd hz.pos hz.multiple) hg,
    (Nat.div_le_self ..).trans hz.bounded⟩

theorem reduces (hz : Valid a x z) (hx : Fits n x) (ha : a < 2^n)
    (ht : p.universal table) (hb : 2 ≤ ratio x z) :
    let e := if 2*p.T ≤ ratio x z then p.d else 1
    2^e * ratio x (advance p.T a x table z) ≤ ratio x z := by
  obtain ⟨hg,he,hw,hl⟩ := size_ratio hz
  let y : Row m := fun i => x i/gcd x
  let b := ratio x z
  have hj : (b,y) ∈ tests n m := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (hl.trans_lt ha),
      mem_box.mpr (fun i => (Nat.div_le_self ..).trans_lt (hx i))⟩,hb,primitive hg hw⟩
  obtain ⟨i,hi⟩ : ∃ i, table i ∈ p.accepted (b,y) := by
    by_contra! h
    exact ht ⟨(b,y),hj,h⟩
  have hr : form y (table i)%b ∈ p.prizes b := (mem_filter.mp hi).2
  have contract (h : Bool) (e : ℕ)
      (hc : form y (table i)%b ∈ targets (factorOf p.T h) b e) :
      2^e * ratio x (advance p.T a x table z) ≤ ratio x z := by
    obtain ⟨_,hp,hh⟩ := mem_filter.mp hc
    have hu : cut (factorOf p.T h) z.w (form x (table i)) =
        gcd x * cut (factorOf p.T h) b (form y (table i)%b) := by
      rw [he,scaled (fun j => common x j) hg,cyclic hw]
    have hp' := (mul_pos hg hp)
    rw [← hu] at hp'
    have h₁ := minimum hz i h hp'
    rw [hu,(size_ratio (valid hz p.T table)).2.1] at h₁
    exact (Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_left h₁ hg)).trans hh
  dsimp only
  unfold Setting.prizes at hr
  split at hr
  · rename_i hc
    rw [ite_eq_left hc]
    exact contract true p.d hr
  · rename_i hc
    rw [ite_eq_right hc]
    exact contract false 1 hr

theorem halves (hz : Valid a x z) (hx : Fits n x) (ha : a < 2^n)
    (ht : p.universal table) (hb : 2 ≤ ratio x z) :
    2 * ratio x (advance p.T a x table z) ≤ ratio x z := by
  apply le_trans _ (reduces hz hx ha ht hb)
  apply Nat.mul_le_mul_right
  apply Nat.one_lt_two_pow
  split
  · exact p.gain.1.ne'
  · decide

lemma decreasing (hz : Valid a x z) (T : ℕ) (table : Fin k → Row m) (t : ℕ) :
    ratio x (run T a x table t z) ≤ ratio x z :=
  Nat.div_le_div_right (run_bounds hz T table t).2

lemma accumulate {e bound : ℕ} (hz : Valid a x z)
    (step : ∀ w : State m, Valid a x w → bound < ratio x w →
      2^e * ratio x (advance T a x table w) ≤ ratio x w) (t : ℕ) :
    ratio x (run T a x table t z) ≤ bound ∨
      2^(t*e)*ratio x (run T a x table t z) ≤ ratio x z := by
  induction t generalizing z with
  | zero => right; rw [zero_mul,pow_zero,one_mul,run]
  | succ t ih =>
    rcases le_or_gt (ratio x z) bound with h|h
    · exact Or.inl ((decreasing hz _ _ _).trans h)
    rw [run]
    rcases ih (valid hz T table) with hl|hl
    · exact .inl hl
    right
    rw [Nat.succ_mul,add_comm,pow_add,mul_assoc]
    exact (Nat.mul_le_mul_left _ hl).trans (step z hz h)

theorem finish (hz : Valid a x z) (hx : Fits n x) (ha : a < 2^n)
    (ht : p.universal table) (hb : ratio x z ≤ 2^p.H) :
    (run p.T a x table p.H z).w = gcd x := by
  have hf := accumulate (table:=table) (T:=p.T) (bound:=1) (e:=1) hz
    (fun _ hv hb => halves hv hx ha ht hb) p.H
  obtain ⟨_,hg,hp,_⟩ := size_ratio (run_bounds hz p.T table p.H).1
  have he : ratio x (run p.T a x table p.H z) = 1 := by
    rcases hf with h|h
    · omega
    rw [mul_one] at h
    have h₀ : ratio x (run p.T a x table p.H z) ≤ 1 :=
      Nat.le_of_mul_le_mul_left ((h.trans hb).trans_eq (mul_one _).symm) (by positivity)
    omega
  rw [hg,he,mul_one]

theorem completed (hz : Valid a x z) (hx : Fits n x) (ha : a < 2^n)
    (ht : p.universal table) :
    (run p.T a x table p.rounds z).w = gcd x := by
  let t := n/p.d + 1
  have step (w : State m) (hv : Valid a x w) (hb : 2^p.H < ratio x w) :
      2^p.d * ratio x (advance p.T a x table w) ≤ ratio x w := by
    have hh := p.tail.trans hb.le
    have hp := p.pos
    have he := reduces hv hx ha ht (by omega)
    rwa [ite_eq_left hh] at he
  have hl : ratio x (run p.T a x table t z) ≤ 2^p.H := by
    rcases accumulate hz step t with he|he
    · exact he
    have h₁ := (size_ratio (run_bounds hz p.T table t).1).2.2.1
    have h₂ : n ≤ t*p.d := by
      rw [mul_comm]
      exact (Nat.lt_mul_div_succ n p.gain.1).le
    have h₃ := (Nat.pow_le_pow_right (by decide : 0 < 2) h₂).trans
      ((Nat.le_mul_of_pos_right _ h₁).trans he)
    exact False.elim ((ha.not_ge) (h₃.trans (size_ratio hz).2.2.2))
  rw [Setting.rounds,run_add]
  exact finish (run_bounds hz p.T table t).1 hx ha ht hl

end ShortGCD.Bezout
