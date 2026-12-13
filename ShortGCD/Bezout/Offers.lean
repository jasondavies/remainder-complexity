module

public import ShortGCD.Bezout.Factors
public import ShortGCD.Bezout.Voting

@[expose] public section

/-! # Threshold evaluation of an entire round including ties
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

open State TC

variable {X : Type} {A : Context X} {n m k d B w t s : ℕ}
  {x u v : X → Row m} {a f g : X → ℕ} {z : X → State m}
  {table : X → Fin k → Row m} {p : Setting n}

theorem select_score (ha : Word A d a) (hz : Visible A d z) :
    Word A (d+42) (fun r => score (a r) (z r)) := by
  have ho := one_word A d
  have hf := (hz.value.up 30).select ((ha.add ho).up 20) (ho.le hz.value) (· = 1)
  have he (r : X) : score (a r) (z r) =
      @ite ℕ ((if 1 ≤ (z r).w then 1 else 0 : ℕ) = 1) (Classical.propDecidable _)
        (z r).w (a r+1) := by
    rcases Nat.eq_zero_or_pos (z r).w with h|h
    · simp [score,h]
    simp [score,h,Nat.one_le_iff_ne_zero,h.ne']
  simp_rw [he]
  exact hf

lemma labels (k : ℕ) : Fintype.card (Label k) = 2*k+1 := by
  change Fintype.card (Option (Fin k ×ₗ Bool)) = _
  rw [Fintype.card_option]
  change Fintype.card (Fin k × Bool) + 1 = _
  simp [mul_comm]

theorem advance_visible (hx : Available A d x)
    (hv : ∀ i, Available A d (fun r => table r i)) (hz : Visible A d z)
    (ha : Word A d a) (hm : m ≤ A.cap d) (hp : 2*n ≤ A.cap d)
    (hk : 2*k+1 ≤ A.cap d) (p : Setting n) :
    Visible A (d+915) (fun r => advance p.T (a r) (x r) (table r) (z r)) := by
  let u (r) := offer p.T (a r) (x r) (table r) (z r)
  let f (r) (i : Label k) := score (a r) (u r i)
  have ho (i : Label k) : Visible A (d+830) (fun r => u r i) := by
    cases i with
    | none => exact hz.up _
    | some j => exact trial hx (hv (ofLex j).1) hz ha hm hp p (ofLex j).2
  have hs (i) : Word A (d+872) (fun r => f r i) := select_score (ha.up 830) (ho i)
  have hc : Fintype.card (Label k) ≤ A.cap (d+872) := by
    rw [labels]
    exact hk.trans (A.mono (by omega))
  exact ⟨retrieve (score:=f) (value:=fun r i => (u r i).w) hs
    (fun i => (ho i).value.up 42) hc,fun j =>
      retrieve (score:=f) (value:=fun r i => (u r i).u j) hs
        (fun i => ((ho i).coeffs j).up 42) hc⟩

end ShortGCD.Bezout
