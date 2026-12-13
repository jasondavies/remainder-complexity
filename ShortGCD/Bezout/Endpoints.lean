module

public import ShortGCD.Bezout.Offers
public import ShortGCD.Bezout.Report

@[expose] public section

/-! # Computing the pivot and certifying signed output with threshold gates
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

open State TC

variable {X : Type} {A : Context X} {n m k d B w t s : ℕ}
  {x u v : X → Row m} {a f g : X → ℕ} {z : X → State m}
  {table : X → Fin k → Row m} {p : Setting n}

lemma card_index (m) : Fintype.card (Index m) = m + 1 := by
  change Fintype.card (Option (Fin m)) = _
  simp

lemma zero_word (A : Context X) (d : ℕ) : Word A d (fun _ => 0) :=
  Word.const (by positivity)

/-- Ignoring the new coordinate at the zero sentinel. -/
theorem available_read (hx : Available A d x) (i : Index m) :
    Word A d (fun r => read (x r) i) := by
  cases i with
  | none => exact zero_word ..
  | some j => exact hx j

theorem available_rank (hx : Available A d x) (i : Index m) :
    Word A (d+30) (fun r => rank (x r) i) := by
  apply (compare_word (available_read hx i) (zero_word ..)).word
  exact fun _ => ((mark_le _).trans (A.pos _)).trans_lt Nat.lt_two_pow_self

theorem available_base (hx : Available A d x) (hm : m+1 ≤ A.cap d) :
    Word A (d+73) (fun r => base (x r)) := by
  exact retrieve (score:=fun r => rank (x r)) (value:=fun r => read (x r))
    (available_rank hx) (fun i => (available_read hx i).up 30)
    (by rw [card_index]; exact hm.trans (A.mono (by omega)))

lemma available_mark (hx : Available A d x) (hm : m+1 ≤ A.cap d) (j : Fin m) :
    Word A (d+61) (fun r => mark (pivot (x r) = j)) := by
  have he : Fintype.card (Index m) ≤ A.cap (d+30) := by
    rw [card_index]; exact hm.trans (A.mono (by omega))
  exact (winning (score:=fun r => rank (x r)) (available_rank hx) he (↑j)).word
    (fun _ => ((mark_le _).trans (A.pos _)).trans_lt Nat.lt_two_pow_self)

theorem available_flag (hx : Available A d x) (hz : Visible A d z) (hm : m ≤ A.cap d) :
    Word A (d+202) (fun r => mark (accepts (x r) (z r))) := by
  have he (r) : accepts (x r) (z r) ↔ ∀ i, x r i % (z r).w ≤ 0 := by
    simp [accepts]
  simp_rw [he]
  have hc : Fintype.card (Fin m) ≤ A.cap (d+201) := by
    rw [Fintype.card_fin]; exact hm.trans (A.mono (by omega))
  exact (every (Q:=fun i r => x r i % (z r).w ≤ 0)
    (fun i => compare_word ((hx i).mod hz.value) (zero_word ..)) hc).word
    (fun _ => ((mark_le _).trans (A.pos _)).trans_lt Nat.lt_two_pow_self)

theorem available_correction (hx : Available A d x) (hz : Visible A d z)
    (hm : m+1 ≤ A.cap d) :
    Word A (d+241) (fun r => correction (base (x r)) (x r) (z r)) := by
  have ha := available_base hx hm
  have hf := dot hx hz.coeffs (by omega)
  exact ((ha.add (hf.up 50)).sub (hz.value.up 83)).div (ha.up 52)

abbrev Field (m : ℕ) := Bool × Option (Fin m)

/-- The value, the flag, and the positive and negative halves of each coefficient. -/
def field (z : Report m) : Field m → ℕ
  | (false,none) => z.value
  | (true,none) => z.flag
  | (false,some j) => z.plus j
  | (true,some j) => z.minus j

theorem available_report (hx : Available A d x) (hz : Visible A d z)
    (hm : m+1 ≤ A.cap d) (i : Field m) :
    Word A (d+296) (fun r => field (report (x r) (z r)) i) := by
  have hl (j) : Word A (d+254) (fun r => left (x r) (z r) j) :=
    (((hz.coeffs j).up 61).add (available_mark hx hm j)).up 183
  have hr (j) : Word A (d+254) (fun r => right (x r) (z r) j) :=
    ((available_mark hx hm j).up 180).mul (available_correction hx hz hm)
  rcases i with ⟨(_|_),(_|j)⟩
  · exact hz.value.up 296
  · exact (hl j).sub (hr j)
  · exact (available_flag hx hz (by omega)).up 94
  exact (hr j).sub (hl j)

end ShortGCD.Bezout
