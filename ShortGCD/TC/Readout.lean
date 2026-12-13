module

public import ShortGCD.TC.Batch
public import ShortGCD.Parallel.StraightLine

@[expose] public section

/-! # Copying selected bits to chosen output positions
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

variable {X α : Type} {A : Context X} {B d e k n m t w : ℕ}
  {f g : X → Prop} {u : α → X → Prop}

variable {v : X → Row w} {y : X → ℕ}

def clear (w : ℕ) : Gate w where
  yes _ := 0
  no _ := 0
  quota := ⟨1,by omega⟩
  fan := by simp

lemma clear_bit (v : Row w) : (clear w).output v = 0 := by
  simp [Gate.output,Gate.poll,Gate.vote,clear]

lemma copy_bit (h : holds v y) (hb : ∀ x, y x ≤ 1) :
    ∃ g : Gate w, ∀ x, g.output (v x) = y x := by
  obtain ⟨i,hi⟩ := h
  have hw : Fintype.card Unit ≤ w := by rw [Fintype.card_unit]; have := i.isLt; omega
  refine ⟨assigned (fun _ : Unit => i) (fun _ => true) 1 hw (by omega),fun x => ?_⟩
  rw [Gate.output,poll]
  have hy := hb x
  by_cases h : y x = 0
  · simp [hi,h,assigned]
  · simp [hi,show y x = 1 by omega,assigned]

lemma place (hy : ∀ x, y x < 2^n) (h : wired n v y) :
    ∃ L : Level w, ∀ x, (fun i => (L i).output (v x)) = binary w (y x) := by
  have hh (i : Fin w) : ∃ g : Gate w, ∀ x, g.output (v x) = binary w (y x) i := by
    rcases lt_or_ge i.val n with hi|hi
    · exact copy_bit (h ⟨i.val,hi⟩) (fun _ => bit_le ..)
    · exact ⟨clear w,fun x => (clear_bit _).trans (digit_high (hy x) hi).symm⟩
  choose L hL using hh
  exact ⟨L,fun x => funext fun i => hL i x⟩

theorem collect_binary {x : ℕ} (h : x < 2^w) : collect (binary w x) = x :=
  (binary_sum ..).trans (Nat.mod_eq_of_lt h)

end ShortGCD.TC
