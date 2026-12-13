module

public import ShortGCD.Packed.Layers
public import ShortGCD.Packed.Gates

@[expose] public section

/-! # Generating an integer a bit at a time

Each step chooses whether to add zero or one to the doubled prefix.
These choices are charged even though the choice itself is free.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {L : Menu} {U a b j n : ℕ} {S : Finset Item}

theorem add_bit (h₀ : 0 ∈ M.consts) (h₁ : 1 ∈ M.consts) (ha : a ≤ M.B^2)
    (h : Circuit M L S n (word ↑(a/2:ℕ))) :
    Circuit M L S (n+2) (word a) := by
  have ht : Circuit M L S (n+1) (word ↑(a%2:ℕ)) := by
    rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with he|he
    · rw [he]; exact .const h₀
    · rw [he]; exact .const h₁
  have he : a/2+a/2+a%2 = a := by omega
  have h' := (h.add h (by omega)).add ht (by omega)
  rwa [he] at h'

theorem bits_layers (h₀ : 0 ∈ M.consts) (h₁ : 1 ∈ M.consts) (hs : #S+1 ≤ outputLimit)
    (ha : a ≤ M.B^2) (hj : a < 2^j) :
    Layers M L S (2*j) (insert (word a) S) := by
  induction j generalizing a with
  | zero =>
    have he : a = 0 := by simpa using hj
    rw [he,mul_zero]
    apply Layers.zero
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact .inr ⟨0,h₀,rfl⟩
    · exact .inl hz
  | succ j ih =>
    rw [pow_succ] at hj
    rw [Nat.mul_succ]
    refine (ih (a:=a/2) (by omega) (by omega)).trans
      (Layers.block (by decide) ((card_insert_le ..).trans hs) ?_)
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact add_bit h₀ h₁ ha (.mem (mem_insert_self ..))
    · exact .mem (mem_insert_of_mem hz)

theorem pair_bits (h₀ : 0 ∈ M.consts) (h₁ : 1 ∈ M.consts) (hs : #S+2 ≤ outputLimit)
    (ha : a ≤ M.B^2) (hb : b ≤ M.B^2) (hj : a < 2^j) (hk : b < 2^j) :
    Layers M L S (4*j) (insert (word a) (insert (word b) S)) := by
  rw [show 4*j = 2*j+2*j by omega]
  have hu := card_insert_le (word (b:ℝ)) S
  exact (bits_layers h₀ h₁ (by omega) hb hk).trans (bits_layers h₀ h₁ (by omega) ha hj)

end ShortGCD.Packed
