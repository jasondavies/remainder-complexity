module

public import ShortGCD.Parallel.Word

@[expose] public section

/-! # Charging a network once per layer
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

open FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {L : Menu} {S : Finset Item} {A : Network}
  {s : Finset ℕ} {P U x y H d e i m z v a b c : ℕ} {w : Table} {u : State}

theorem simulate (O : Arithmetic M L U) (hp : 1024 ≤ P) (h : Pool P s)
    (hu : space P ≤ U) (hs : #S ≤ 8) (net : List Layer) (hl : program h net ⊆ L.items)
    (hx : x ≤ span P) (he : Encodes s x u) :
    ∃ y ≤ span P, Encodes s y (run s net u) ∧
      Layers M L (insert (word x) S) (40*net.length) (insert (word y) S) := by
  induction net generalizing x u with
  | nil => exact ⟨x,hx,he,by simp [Layers.refl]⟩
  | cons W net ih =>
    rw [program,List.toFinset_cons,biUnion_insert] at hl
    obtain ⟨h₁,h₂⟩ := union_subset_iff.mp hl
    let y := total s (send h W) x
    have hy : y ≤ span P := ((send_fits h W).low h x).le
    have h₃ : Layers M L (insert (word x) S) 40 (insert (word y) S) := by
      apply Layers.block (by decide) ((card_insert_le ..).trans
        ((Nat.succ_le_succ hs).trans (by decide)))
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact lookup_circuit (d:=0) O hp h hu (send_fits h W) h₁ (.mem (mem_insert_self ..)) hx
      · exact .mem (mem_insert_of_mem hz)
    obtain ⟨z,hz,he',h₄⟩ := ih h₂ hy (he.move h W)
    refine ⟨z,hz,he',?_⟩
    rw [List.length_cons,Nat.mul_succ,add_comm]
    exact h₃.trans h₄

theorem evaluate (O : Arithmetic M L U) (hp : 1024 ≤ P) (h : Pool P s)
    (hu : space P ≤ U) (hs : #S ≤ 8) (ht : Solves P s A m) (hl : A.menu h m ⊆ L.items)
    (hx : x ≤ span P) :
    Layers M L (insert (word x) S) (40*(A.steps.length+1))
      (insert (word (A.out s A.numerator x)) (insert (word (A.out s A.denominator x)) S)) := by
  obtain ⟨_,hl'⟩ := insert_subset_iff.mp hl
  obtain ⟨hl₁,hl₂⟩ := union_subset_iff.mp hl'
  obtain ⟨hl₃,hl₄⟩ := union_subset_iff.mp hl₁
  obtain ⟨y,hy,he,hh⟩ := simulate O hp h hu hs A.steps hl₃ hx (input_encodes s x)
  rw [Nat.mul_succ]
  apply hh.trans
  apply Layers.block (by decide)
    ((card_insert_le ..).trans ((Nat.succ_le_succ (card_insert_le ..)).trans
      ((Nat.succ_le_succ (Nat.succ_le_succ hs)).trans (by decide))))
  intro z hz
  have g : Circuit M L (insert (word y) S) 0 (word y) := .mem (mem_insert_self ..)
  rcases mem_insert.mp hz with rfl|hz
  · rw [Network.out,← he.read_eq]
    exact lookup_circuit O hp h hu ht.num hl₄ g hy
  rcases mem_insert.mp hz with rfl|hz
  · rw [Network.out,← he.read_eq]
    exact lookup_circuit O hp h hu ht.den hl₂ g hy
  · exact .mem (mem_insert_of_mem hz)

end ShortGCD.Parallel
