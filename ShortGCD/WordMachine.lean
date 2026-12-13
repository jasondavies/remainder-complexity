module

public import ShortGCD.WordBank

@[expose] public section

/-! # From word layers to width-bounded paths of remainders

The background state consists of the clock bank and two registers for
each constant word. All the bounds depend only on the circuit width and
the number of constants. The clock index counts remaining steps.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item Clock

def wire (M : Device) (i : ℕ) := code M.B (level M.Z (i+1)) (level M.Z i)

def shelf (M : Device) (A : Archive) (i : ℕ) :=
  bank M A i ∪ M.consts.biUnion fun n => wire M i (word n)

def memory (M : Device) (A : Archive) (i : ℕ) (U : Finset Item) :=
  shelf M A i ∪ U.biUnion (wire M i)

def slots (c w : ℕ) := 2^58+c*2+w*2

def width (c w : ℕ) := 3*slots c w+40

def cost (c w : ℕ) := slots c w*64

variable {M : Device} {A : Archive} {i j c w d e : ℕ} {U V W : Finset Item} {x : Item}

theorem shelf_card (hc : #M.consts ≤ c) :
    #(shelf M A i) ≤ 2^58+c*2 :=
  (card_union_le ..).trans (Nat.add_le_add bank_card (bi_card hc (fun _ _ => code_size ..)))

theorem memory_card (hc : #M.consts ≤ c) (hu : #U ≤ w) :
    #(memory M A i U) ≤ slots c w :=
  (card_union_le ..).trans (Nat.add_le_add (shelf_card hc) (bi_card hu (fun _ _ => code_size ..)))

theorem wired (h : M.Has U x) : wire M i x ⊆ memory M A i U := by
  intro v hv
  rcases h with hx|⟨n,hn,rfl⟩
  · exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,hv⟩)
  · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨n,hn,hv⟩))

theorem unpack {S : Finset ℝ} (hb : shelf M A i ⊆ S)
    (h : ∀ x ∈ U, wire M i x ⊆ S) : memory M A i U ⊆ S := by
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · exact hb hv
  · obtain ⟨x,hx,hv⟩ := mem_biUnion.mp hv
    exact h x hx hv

theorem memory_mono (h : ∀ x ∈ V, M.Has U x) : memory M A i V ⊆ memory M A i U :=
  unpack subset_union_left fun x hx => wired (h x hx)



theorem bank_subset : bank M A i ⊆ memory M A i U :=
  subset_union_left.trans subset_union_left

namespace Config

variable (H : Config M A)
include H

theorem equipped :
    Deck M A (memory M A i U) (level M.Z (i+1)) (level M.Z i) (factors A M.B) := by
  apply H.deck bank_subset
  exact wired (x:=word 1) (.inr ⟨1,H.one,by simp⟩)

theorem jump :
    Jump M A (memory M A (i+64) U) (memory M A i V)
      (level M.Z (i+64+1)) (level M.Z (i+64)) (level M.Z (i+1)) (level M.Z i)
      (factors A M.B) where
  source := H.equipped
  target := H.equipped.toFrame
  shrink := shrink H.pos (i:=i+1+512) (by omega)
  mixed := by
    have h : blend M.Z (i+64+1) ∈ bank M A (i+64) :=
      mem_union_left _ (mem_insert_self ..)
    exact bank_subset h
  first := (change_level M.Z i).1
  second := (change_level M.Z i).2

theorem layer (hc : #M.consts ≤ c) (hu : #U ≤ w) (hv : #V ≤ w) (hi : 0 < i)
    (hs : M.Valid U) (h : ∀ z ∈ V, M.Reach U 1 z) :
    Path (width c w) (memory M A (i+64) U) (cost c w) (memory M A i V) := by
  have h₁ := memory_card (A:=A) (i:=i+64) hc hu
  have h₂ := memory_card (A:=A) (i:=i) hc hv
  have hh (z : Item) (hz : M.Reach U 1 z) (v : ℝ) (hv : v ∈ wire M i z) :
      Path (slots c w+40) (memory M A (i+64) U) 64 {v} := by
    have he := (H.jump (i:=i) (U:=U) (V:=V)).tick hs H.consts (fun _ hx => wired hx) hz v hv
    exact ((he.emit (w:=slots c w+40) (by omega)).finish (by simp)).cost (by decide)
  suffices h' : ∀ v ∈ memory M A i V, Path (slots c w+40) (memory M A (i+64) U) 64 {v} by
    exact ((Path.collect h₁ h₂ h').width (by unfold width; omega)).cost
      (Nat.mul_le_mul_right 64 h₂)
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · rcases mem_union.mp hv with hv|hv
    · exact ((H.advance hi hv).start bank_subset).width (by omega)
    · obtain ⟨n,hn,hv⟩ := mem_biUnion.mp hv
      exact hh _ (.const hn) v hv
  · obtain ⟨z,hz,hv⟩ := mem_biUnion.mp hv
    exact hh z (h z hz) v hv

theorem run (hc : #M.consts ≤ c) (h : M.Flow w U d V) (hs : M.Valid U)
    (hi : 0 < i) :
    Path (width c w) (memory M A (i+64*d) U) (d*cost c w) (memory M A i V) := by
  induction h generalizing i with
  | drop h =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.zero_mul]
    exact .drop (memory_mono h)
  | tick hu hv ht =>
    rw [Nat.mul_one,Nat.one_mul]
    exact H.layer hc hu hv hi hs ht
  | @trans U V W d e h g ih ik =>
    rw [show i+64*(d+e) = i+64*e+64*d by ring,Nat.add_mul]
    exact (ih hs (i:=i+64*e) (by omega)).trans (ik (h.valid hs H.consts) hi)

end Config

end ShortGCD.FixedRegister.Pulses
