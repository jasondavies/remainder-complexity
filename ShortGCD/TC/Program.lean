module

public import ShortGCD.TC.Batch
public import ShortGCD.TC.Division
public import ShortGCD.Parallel.Nine

@[expose] public section

/-! # A threshold block for each arithmetic instruction
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

open Packed.Elementary

variable {B k n w ℓ U : ℕ} {C : Set Wire} {F : Finset ℕ} {f g z : Wire}

def readWire (n : ℕ) (f : Wire) (x : Fin (2^n)) := f x.val

def HoldsAll (ℓ k : ℕ) (v : Fin (2^n) → Row w) (C : Set Wire) :=
  ∃ s : Finset Wire, #s ≤ k+1 ∧
    (∀ f ∈ s, wired ℓ v (readWire n f) ∧ ∀ x, readWire n f x < 2^ℓ) ∧
    ∀ f ∈ C, f ∈ s ∨ ∃ a < 2^ℓ, f = lit a

lemma on_interval (h : ∀ x ≤ 2^n-1, f x ≤ U) (hl : U < 2^ℓ) :
    ∀ x, readWire n f x < 2^ℓ := fun x =>
  (h x.val (Nat.le_sub_one_of_lt x.isLt)).trans_lt hl

theorem start_row (h : ∀ f ∈ load F, ∀ x ≤ 2^n-1, f x ≤ U)
    (hl : U < 2^ℓ) (hw : ℓ ≤ w) :
    HoldsAll ℓ 0 (fun x : Fin (2^n) => binary w x.val) (load F) := by
  have ha := on_interval (h id (Set.mem_insert ..)) hl
  refine ⟨{id},by simp,?_,?_⟩
  · intro f hf
    obtain rfl := mem_singleton.mp hf
    exact ⟨fun i => ⟨⟨i.val,i.isLt.trans_le hw⟩,fun _ => rfl⟩,ha⟩
  · rintro f (rfl|⟨a,ha,rfl⟩)
    · exact .inl (mem_singleton_self _)
    exact .inr ⟨a,(h (lit a) (.inr ⟨a,ha,rfl⟩) 0 (Nat.zero_le _)).trans_lt hl,rfl⟩

lemma from_constant {X : Type} {v : X → Row w} {a : ℕ} (hb : ℓ ≤ B) (ha : a < 2^ℓ) :
    Word (bus v B) 0 (fun _ => a) := by
  apply Word.const
  exact ha.trans_le (Nat.pow_le_pow_right (by decide) (show ℓ ≤ growth B 0 by
    rw [first_size]; omega))

variable {v : Fin (2^n) → Row w}

theorem HoldsAll.ready (h : HoldsAll ℓ k v C) (hb : ℓ ≤ B) (hf : f ∈ C) :
    Word (bus v B) 0 (readWire n f) := by
  obtain ⟨s,_,hu,hr⟩ := h
  rcases hr f hf with hh|⟨a,ha,rfl⟩
  · exact (hu f hh).1.word hb (hu f hh).2
  exact from_constant hb ha

theorem operation (h : Packed.Elementary.Gate (2^n-1) U f g z)
    (hf : Word (bus v B) 0 (readWire n f)) (hg : Word (bus v B) 0 (readWire n g)) :
    Word (bus v B) 116 (readWire n z) := by
  cases h with
  | add => exact (hf.add hg).up 106
  | mul => exact (hf.mul hg).up 103
  | div => exact hf.div hg
  | sub => exact (hf.sub hg).up 74

theorem HoldsAll.progress (h : HoldsAll ℓ k v C)
    (hw : width B 116 ≤ w) (hb : ℓ ≤ B) (hk : k+2 ≤ B)
    (hz : ∀ x, readWire n z x < 2^ℓ) (hu : Word (bus v B) 116 (readWire n z)) :
    ∃ L : List (Level w), L.length = 349 ∧
      HoldsAll ℓ (k+1) (fun x => operate L (v x)) (insert z C) := by
  obtain ⟨s,hs,hv,ha⟩ := h
  let t := insert z s
  have ht : #t ≤ k+2 := (card_insert_le ..).trans (by omega)
  have hc : Fintype.card t ≤ B := (Fintype.card_coe _).trans_le (ht.trans hk)
  have hy (f : t) :
      Word (bus v B) 116 (readWire n f) ∧ ∀ x, readWire n f x < 2^ℓ := by
    obtain ⟨g,hg⟩ := f
    rcases mem_insert.mp hg with rfl|hn
    · exact ⟨hu,hz⟩
    exact ⟨((hv g hn).1.word hb (hv g hn).2).up 116,(hv g hn).2⟩
  obtain ⟨L,hL,ho⟩ := batch (by decide : 0 < 116) hw hc hb (fun f => (hy f).1)
  refine ⟨L,hL,t,ht,fun f hf => ⟨ho ⟨f,hf⟩,(hy ⟨f,hf⟩).2⟩,?_⟩
  rintro g (rfl|hg)
  · exact .inl (mem_insert_self ..)
  exact (ha g hg).imp_left (mem_insert_of_mem)

end ShortGCD.TC
