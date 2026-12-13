module

public import ShortGCD.Parallel.Reconstruct
public import ShortGCD.Parallel.Adder

@[expose] public section

/-! # The five layers from residues to binary inputs
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

variable {X : Type} {P n m t : ℕ} {s r : Finset ℕ} {f : X → ℕ}

def partialSums (h : Source P n r) (x : ℕ) : Option (Fin n) → ℕ
  | none => quotient h x
  | some j => ∑ p : r, digit (radix n) (fragment h p (x%p.val)) j

theorem Grid.source (h : Grid P n s) : ∃ r ⊆ s, Source P n r := by
  have hn := h.small.trans_le h.size_le
  obtain ⟨r,hr,hcard⟩ := exists_subset_card_eq (show n+2 ≤ #s by omega)
  exact ⟨r,hr,⟨⟨(card_le_card hr).trans h.size,fun p hp => h.prime p (hr hp),
    fun p hp => h.top p (hr hp)⟩,hcard⟩⟩

theorem Source.length (h : Source P n r) : Fintype.card (Option r) < radix n := by
  rw [Fintype.card_option,Fintype.card_coe,h.card]
  exact radix_lower n

theorem Grid.first (h : Grid P n s) (hr : r ⊆ s) (g : Source P n r)
    (hf : ∀ x, f x < 2^n) :
    Ready s 1 (input ∘ f) (partialSums g ∘ f) := by
  let host : r ↪ s := ⟨fun p => ⟨p.val,hr p.property⟩,
    fun p q e => Subtype.ext (congrArg (fun a : s => a.val) e)⟩
  have hr' : Ready s 0 (input ∘ f) (fun x (p : r) => f x % p.val) :=
    ⟨[],rfl,host,fun _ => id,fun _ _ => rfl⟩
  have hs : Fintype.card (Option (Fin n)) ≤ #s := by
    have := h.small.trans_le h.size_le
    rw [Fintype.card_option,Fintype.card_fin]
    omega
  apply hr'.step h.prime_min hs
  rintro (_|j)
  · refine ⟨fun x => estimate g (f x),⟨part g,fun _ => rfl⟩,?_,
      fun e => (e + (n+2))/(4*(n+2)),fun x => g.recover (hf x)⟩
    intro x
    apply (g.estimate_le _).trans_lt
    unfold capacity
    nlinarith
  · apply Form.next
    · exact ⟨fun p z => digit (radix n) (fragment g p z) j,fun _ => rfl⟩
    · intro x
      have ht : Fintype.card r < radix n := by
        rw [Fintype.card_coe,g.card]
        have := radix_lower n
        omega
      exact (column_bound (radix_pos n) ht (fun p : r => fragment g p (f x % p.val)) j).trans
        (radix_room n)

theorem Grid.second (h : Grid P n s) (hr : r ⊆ s) (g : Source P n r)
    (hf : ∀ x, f x < 2^n) :
    Ready s 2 (input ∘ f) (fun x (j : Fin n) => column (radix n) (pieces g (f x)) j) := by
  apply (h.first hr g hf).step h.prime_min h.positions
  intro j
  apply Form.next
  · simp only [column,Fintype.sum_option]
    exact (Form.single (v:=partialSums g ∘ f) none
      (fun z => digit (radix n) (correction n (modulus r) z) j)).add (Form.get (some j))
  · intro x
    exact (column_bound (radix_pos n) g.length _ _).trans (radix_room n)

/-- All the input bits are available after five simultaneous updates. -/
theorem Grid.binary (h : Grid P n s) (hf : ∀ x, f x < 2^n) :
    Ready s 5 (input ∘ f) (fun x (i : Fin n) => digit 2 (f x) i) := by
  obtain ⟨r,hr,g⟩ := h.source
  have hh := h.bits (v:=pieces g ∘ f) g.length (h.second hr g hf)
  have hfun : (fun x (i : Fin n) => digit 2 (∑ a, pieces g (f x) a) i) =
      (fun x (i : Fin n) => digit 2 (f x) i) := by
    funext x i
    rw [← digit_mod _ i.isLt,pieces_mod g (hf x)]
  rw [← hfun]
  exact hh

end ShortGCD.Parallel
