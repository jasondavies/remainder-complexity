module

public import ShortGCD.Primitive
public import ShortGCD.Deterministic.Blocks

@[expose] public section

/-! # Eliminating register copies

A label records a map from logical registers to physical registers.
Different logical names may refer to the same physical value. An assignment
of a register changes only the next label. A remainder assignment may use
any slot left free by the other names, even one of its source slots.
One extra halt suffices if the original halt itself evaluates a remainder.
-/

noncomputable section

namespace ShortGCD.NoCopies

open Register Primitive Finset
open scoped Classical

abbrev Names (k : ℕ) := Fin k → Fin k
abbrev Label (k : ℕ) (ι : Type) := Option (ι × Names k)

variable {k n z : ℕ} {ι κ : Type}

/-- At most k-1 physical slots are needed by the other names. -/
theorem exists_free (φ : Names k) (i : Fin k) : ∃ r, ∀ j, j ≠ i → φ j ≠ r := by
  let S := univ.erase i
  have h : (S.image φ).card < k := by
    apply lt_of_le_of_lt card_image_le
    simp only [S,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    exact Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt) (by decide)
  by_contra! hn
  have hs : univ ⊆ S.image φ := by
    intro r _
    obtain ⟨j,hj,hr⟩ := hn r
    exact mem_image.mpr ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩,hr⟩
  exact h.not_ge (by simpa using card_le_card hs)

def free (φ : Names k) (i : Fin k) : Fin k := (exists_free φ i).choose

def Holds (s : Store k) (φ : Names k) (u : Fin k → ℕ) := ∀ i, s (φ i) = some (u i)

variable {s : Store k} {φ : Names k} {u : Fin k → ℕ}

theorem Holds.copy (h : Holds s φ u) (i j : Fin k) :
    Holds s (Function.update φ i (φ j)) (Function.update u i (u j)) := by
  intro r
  by_cases hr : r = i
  · subst r
    simp [h j]
  · simp [Function.update_of_ne hr,h r]

theorem Holds.write (h : Holds s φ u) (i : Fin k) (v : ℕ) :
    Holds (Function.update s (free φ i) (some v))
      (Function.update φ i (free φ i)) (Function.update u i v) := by
  intro r
  by_cases hr : r = i
  · subst r
    simp
  · have he : φ r ≠ free φ i := (exists_free φ i).choose_spec r hr
    simp [Function.update_of_ne hr,Function.update_of_ne he,h r]

variable (a₀ : Fin k) (P : ι → Line k ι) (f : Label k ι ≃ κ)

/-- The extra label `none` returns the result of a terminal remainder. -/
def emit (l : Label k ι) : Instruction k κ :=
  match l with
  | none => .halt a₀
  | some (pc,φ) =>
    match P pc with
    | .halt (.reg i) => .halt (φ i)
    | .halt (.rem i j) => .rem a₀ (φ i) (φ j) (f none)
    | .cmds [] => .halt a₀
    | .cmds (.assign i (.reg j) l :: _) =>
      let next := f (some (l,Function.update φ i (φ j)))
      .branch (φ j) next next
    | .cmds (.assign i (.rem x y) l :: _) =>
      .rem (free φ i) (φ x) (φ y) (f (some (l,Function.update φ i (free φ i))))
    | .cmds (.branch (.eq0 i) l r :: _) =>
      .branch (φ i) (f (some (l,φ))) (f (some (r,φ)))
    | .cmds (.branch .tt l _ :: _) => .branch (φ a₀) (f (some (l,φ))) (f (some (l,φ)))
    | .cmds (.branch .ff _ r :: _) => .branch (φ a₀) (f (some (r,φ))) (f (some (r,φ)))

def code (l : κ) := emit a₀ P f (f.symm l)

lemma code_at (l : Label k ι) : code a₀ P f (f l) = emit a₀ P f l := by
  simp [code]

theorem simulate (hd : ∀ l, Single (P l)) {l : ι} (hs : Holds s φ u)
    (h : All P z n (l,u)) :
    run (code a₀ P f) (n+1) (f (some (l,φ))) s = some z := by
  induction n generalizing l u s φ with
  | zero => exact False.elim h
  | succ n ih =>
    rw [run,code_at,emit]
    rw [All] at h
    cases hl : P l with
    | halt t =>
      rw [hl] at h
      cases t with
      | reg i => exact (hs i).trans h
      | rem i j =>
        change Term.value (.rem i j) u = some z at h
        rw [Term.value] at h
        split at h
        · contradiction
        next hy =>
          simpa only [hs i,hs j,hy,ite_false,run,code_at,emit,Function.update_self] using h
    | cmds cs =>
      have h₀ := hd l
      rw [hl] at h h₀
      obtain ⟨c,rfl⟩ := h₀
      have ht := h.2 c (by simp)
      cases c with
      | assign i t l' =>
        obtain ⟨v,hv,ht⟩ := ht
        cases t with
        | reg j =>
          rw [Term.value,Option.some.injEq] at hv
          subst v
          simpa only [hs j,ite_self] using ih (hs.copy i j) ht
        | rem x y =>
          rw [Term.value] at hv
          split at hv
          · contradiction
          next hy =>
            cases hv
            simpa only [hs x,hs y,hy,ite_false] using ih (hs.write i _) ht
      | branch t l' r =>
        cases t with
        | tt | ff => simpa [hs a₀,Test.value] using ih hs ht
        | eq0 i =>
          by_cases hi : u i = 0 <;>
            simp [Follows,Test.value,hs i,hi] at ht ⊢ <;> exact ih hs ht

/-- Compilation works with any initial contents of the scratch registers,
including all undefined, with the same register count and at most one
extra instruction per computation. -/
theorem compile (hk : 2 ≤ k) (p : Program k) (hd : p.Deterministic) :
    ∃ m : ℕ, ∃ Q : Fin (m+1) → Instruction k (Fin (m+1)),
      ∀ a b (scratch : Store k) z n, All p.line z n (0,TailProgram.inputs k a b) →
        run Q (n+1) 0 (initial a b scratch) = some z := by
  let x : Fin k := ⟨0,by omega⟩
  let y : Fin k := ⟨1,by omega⟩
  let φ : Names k := fun i => if i.val = 1 then y else x
  let start : Label k (Fin (p.L+1)) := some (0,φ)
  refine ⟨_,code x p.line (numbering start),?_⟩
  intro a b scratch z n h
  have hs : Holds (initial a b scratch) φ (TailProgram.inputs k a b) := by
    intro i
    by_cases hi : i.val = 1 <;> simp [φ,hi,initial,x,y,TailProgram.inputs]
  rw [← numbering_start start]
  exact simulate x p.line (numbering start) hd hs h

end ShortGCD.NoCopies
