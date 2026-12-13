module

public import ShortGCD.Streaming.Cost

@[expose] public section

/-! # Reusing the same two-input program online

When the binary program returns a slot, rename that slot to register 0
in the finite control. The next read puts the new input in the slot
named 1. No work register is cleared, and no value is copied.
-/

namespace ShortGCD.Streaming

open Primitive (Store)

variable {k : ℕ} {ι : Type} (hk : 2 ≤ k) (P : ι → Primitive.Instruction k ι) (start : ι)

abbrev Label (k : ℕ) (ι : Type) := Fin k ⊕ (ι × Fin k)

def left : Fin k := ⟨0,by omega⟩
def right : Fin k := ⟨1,by omega⟩
def name (i : Fin k) := Equiv.swap (left hk) i

def request (i : Fin k) : Instruction k (Label k ι) :=
  .read i (name hk i (right hk)) (.inr (start,i))

def table : Label k ι → Instruction k (Label k ι)
  | .inl i => request hk start i
  | .inr (pc,i) =>
    let φ := name hk i
    match P pc with
    | .halt j => request hk start (φ j)
    | .branch j l r => .branch (φ j) (.inr (l,i)) (.inr (r,i))
    | .rem j x y l => .rem (φ j) (φ x) (φ y) (.inr (l,i))

theorem ready {s : Store k} {i : Fin k} {a : ℕ} (ha : s i = some a) (b : ℕ) :
    Function.update s (name hk i (right hk)) (some b) ∘ name hk i =
      Primitive.initial a b (s ∘ name hk i) := by
  rw [Function.update_comp_eq_of_injective s (name hk i).injective]
  funext j
  by_cases hj : j = right hk
  · subst j
    simp [Primitive.initial,right]
  · rw [Function.update_of_ne hj]
    have h₁ : j.val ≠ 1 := fun h => hj (Fin.ext h)
    by_cases h₀ : j = left hk
    · subst j
      have hleft : (left hk).val = 0 := rfl
      simpa [Primitive.initial,hleft,name] using ha
    · have hz : j.val ≠ 0 := fun h => h₀ (Fin.ext h)
      simp [Primitive.initial,h₁,hz]

/-- The halt of each binary computation serves as the next read.
Any unused budget can be passed to the continuation. -/
theorem simulate {m n z w : ℕ} {xs : List ℕ} {i : Fin k} {s : Store k} {l : ι}
    (h : Primitive.run P n l (s ∘ name hk i) = some z)
    (cont : ∀ (r : ℕ) (s' : Store k) (j : Fin k), s' j = some z →
      run (table hk P start) (m+r+1) (.inl j) s' xs = some w) :
    run (table hk P start) (m+n) (.inr (l,i)) s xs = some w := by
  induction n generalizing s l with
  | zero => simp [Primitive.run] at h
  | succ n ih =>
    rw [Primitive.run] at h
    rw [Nat.add_succ,run,table]
    cases he : P l with
    | halt j =>
      rw [he] at h
      have ht := cont n s (name hk i j) h
      rw [run,table] at ht
      exact ht
    | branch j l r =>
      simp only [he,Function.comp_apply] at h
      cases hj : s (name hk i j) with
      | none => simp [hj] at h
      | some v =>
        by_cases hv : v = 0 <;> simp [hj,hv] at h ⊢ <;> exact ih h
    | rem j x y l =>
      simp only [he,Function.comp_apply] at h
      cases hx : s (name hk i x) with
      | none => simp [hx] at h
      | some a =>
        cases hy : s (name hk i y) with
        | none => simp [hx,hy] at h
        | some b =>
          by_cases hb : b = 0
          · simp [hx,hy,hb] at h
          · simp only [hx,hy,hb,ite_false] at h ⊢
            apply ih
            rw [Function.update_comp_eq_of_injective _ (name hk i).injective]
            exact h

/-- Reuse any binary operation for a left fold with a specified sum of costs. -/
theorem fold {op f : ℕ → ℕ → ℕ}
    (h : ∀ a b s, Primitive.run P (f a b) start (Primitive.initial a b s) = some (op a b))
    (cost : ℕ → List ℕ → ℕ) (hcost : ∀ a b xs, cost a (b::xs) = f a b + cost (op a b) xs)
    (a : ℕ) (xs : List ℕ) (s : Store k) (i : Fin k) (ha : s i = some a) (r : ℕ) :
    run (table hk P start) (r + cost a xs + 1) (.inl i) s xs =
      some (xs.foldl op a) := by
  induction xs generalizing a s i r with
  | nil => simpa [run,table,request] using ha
  | cons b xs ih =>
    rw [run,table,request,List.foldl_cons,hcost]
    have ht : Primitive.run P (f a b) start
        (Function.update s (name hk i (right hk)) (some b) ∘ name hk i) = some (op a b) := by
      rw [ready hk ha]
      exact h _ _ _
    rw [show r+(f a b + cost (op a b) xs) =
      r + cost (op a b) xs + f a b by omega]
    apply simulate hk P start ht
    intro u s' j hj
    rw [Nat.add_right_comm r _ u]
    exact ih _ s' j hj _

/-- The two-input theorem alone implies the streaming theorem. -/
theorem of_binary (h : Primitive.FastGCD) : FastGCD := by
  obtain ⟨k,hk,n,P,t,ht,⟨B,hB,hr⟩,_⟩ := h
  refine ⟨k,hk,Label k (Fin (n+1)),inferInstance,table hk P 0,.inl (left hk),
    fun a xs => charge t a xs+1,2*B,by positivity,?_,fun _ _ _ => Rate.total hr hB⟩
  intro a xs s hs
  simpa only [Nat.zero_add] using
    fold hk P 0 ht (charge t) (fun _ _ _ => rfl) a xs s (left hk) (hs _ rfl) 0

end ShortGCD.Streaming
