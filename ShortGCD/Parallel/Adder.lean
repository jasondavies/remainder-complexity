module

public import ShortGCD.Parallel.Digits
public import ShortGCD.Parallel.Wiring

@[expose] public section

/-! # An adder using three more layers after the column sums
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

variable {X α : Type} [Fintype α] {s : Finset ℕ} {P n m t : ℕ}
  {start : X → State} {F : X → ℕ → ℕ} {v : X → α → ℕ}

/-- The same stock of primes is reused in every layer. -/
structure Grid (P n : ℕ) (s : Finset ℕ) : Prop extends Pool P s where
  size_le : capacity n ≤ #s
  prime_min : ∀ p ∈ s, capacity n ≤ p

theorem Grid.small (_h : Grid P n s) : n+3 < capacity n :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt (room n)

theorem Grid.positions (h : Grid P n s) : Fintype.card (Fin n) ≤ #s := by
  rw [Fintype.card_fin]
  have := h.small
  have := h.size_le
  omega

theorem Grid.columns (h : Grid P n s) (hs : Fintype.card α < radix n)
    (hr : Ready s t start (fun x (j : Fin n) => column (radix n) (v x) j)) :
    Ready s (t+1) start (fun x (j : Fin n) => stream n (v x) j) := by
  apply hr.step h.prime_min h.positions
  intro j
  apply Form.next
  · change Form _ (fun x => column (radix n) (v x) j % radix n +
      high (radix n) (column (radix n) (v x)) j)
    apply Form.add (Form.single j (· % radix n))
    rcases j with ⟨_|i,hi⟩
    · exact Form.single ⟨0,hi⟩ (fun _ => 0)
    exact Form.single (v:=fun x (j : Fin n) => column (radix n) (v x) j)
      ⟨i,by omega⟩ (· / radix n)
  · intro x
    exact (Nat.lt_succ_self _).trans ((stream_bound hs _ _).trans (short_room n))

abbrev Checks (n : ℕ) := Fin n ⊕ Fin n × Fin n

def tests (n : ℕ) (f : ℕ → ℕ) : Checks n → ℕ
  | .inl j => f j
  | .inr (j,i) => found (radix n) f j i

theorem Grid.tests (h : Grid P n s) (hf : ∀ x i, F x i + 1 < 2*radix n)
    (hr : Ready s t start (fun x (j : Fin n) => F x j)) :
    Ready s (t+1) start (fun x => Parallel.tests n (F x)) := by
  have hsize : Fintype.card (Checks n) ≤ #s := by
    simp only [Checks,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact (show n + n*n ≤ (n+3)^2 by nlinarith).trans ((room n).le.trans h.size_le)
  apply hr.step h.prime_min hsize
  rintro (j|⟨j,i⟩)
  · exact (Form.get j).next (fun x =>
      (Nat.lt_succ_self _).trans ((hf x _).trans (short_room n)))
  refine ⟨fun x => failures (radix n) (F x) i j,?_,?_,
    fun r => if i < j ∧ r = 0 then 1 else 0,fun _ => rfl⟩
  · exact ⟨fun l => reject (radix n) i j l, fun _ => rfl⟩
  · intro x
    exact (failures_bound ..).trans_lt ((Nat.lt_add_of_pos_right (by decide : 0 < 3)).trans h.small)

theorem form_signal (F : X → ℕ → ℕ) (j : Fin n) :
    Form (fun x => tests n (F x)) (fun x => signal n (F x) j) := by
  apply Form.add (Form.single (Sum.inl j) (· * (n+1)))
  exact Form.sum (l:=univ) (f:=fun x => found (radix n) (F x) j)
    (fun i => Form.get (Sum.inr (j,i)))

theorem Grid.bits (h : Grid P n s) (hs : Fintype.card α < radix n)
    (hr : Ready s t start (fun x (j : Fin n) => column (radix n) (v x) j)) :
    Ready s (t+3) start (fun x (i : Fin n) => digit 2 (∑ a, v x a) i) := by
  have hf (x : X) := stream_bound hs (v x)
  have h₁ := h.columns hs hr
  have h₂ := h.tests (F:=fun x => stream n (v x)) hf h₁
  apply h₂.step h.prime_min h.positions
  intro i
  exact ⟨_,form_signal (fun x => stream n (v x)) (locate i),
    fun x => signal_bound (hf x) _,interpret i,fun x => interpret_signal hs (v x) i⟩

end ShortGCD.Parallel
