module

public import ShortGCD.Bezout.Endpoints

@[expose] public section

/-! # A fixed set of words at the boundary between successive rounds
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

open State TC
open Parallel (Level operate binary digit collect)

variable {X : Type} {A : Context X} {n m k d B w t s : ℕ}
  {x u : X → Row m} {v : X → Parallel.Row w} {a f g : X → ℕ} {z : X → State m}
  {table : X → Fin k → Row m} {p : Setting n}

abbrev Input (m k : ℕ) := Fin m ⊕ Fin k × Fin m
abbrev Cell (m k : ℕ) := Input m k ⊕ Option (Fin m)

def memory (x : Row m) (r : Fin k → Row m) (z : State m) : Cell m k → ℕ
  | .inl (.inl i) => x i
  | .inl (.inr (i,j)) => r i j
  | .inr none => z.w
  | .inr (some i) => z.u i

def budget (n m k : ℕ) := width n m + 2*n + (2*k+1) + 2*(m+1) + k*m

lemma counts (n m k) :
    Fintype.card (Cell m k) ≤ budget n m k ∧ Fintype.card (Field m) ≤ budget n m k := by
  simp only [Cell,Input,Field,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_option,Fintype.card_bool,budget]
  omega

lemma fits (n m k : ℕ) (v : X → Parallel.Row w) :
    m+1 ≤ (bus v (budget n m k)).cap 0 ∧ 2*k+1 ≤ (bus v (budget n m k)).cap 0 ∧
    2*n ≤ (bus v (budget n m k)).cap 0 := by
  simp only [bus,first_size,budget]
  omega

def ValidTable (n : ℕ) (r : Fin k → Row m) := ∀ i j, r i j < extent n m

theorem memory_bound {r : X} (hx : Fits n (x r)) (ht : ValidTable n (table r))
    (p : Setting n) (t : ℕ) (i : Cell m k) :
    memory (x r) (table r) (state p (x r) (table r) t) i < 2^width n m := by
  have hh : 2^n ≤ 2^width n m := Nat.pow_le_pow_right (by decide) (by unfold width; omega)
  have hs := bounded_state hx p (table r) t
  rcases i with ((i|⟨j,l⟩)|(_|i))
  · exact (hx i).trans_le hh
  · exact ht j l
  · exact hs.1.trans_le hh
  exact (hs.2 i).trans_le hh

def Ready (B : ℕ) (v : X → Parallel.Row w) (x : X → Row m) (table : X → Fin k → Row m)
    (z : X → State m) :=
  Available (bus v B) 0 x ∧ (∀ j, Available (bus v B) 0 (fun r => table r j)) ∧
    Visible (bus v B) 73 z

theorem expose (hx : Available A d x) (ht : ∀ j, Available A d (fun r => table r j))
    (hz : Visible A d z) (i : Cell m k) :
    Word A d (fun r => memory (x r) (table r) (z r) i) := by
  rcases i with ((i|⟨j,l⟩)|(_|i))
  · exact hx i
  · exact ht j l
  · exact hz.value
  exact hz.coeffs i

abbrev rows (n m k : ℕ) := TC.width (budget n m k) 988

theorem store (hx : ∀ r, Fits n (x r)) (ht : ∀ r, ValidTable n (table r))
    (p : Setting n) (t : ℕ) (hw : rows n m k ≤ w)
    (hm : ∀ i, Word (bus v (budget n m k)) 988
      (fun r => memory (x r) (table r) (state p (x r) (table r) t) i)) :
    ∃ L : List (Level w), L.length = 2965 ∧ Ready (budget n m k)
      (fun r => operate L (v r)) x table (fun r => state p (x r) (table r) t) := by
  have hh : width n m ≤ budget n m k := by unfold budget; omega
  obtain ⟨L,hL,he⟩ := batch (by decide : 0 < 988) hw (counts n m k).1 hh hm
  have hr (i) := (he i).word hh (fun r => memory_bound (hx r) (ht r) p t i)
  exact ⟨L,hL,fun i => hr (.inl (.inl i)),fun j l => hr (.inl (.inr (j,l))),
    ⟨(hr (.inr none)).up 73,fun i => (hr (.inr (some i))).up 73⟩⟩

end ShortGCD.Bezout
