module

public import ShortGCD.Bezout.Layout

@[expose] public section

/-! # Fixed and random tables in binary threshold circuits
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

theorem variable_table (p : Setting n) (m k : ℕ) :
    ∃ L : List (Level (rows n m k)), L.length = length p ∧
      ∀ x : Row m, Fits n x → ∀ r : Fin k → Row m, ValidTable n r →
        Parallel.packed L (concatenate n x r) = output n (answer p x r) := by
  let X := {x : Row m // Fits n x} × {r : Fin k → Row m // ValidTable n r}
  let x (j : X) := j.1.val
  let r (j : X) := j.2.val
  let v (j : X) := concatenate n (x j) (r j)
  let u (j : X) := Sum.elim (x j) (fun h : Fin k × Fin m => r j h.1 h.2)
  have hb : width n m ≤ budget n m k := by unfold budget; omega
  have hn : n ≤ width n m := by unfold width; omega
  have hh (i) := inputs (u:=u) (inOrder m k) (sizes n m k).2.1 i
  have hu : Available (bus (fun j => binary (rows n m k) (v j)) (budget n m k)) 0 x :=
    fun i => (hh (.inl i)).word hb (fun j => (j.1.2 i).trans_le
      (Nat.pow_le_pow_right (by decide) hn))
  obtain ⟨L,hL,he⟩ := compile (x:=x) (table:=r) (v:=v)
    (fun j => j.1.2) (fun j => j.2.2) p hu
    (fun i l => (hh (.inr (i,l))).word hb (fun j => j.2.2 i l))
  exact ⟨L,hL,fun x hx r hr => he (⟨x,hx⟩,⟨r,hr⟩)⟩

theorem fixed_table (p : Setting n) {r : Fin k → Row m} (h : ValidTable n r) :
    ∃ L : List (Level (rows n m k)), L.length = length p ∧
      ∀ x : Row m, Fits n x → Parallel.packed L (pack n x) = output n (answer p x r) := by
  let X := {x : Row m // Fits n x}
  let x (j : X) := j.val
  let v (j : X) := pack n (x j)
  let A := bus (fun j => binary (rows n m k) (v j)) (budget n m k)
  have hb : n ≤ budget n m k := by unfold budget; omega
  have hn : width n m ≤ A.cap 0 := by
    simp only [A,bus,first_size,budget]; omega
  have hh (i) := inputs (u:=x) (Equiv.refl (Fin m)) (sizes n m k).1 i
  have hu : Available A 0 x := fun i => (hh i).word hb (fun j => j.2 i)
  obtain ⟨L,hL,he⟩ := compile (x:=x) (table:=fun _ => r) (v:=v)
    (fun j => j.2) (fun _ => h) p hu
    (fun i l => Word.const ((h i l).trans_le (Nat.pow_le_pow_right (by decide) hn)))
  exact ⟨L,hL,fun y hy => he ⟨y,hy⟩⟩

theorem sample_valid {r : Fin (p.count m s) → Row m} (h : r ∈ p.samples m s) :
    ValidTable n r := by
  intro i
  exact mem_box.mp (mem_draws.mp h i)

def Solves (n : ℕ) (m : ℕ) (L : List (Level w)) :=
  ∀ x : Row m, Fits n x → ∃ r : Report m, r.Sound x n ∧ r.flag = 1 ∧
    Parallel.packed L (pack n x) = output n r

theorem deterministic (p : Setting n) (m s : ℕ) (hs : 0 < s) :
    ∃ L : List (Level (rows n m (p.count m s))), L.length = length p ∧ Solves n m L := by
  obtain ⟨r,hr,hu⟩ := p.exists_table m hs
  obtain ⟨L,hL,he⟩ := fixed_table p (sample_valid hr)
  exact ⟨L,hL,fun x hx => ⟨_,sound hx p r,success (works hu) hx,he x hx⟩⟩

def Full (p : Setting n) (r : Fin k → Row m) :=
  ∀ x, Fits n x → (answer p x r).flag = 1

theorem randomized (p : Setting n) (m s : ℕ) :
    ∃ L : List (Level (rows n m (p.count m s))), L.length = length p ∧
      (∀ x : Row m, Fits n x → ∀ r ∈ p.samples m s, (answer p x r).Sound x n ∧
        Parallel.packed L (concatenate n x r) = output n (answer p x r)) ∧
      2^s * #{r ∈ p.samples m s | ¬ Full p r} ≤ #(p.samples m s) := by
  obtain ⟨L,hL,he⟩ := variable_table p m (p.count m s)
  refine ⟨L,hL,fun x hx r h => ⟨sound hx p r,he x hx r (sample_valid h)⟩,
    le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (few_failures p m s)⟩
  intro r hr
  obtain ⟨ht,hf⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨ht,fun h => hf (fun _ hx => success h hx)⟩

end ShortGCD.Bezout
