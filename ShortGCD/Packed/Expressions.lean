module

public import ShortGCD.Packed.Route
public import ShortGCD.Deterministic.Expr

@[expose] public section

/-! # Reusing a fixed finite expression in a derivation

At an actual input, each selector has a definite chosen branch. Only
the remainders in that branch are needed. A zero divisor denotes a
copy in the expression semantics and requires no remainder call.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

namespace Expressions

open Deterministic Deterministic.Kind

variable {X Y : Type} {A : Encoding X} {D : Encoding Y} {k : Kind}
    {s : Shape} {S : Finset ℝ} {x y : ℝ} {n m : ℕ}

def project : {k : Kind} → Val k → ℝ
  | data, x => x
  | count, _ => 0

theorem take_residue (hx : Calc S n x) (hy : Calc S m y) (hp : 0 ≤ x) (hq : 0 ≤ y) :
    0 ≤ residue x y ∧ Calc S (n+m+1) (residue x y) := by
  rcases hq.eq_or_lt with he|h
  · subst y
    simpa [residue] using And.intro hp (hx.cost (by omega : n ≤ n+m+1))
  have h₁ := (le_div_iff₀ h).mp (Nat.floor_le (div_nonneg hp hq))
  have h₂ := (div_lt_iff₀ h).mp (Nat.lt_floor_add_one (x/y))
  exact ⟨sub_nonneg.mpr h₁,hx.rem hy ⌊x/y⌋₊ rfl (sub_nonneg.mpr h₁)
    (by unfold residue; linarith)⟩

theorem project_expr (e : Expr s k) :
    ∃ n : ℕ, ∀ (u : Env s) (S : Finset ℝ), 0 ∈ S →
      (∀ i, 0 ≤ u data i ∧ u data i ∈ S) →
      0 ≤ project (e.eval u) ∧ Calc S n (project (e.eval u)) := by
  induction e with
  | @get k i =>
    refine ⟨0,fun u _ hz h => ?_⟩
    cases k
    · exact ⟨(h i).1,.get (h i).2⟩
    · exact ⟨le_rfl,.get hz⟩
  | zero | le | num | inc | dec => exact ⟨0,fun _ _ hz _ => ⟨le_rfl,.get hz⟩⟩
  | rem x y ix iy =>
    obtain ⟨a,ha⟩ := ix
    obtain ⟨b,hb⟩ := iy
    refine ⟨a+b+1,fun u S hz h => ?_⟩
    obtain ⟨hp,hx⟩ := ha u S hz h
    obtain ⟨hq,hy⟩ := hb u S hz h
    exact take_residue hx hy hp hq
  | mux t x y _ ix iy =>
    obtain ⟨a,ha⟩ := ix
    obtain ⟨b,hb⟩ := iy
    refine ⟨max a b,fun u S hz h => ?_⟩
    rw [Expr.eval]
    split
    · exact ⟨(ha u S hz h).1,(ha u S hz h).2.cost (le_max_left ..)⟩
    · exact ⟨(hb u S hz h).1,(hb u S hz h).2.cost (le_max_right ..)⟩

def cells (A : Encoding X) (x : X) : Finset ℝ := by
  let _ := Fintype.ofFinite (A.shape.slot data)
  exact insert 0 (univ.image (A.store x data))

def Valid (A : Encoding X) := ∀ x i, (0:ℝ) ≤ A.store x data i

theorem cell {x : X} (i : A.shape.slot data) : A.store x data i ∈ cells A x := by
  let _ := Fintype.ofFinite (A.shape.slot data)
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))

theorem zero {x : X} : (0:ℝ) ∈ cells A x := mem_insert_self ..

theorem subset {x : X} (hz : (0:ℝ) ∈ S) (h : ∀ i, A.store x data i ∈ S) :
    cells A x ⊆ S := by
  apply insert_subset hz
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact h i

theorem expression {f : X → ℝ} (h : Datum A f) (hv : Valid A) :
    ∃ n, ∀ x, Route (cells A x) n {f x} := by
  obtain ⟨e,he⟩ := h
  obtain ⟨n,hn⟩ := project_expr e
  refine ⟨n,fun x => ?_⟩
  rw [←he x]
  exact Route.get (hn _ _ zero fun i => ⟨hv x i,cell i⟩).2

theorem maps {f : X → Y} (h : Maps A D f) (hv : Valid A) :
    ∃ n, ∀ x, Route (cells A x) n (cells D (f x)) := by
  let _ := Fintype.ofFinite (D.shape.slot data)
  choose n hn using fun i => expression (h data i) hv
  let m := univ.sup n
  refine ⟨(Fintype.card (D.shape.slot data)+1)*m,fun x => ?_⟩
  have hd : #(cells D (f x)) ≤ Fintype.card (D.shape.slot data)+1 :=
    cons_card (card_image_le.trans (card_univ.le))
  refine (Route.gather (n:=m) ?_).cost (Nat.mul_le_mul_right _ hd)
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact (Route.drop (singleton_subset_iff.mpr zero)).cost (Nat.zero_le _)
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact (hn i x).cost (le_sup (f:=n) (mem_univ i))

end Expressions

end ShortGCD.Packed
