module

public import ShortGCD.Counting.LastUse

@[expose] public section

/-! # Last-use obstructions on optimal straight-line programs

A traversal reaching only inputs always exists for a list program.
For a large set of pairs the obstruction holds on every such traversal
of every short program with a strict run hitting 1 or 2.
-/

open Finset
open scoped Classical

namespace ShortGCD.Counting

open Packed.Graph

variable {k n : ℕ} {c d : Code} {x : Point}

def inputA (k : ℕ) : Vertex k := ⟨k, by omega⟩
def inputB (k : ℕ) : Vertex k := ⟨k+1, by omega⟩

lemma compile_inputs (c : Code) :
    (compile c).term (inputA _) = .a ∧ (compile c).term (inputB _) = .b := by
  induction c with
  | nil => exact ⟨rfl,rfl⟩
  | cons p c ih =>
    rw [compile]
    change (Graph.add _ _ _).term (inputA c.length).succ = .a ∧
      (Graph.add _ _ _).term (inputB c.length).succ = .b
    rw [add_succ, add_succ]
    exact ih

def Graph.Indexed (g : Graph k) :=
  ∀ i, (g.out i).val = i.val ∧ i.val < (g.lhs i).val ∧ i.val < (g.rhs i).val

lemma compile_indexed (c : Code) : (compile c).Indexed := by
  induction c with
  | nil => intro i; exact i.elim0
  | cons p c ih =>
    rw [compile]
    intro i
    cases i using Fin.cases with
    | zero => simp [Graph.add]
    | succ i => simpa [Graph.add] using ih i

lemma Graph.sweep {g : Graph k} (hg : g.Indexed) (r : Vertex k) (t : ℕ) (ht : t ≤ k) :
    ∃ L, g.Legal r L ∧ (∀ i ∈ L, i.val < t) ∧ ∀ v ∈ g.exposed r L, t ≤ v.val := by
  induction t with
  | zero => exact ⟨[], trivial, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨L,hl,h1,h2⟩ := ih (by omega)
    let i : Fin k := ⟨t,ht⟩
    obtain ⟨hz,ha,hb⟩ := hg i
    change (g.out i).val = t at hz
    change t < _ at ha hb
    by_cases h : g.out i ∈ g.exposed r L
    · have hne : i ∉ L := fun hm => (lt_irrefl t) (h1 i hm)
      refine ⟨i :: L, ⟨h,hne,hl⟩, ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.1 hj with rfl|hj
        · exact Nat.lt_succ_self _
        exact Nat.lt_succ_of_lt (h1 _ hj)
      · intro v hv
        simp only [exposed, expand, mem_insert, mem_erase] at hv
        rcases hv with rfl|rfl|⟨hne,hv⟩
        · exact ha
        · exact hb
        have hn : v.val ≠ (g.out i).val := fun e => hne (Fin.ext e)
        have := h2 v hv
        omega
    · refine ⟨L,hl,fun _ h => Nat.lt_succ_of_lt (h1 _ h),fun v hv => ?_⟩
      have hn : v.val ≠ (g.out i).val := by
        intro e; rw [← Fin.ext e] at h; exact h hv
      have := h2 v hv
      omega

def Graph.Full (g : Graph k) (r : Vertex k) (L : List (Fin k)) :=
  g.Legal r L ∧ g.exposed r L ⊆ {inputA k, inputB k}

theorem full_exists (c : Code) (r : Vertex c.length) :
    ∃ L, (compile c).Full r L := by
  obtain ⟨L,hl,_,hv⟩ := Graph.sweep (compile_indexed c) r c.length le_rfl
  refine ⟨L,hl,fun v h => ?_⟩
  have := hv _ h
  simp only [mem_insert, mem_singleton, Fin.ext_iff, inputA, inputB]
  omega

theorem hard_ranks (hn : 4 ≤ n) (hl : 100*loss n ≤ n) (hx : x ∈ hard n c)
    (hd : d ∈ codes (ShortGCD.sizeCost (2^n))) (hs : (compile d).Strict x)
    {r : Vertex d.length} (hr : (compile d).val x r = 1 ∨ (compile d).val x r = 2)
    {L : List (Fin d.length)} (h : (compile d).Full r L) :
    2^(n-100*loss n) < (compile d).sharedCost x r L * (compile d).rankCost x r L := by
  obtain ⟨hh,he⟩ := mem_sdiff.1 hx
  obtain ⟨ha,hb⟩ := compile_inputs d
  have h' := Graph.whole (fun _ h => pairs_box hn h) (mem_hits.1 hh).1 hs
    (fun hm => he (mem_biUnion.2 ⟨d,hd,hm⟩)) hr h.1 ha hb h.2
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^n))
  rw [← pow_add, show n+(n-100*loss n) = 2*n-100*loss n by omega]
  exact h'

end ShortGCD.Counting
