module

public import ShortGCD.Counting.Projection
public import ShortGCD.Counting.Labelling
public import ShortGCD.Counting.Families

@[expose] public section

/-! # One graph per expression support, including repeated calls
-/

noncomputable section

namespace ShortGCD.Counting

open Finset Real
open scoped Classical


variable {k K X Y : ℕ} {G : Finset Point} {x : Point}

def tableOf (k : ℕ) (s : ↥(ground k)) : Table s.val k :=
  Classical.choice (Table.exists_table (mem_ground.mp s.property).1 (mem_ground.mp s.property).2)

def tables (k : ℕ) := (ground k).attach.image fun s => (tableOf k s).graph

theorem tables_count (k : ℕ) : #(tables k) ≤ 18^(k+2) * (k+2).factorial :=
  (card_image_le.trans (le_of_eq card_attach)).trans (ground_count k)

/-- Graphs of a fixed size, with sizes allowed to vary between levels. -/
def batch (G : Finset Point) (Y : ℕ) (F : Finset (Graph k)) :=
  F.biUnion fun g => g.cheap G Y

def upto {width : ℕ → ℕ} (G : Finset Point) (K Y : ℕ)
    (F : (i : ℕ) → Finset (Graph (width i))) :=
  (range (K+1)).biUnion fun i => batch G Y (F i)

/-- Strict hits with at most K distinct compound expressions. The
length of the list and the multiplicities have no upper bound. -/
def compact (G : Finset Point) (K Y : ℕ) : Finset Point :=
  G.filter fun x => ∃ (l : ℕ) (g : Graph l), Corpus g.support ∧
    #(compound g.support) ≤ K ∧ x ∈ g.cheap G Y

theorem compact_subset (hG : ∀ x ∈ G, Box X x) (K Y : ℕ) :
    compact G K Y ⊆ upto (width:=fun i => 4*i) G K Y tables := by
  intro x hx
  obtain ⟨_,l,g,hc,hk,he⟩ := mem_filter.mp hx
  let k := #(compound g.support)
  let d : ↥(ground k) := ⟨_,mem_ground.mpr ⟨hc,rfl⟩⟩
  have hd : (tableOf k d).graph ∈ tables k :=
    mem_image_of_mem (fun d => (tableOf k d).graph) (mem_attach _ d)
  have hi : x ∈ (tableOf k d).graph.cheap G Y :=
    (tableOf k d).covers (g:=g) rfl hG Y he
  unfold upto
  apply mem_biUnion.mpr
  refine ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),?_⟩
  unfold batch
  exact mem_biUnion.mpr ⟨_,hd,hi⟩

lemma compact_of_list {c : Packed.Graph.Code} (hx : x ∈ (compile c).cheap G Y)
    (hc : #(compound (compile c).support) ≤ K) : x ∈ compact G K Y :=
  mem_filter.mpr ⟨(Graph.mem_cheap.mp hx).1,c.length,compile c,support_closed c,hc,hx⟩

theorem covered_subset (G : Finset Point) (K Y : ℕ) :
    covered G K Y ⊆ compact G K Y := by
  intro x hx
  obtain ⟨c,hc,he⟩ := mem_biUnion.mp hx
  exact compact_of_list he ((Graph.compound_le (support_closed c)).trans (length_le hc))

end ShortGCD.Counting
