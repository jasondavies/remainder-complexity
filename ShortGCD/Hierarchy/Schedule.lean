module

public import ShortGCD.Hierarchy.Cone
public import ShortGCD.Hierarchy.Trace

@[expose] public section

/-! # A schedule using the minimum number of calls

Enter a block with two consecutive chain values. Its leaf saves
one intermediate value across three steps. At an internal vertex
carry the completed left value throughout the right subtree.
-/

namespace ShortGCD.Hierarchy

open Finset Search Space

variable {S : Finset ℕ} {i j t n k h : ℕ}

def pair (j : ℕ) : Finset ℕ := {chain j,chain (j+1)}

lemma pair_size (j : ℕ) : (pair j).card = 2 := by simp [pair,(chain_lt j).ne]

lemma slide (hj : chain (j+2) ∈ S) :
    Trace (graphGate S) ∅ 2 (pair j) 1 (pair (j+1)) := by
  have h0 : Trace (graphGate S) ∅ 2 (pair j) 0 (pair j) := .start _ (pair_size _).le
  refine h0.step (x:=chain j) (y:=chain (j+1)) (z:=chain (j+2))
    (by simp [pair]) (by simp [pair]) ⟨chain_lt j,chain_next j,hj⟩ ?_ (pair_size _).le
  simp [pair,insert_subset_iff]

lemma slides (h : ∀ t, j+2 ≤ t → t ≤ j+n+1 → chain t ∈ S) :
    Trace (graphGate S) ∅ 2 (pair j) n (pair (j+n)) := by
  induction n with
  | zero => exact .start _ (pair_size _).le
  | succ n ih =>
    exact (ih (fun t ht hu => h t ht (by omega))).trans
      (slide (h _ (by omega) (by omega)))

def enter (i : ℕ) := pair (6*i-2)

lemma enter_size (i : ℕ) : (enter i).card = 2 := pair_size _

lemma close_leaf (ha : atom i ∈ S) :
    Trace (graphGate S) ∅ 3 (insert (chain (6*i+2)) (enter (i+1))) 1
      (insert (atom i) (enter (i+1))) := by
  have hr (x : ℕ) : (insert x (enter (i+1))).card ≤ 3 :=
    (card_insert_le ..).trans (by rw [enter_size])
  have h0 : Trace (graphGate S) ∅ 3 (insert (chain (6*i+2)) (enter (i+1))) 0
      (insert (chain (6*i+2)) (enter (i+1))) := .start _ (hr _)
  refine h0.step (mem_insert_self ..) (y:=chain (6*i+5)) ?_ (z:=atom i)
    ⟨chain_strict (by omega),rfl,ha⟩ (insert_subset_insert _ (subset_insert ..)) (hr _)
  exact mem_insert_of_mem (by simp [enter,pair,show 6*(i+1)-2 = 6*i+4 by omega])

def price (h i : ℕ) := 8*2^h - if i = 0 then 3 else 1

lemma price_succ (h i : ℕ) : price (h+1) i = price h i + price h (i+2^h) + 1 := by
  have : 0 < 2^h := by positivity
  unfold price
  rw [pow_succ,ite_eq_right (by omega : i+2^h ≠ 0)]
  split <;> omega

lemma leaf (hs : forest 0 i ⊆ S) :
    Trace (graphGate S) ∅ 3 (enter i) (price 0 i) (insert (atom i) (enter (i+1))) := by
  let u := 6*i-2
  let n := 6*i+1-u
  have ht {t} (hl : 6*i ≤ t) (hu : t < 6*(i+1)) : chain t ∈ S :=
    hs (chain_mem hl (by rwa [pow_zero]))
  have eq : u+n = 6*i+1 := by unfold n u; omega
  have e : Trace (graphGate S) ∅ 2 (enter i) n (pair (6*i+1)) := by
    rw [← eq]
    apply slides (j:=u) (n:=n)
    intro t h g
    have : 6*i ≤ u+2 := by dsimp [u]; omega
    exact ht (by omega) (by omega)
  have f : Trace (graphGate S) ∅ 2 (pair (6*i+1)) 3 (enter (i+1)) := by
    rw [enter,show 6*(i+1)-2 = 6*i+1+3 by omega]
    apply slides
    intro t a b
    exact ht (by omega) (by omega)
  have g := f.keep (chain (6*i+2))
  rw [insert_eq_of_mem (by simp [pair] : chain (6*i+2) ∈ pair (6*i+1))] at g
  have hp : price 0 i = n+3+1 := by
    unfold price n u
    rw [pow_zero]
    split <;> omega
  rw [hp]
  exact ((e.widen (by decide : 2 ≤ 3)).trans g).trans
    (close_leaf (hs (by rw [forest,block]; exact mem_insert_self ..)))

lemma combine (he : tip (h+1) i ∈ S) (u : ℕ) :
    Trace (graphGate S) ∅ (h+4)
      (insert (tip h i) (insert (tip h (i+2^h)) (enter u))) 1
      (insert (tip (h+1) i) (enter u)) := by
  have room (x : ℕ) : (insert x (enter u)).card ≤ 3 :=
    (card_insert_le ..).trans (by rw [enter_size])
  let P := insert (tip h i) (insert (tip h (i+2^h)) (enter u))
  have hp : P.card ≤ h+4 := (card_insert_le ..).trans (by have := room (tip h (i+2^h)); omega)
  have hr := subset_insert (tip h i) (insert (tip h (i+2^h)) (enter u))
  have h0 : Trace (graphGate S) ∅ (h+4) P 0 P := .start _ hp
  exact h0.step (mem_insert_self ..) (hr (mem_insert_self ..))
    ⟨next_tip h i,rfl,he⟩ (insert_subset_insert _ ((subset_insert ..).trans hr))
    ((room _).trans (by omega))

theorem schedule (hs : forest h i ⊆ S) :
    Trace (graphGate S) ∅ (h+3) (enter i) (price h i)
      (insert (tip h i) (enter (i+2^h))) := by
  induction h generalizing i with
  | zero => exact leaf hs
  | succ h ih =>
    rw [forest] at hs
    obtain ⟨he,hsub⟩ := insert_subset_iff.mp hs
    have l := (ih (subset_union_left.trans hsub)).widen (Nat.le_succ _)
    have r := (ih (subset_union_right.trans hsub)).keep (tip h i)
    rw [price_succ,show i+2^(h+1) = i+2^h+2^h by rw [pow_succ]; omega]
    exact (l.trans r).trans (combine he _)

theorem ready (h : ℕ) :
    Reach (graphGate (forest h 0)) {0,1} ∅ (h+3) (work h) (tip h 0) :=
  ⟨_,le_rfl,_,schedule (Subset.refl _),mem_insert_self ..⟩

lemma gap (h : ℕ) : node 0 (chain 2) ∉ forest h 0 := by
  intro he
  rcases position he with ⟨t,_,_,eq⟩|⟨j,_,_,ha⟩
  · rcases le_or_gt t 2 with ht|ht
    · exact (node_gt_right 0 (chain 2)).not_ge (eq ▸ chain_strict.monotone ht)
    have h3 : node 0 (chain 2) < chain 3 := by decide
    exact h3.not_ge ((chain_strict.monotone (show 3 ≤ t from ht)).trans_eq eq.symm)
  exact ha.le.not_gt (node_lt (chain_strict (show 0 < 6*j+2 by omega))
    (chain_strict (by omega)))


end ShortGCD.Hierarchy
