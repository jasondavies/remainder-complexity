module

public import ShortGCD.Hierarchy.Layout
public import ShortGCD.Hierarchy.Trace

@[expose] public section

/-! # The numerical realization of a graph

Each nonterminal graph vertex has a label above one. The goal
itself is interpreted by one. Labels past the graph are reserved
for computations that deviate from its prescribed edges.
-/

namespace ShortGCD.Hierarchy

open Finset Search

structure Model (S : Finset ℕ) (d r B : ℕ) where
  rooted : Cone d S
  proper : 1 < d
  E : ℕ → ℕ
  table : Diagram (target S d (slot S d+r)) B (slot S d+r) 0 E

namespace Model

variable {S P Q : Finset ℕ} {i j v w d r B a b x y z t : ℕ} (M : Model S d r B)

include M

def val (i : ℕ) := if i = d then 1 else M.E (slot S i)

@[simp] lemma val_goal : M.val d = 1 := by simp [val]

lemma val_label (e : i ≠ d) : M.val i = M.E (slot S i) := ite_eq_right e

@[simp] lemma val_zero : M.val 0 = M.E 0 := by
  rw [M.val_label (by have := M.proper; omega),slot_zero]

@[simp] lemma val_one : M.val 1 = M.E 1 := by
  rw [M.val_label M.proper.ne,slot_one M.rooted.left]

lemma input_bound : 1 < slot S d := by
  have hh := slot_lt M.rooted.right M.proper
  rwa [slot_one M.rooted.left] at hh

lemma first : M.E 1 < M.E 0 :=
  M.table.order (Nat.zero_le _) (by decide) (by have := M.input_bound; omega)

lemma second : B+1 < M.E 1 :=
  M.table.large (Nat.zero_le _) (by have := M.input_bound; omega)

lemma cop : Nat.Coprime (M.E 0) (M.E 1) :=
  M.table.cop (Nat.zero_le _) (by decide) (by have := M.input_bound; omega)

lemma member (hi : i ∈ S) (e : i ≠ d) : slot S i < slot S d :=
  slot_before M.rooted hi e

lemma high (hi : i ∈ S) (e : i ≠ d) : B+1 < M.val i := by
  rw [M.val_label e]
  exact M.table.large (Nat.zero_le _) (by have := M.member hi e; omega)

lemma pos (hi : i ∈ S) : 0 < M.val i := by
  by_cases e : i = d
  · rw [e,M.val_goal]
    exact Nat.one_pos
  exact (Nat.succ_pos B).trans (M.high hi e)

lemma order (hi : i ∈ S) (hj : j ∈ S) (he : i < j) : M.val j < M.val i := by
  have ne := (he.trans_le (M.rooted.top j hj)).ne
  by_cases e : j = d
  · rw [e,M.val_goal]
    exact lt_of_le_of_lt (Nat.le_add_left ..) (M.high hi ne)
  rw [M.val_label ne,M.val_label e]
  exact M.table.order (Nat.zero_le _) (slot_lt hi he) (by have := M.member hj e; omega)

lemma inj : Set.InjOn M.val (S : Set ℕ) := by
  intro i hi j hj eq
  rcases lt_trichotomy i j with he|he|he
  · exact ((M.order hi hj he).ne eq.symm).elim
  · exact he
  exact ((M.order hj hi he).ne eq).elim

lemma gate (h : graphGate S i j v) : remGate (M.val i) (M.val j) (M.val v) := by
  obtain ⟨_,rfl,hw⟩ := h
  obtain ⟨hi,hj,_⟩ := M.rooted.split hw
  refine ⟨M.pos hj,?_⟩
  have ei := (node_gt_left i j).trans_le (M.rooted.top _ hw)
  have ej := (node_gt_right i j).trans_le (M.rooted.top _ hw)
  have lt := slot_lt hj ej
  rw [M.val_label ei.ne,M.val_label ej.ne,M.table.rem (Nat.zero_le _)
    (slot_lt hi (M.rooted.split hw).2.2) (by omega),designated M.rooted hw]
  by_cases h : node i j = d
  · simp [h]
  rw [ite_eq_right h,ite_eq_left (show slot S (node i j) ≤ slot S d + r by
    have := M.member hw h
    omega),M.val_label h]

lemma away {l : ℕ} (hl : slot S d ≤ l) (hu : l ≤ slot S d + r)
    (hi : i ∈ S) : M.val i ≠ M.E l := by
  by_cases e : i = d
  · rw [e,M.val_goal]
    have := M.table.large (Nat.zero_le _) hu
    omega
  rw [M.val_label e]
  exact (M.table.order (Nat.zero_le _) ((M.member hi e).trans_le hl) hu).ne'

lemma advance {l : ℕ} (h : slot S d ≤ l) (hl : l < slot S d + r) (hi : i < l) :
    M.E i % M.E l = M.E (l+1) := by
  rw [M.table.rem (Nat.zero_le _) hi hl.le,later i h,ite_eq_left (Nat.succ_le_of_lt hl)]

lemma end_chain : M.E 0 % M.E (slot S d+r) = 1 := by
  have := M.input_bound
  rw [M.table.rem (Nat.zero_le _) (by omega) le_rfl,later 0 (by omega)]
  simp

lemma stray (hi : i ∈ S) (hj : j ∈ S) (h : i < j) (e : j ≠ d)
    (off : node i j ∉ S) : M.val i % M.val j = M.E (slot S d) := by
  have ej := lt_of_le_of_ne (M.rooted.top j hj) e
  have lt := M.member hj e
  rw [M.val_label (h.trans ej).ne,M.val_label e,M.table.rem (Nat.zero_le _)
    (slot_lt hi h) (by omega),other hi hj ej off,ite_eq_left (Nat.le_add_right _ _)]

lemma forward {k : ℕ} {F : Finset ℕ} (h : Reach (graphGate S) {0,1} F k t d) :
    Reach remGate {M.E 0,M.E 1} (F.image M.val) k t 1 := by
  simpa only [image_insert,image_singleton,M.val_zero,M.val_one,M.val_goal] using
    (h.map M.val (op':=remGate) (fun e => M.gate e))

end Model

end ShortGCD.Hierarchy
