module

public import ShortGCD.Search.Count

@[expose] public section

/-! # Dense indices for a finite term graph

Number nonterminal nodes consecutively in increasing code order.
The greatest code represents the goal. Later indices will carry
a long chain of values outside the graph.
-/

namespace ShortGCD.Hierarchy

open Finset Search

variable {S : Finset ℕ} {d i j x y n : ℕ}

def slot (S : Finset ℕ) (i : ℕ) := (S.filter (· < i)).card

noncomputable def label (S : Finset ℕ) := Function.invFunOn (slot S) (S : Set ℕ)

lemma slot_lt (hi : i ∈ S) (h : i < j) : slot S i < slot S j := by
  apply card_lt_card
  refine ⟨fun x hx => ?_,fun e => ?_⟩
  · obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,hx'.trans h⟩
  · exact lt_irrefl i (mem_filter.mp (e (mem_filter.mpr ⟨hi,h⟩))).2

lemma slot_inj (S : Finset ℕ) : Set.InjOn (slot S) (S : Set ℕ) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact ((slot_lt hi h).ne he).elim
  · exact h
  exact ((slot_lt hj h).ne he.symm).elim

lemma label_slot (h : i ∈ S) : label S (slot S i) = i :=
  (slot_inj S).leftInvOn_invFunOn h

@[simp] lemma slot_zero (S : Finset ℕ) : slot S 0 = 0 := by simp [slot]

lemma slot_one (h : 0 ∈ S) : slot S 1 = 1 := by
  apply card_eq_one.mpr
  refine ⟨0,?_⟩
  ext i
  simp only [mem_filter,mem_singleton]
  exact ⟨fun e => by omega,by rintro rfl; exact ⟨h,by decide⟩⟩

lemma slot_top (h : Cone d S) : slot S d = S.card-1 := by
  have e : S.filter (· < d) = S.erase d := by
    ext i
    simp only [mem_filter,mem_erase]
    constructor
    · exact fun e => ⟨e.2.ne,e.1⟩
    exact fun e => ⟨e.2,lt_of_le_of_ne (h.top i e.2) e.1⟩
  rw [slot,e,card_erase_of_mem h.root]

lemma slot_before (h : Cone d S) (hi : i ∈ S) (hne : i ≠ d) :
    slot S i < slot S d := slot_lt hi (lt_of_le_of_ne (h.top _ hi) hne)

lemma first_mem (h : Cone d S) (hd : 1 < d) : node 0 1 ∈ S := by
  let U := S.filter (1 < ·)
  have he : U.Nonempty := ⟨d,mem_filter.mpr ⟨h.root,hd⟩⟩
  let j := U.min' he
  obtain ⟨hj,hp⟩ : j ∈ S ∧ 1 < j := mem_filter.mp (min'_mem _ _)
  obtain ⟨a,ha,b,hb,hab,eq⟩ := h.parents hj hp
  have h1 : b ≤ 1 := by
    by_contra! e
    have hh : j ≤ b := min'_le U b (mem_filter.mpr ⟨hb,e⟩)
    rw [eq] at hh
    exact (node_gt_right _ _).not_ge hh
  rwa [eq,show a = 0 by omega,show b = 1 by omega] at hj

/-- A table with indices from zero through `N`. The end sentinel
`N+1` represents the unit. All undesignated pairs enter or advance
a single chain beginning at `slot S d`. -/
noncomputable def target (S : Finset ℕ) (d N i j : ℕ) : ℕ :=
  let w := node (label S i) (label S j)
  if j < slot S d ∧ w ∈ S ∧ j < slot S w then
    if w = d then N+1 else slot S w
  else max (slot S d) (j+1)

lemma target_strict (S : Finset ℕ) (d n i j : ℕ) (_ : i < j) (hj : j ≤ n) :
    j < target S d n i j := by
  unfold target
  dsimp only
  split_ifs <;> omega

lemma designated (h : Cone d S) (hw : node i j ∈ S) (n : ℕ) :
    target S d n (slot S i) (slot S j) =
      if node i j = d then n+1 else slot S (node i j) := by
  obtain ⟨hi,hj,_⟩ := h.split hw
  have e := node_gt_right i j
  have b : j < d := e.trans_le (h.top _ hw)
  simp only [target,label_slot hi,label_slot hj,ite_eq_left
    (show slot S j < slot S d ∧ node i j ∈ S ∧ slot S j < slot S (node i j) from
      ⟨slot_lt hj b, hw, slot_lt hj e⟩)]

lemma other (hi : i ∈ S) (hj : j ∈ S) (he : j < d) (hw : node i j ∉ S) :
    target S d n (slot S i) (slot S j) = slot S d := by
  have b := slot_lt hj he
  simp [target,label_slot hi,label_slot hj,hw,b]

lemma later (i : ℕ) (hj : slot S d ≤ j) :
    target S d n i j = j+1 := by
  simp [target,not_lt.mpr hj,max_eq_right (le_trans hj (Nat.le_succ _))]

end ShortGCD.Hierarchy
