module

public import ShortGCD.Hierarchy.Forest

@[expose] public section

/-! # Exact number of distinct operations in a tree of blocks -/

namespace ShortGCD.Hierarchy

open Search Space Finset

variable {i j h t x d : ℕ} {S : Finset ℕ}

lemma chain_mem (a : 6*i ≤ t) (b : t < 6*(i+2^h)) : chain t ∈ forest h i := by
  induction h generalizing i with
  | zero =>
    rw [forest,block,mem_insert,mem_union]
    right
    rw [pow_zero] at b
    by_cases ht : t < 6*i+3
    · exact .inl (mem_triple.mpr ⟨t,a,ht,rfl⟩)
    exact .inr (mem_triple.mpr ⟨t,by omega,by omega,rfl⟩)
  | succ h ih =>
    rw [forest,mem_insert,mem_union]
    rw [pow_succ] at b
    right
    rcases lt_or_ge t (6*(i+2^h)) with ht|ht
    · exact .inl (ih a ht)
    exact .inr (ih ht (by omega))

lemma branch_known (hx : x ∈ forest h i) :
    (∃ j, 6*i ≤ j ∧ j < 6*(i+2^h) ∧ x = chain j) ∨
      (∃ a ∈ forest h i, ∃ b ∈ forest h i, a < b ∧ x = node a b) := by
  induction h generalizing i with
  | zero =>
    have he := hx
    rw [forest,block,mem_insert,mem_union] at he
    rcases he with rfl|he|he
    · exact .inr ⟨chain (6*i+2),chain_mem (by omega) (by rw [pow_zero]; omega),
        chain (6*i+5),chain_mem (by omega) (by rw [pow_zero]; omega),chain_strict (by omega),rfl⟩
    · obtain ⟨t,ht,hu,rfl⟩ := mem_triple.mp he
      exact .inl ⟨t,ht,by rw [pow_zero]; omega,rfl⟩
    obtain ⟨t,ht,hu,rfl⟩ := mem_triple.mp he
    exact .inl ⟨t,by omega,by rw [pow_zero]; omega,rfl⟩
  | succ h ih =>
    rw [forest,mem_insert,mem_union] at hx
    have hl : forest h i ⊆ forest (h+1) i :=
      subset_union_left.trans (subset_insert ..)
    have hr : forest h (i+2^h) ⊆ forest (h+1) i :=
      subset_union_right.trans (subset_insert ..)
    rw [pow_succ]
    rcases hx with rfl|hx|hx
    · exact .inr ⟨_,hl (tip_mem ..),_,hr (tip_mem ..),next_tip ..,rfl⟩
    · rcases ih hx with ⟨j,hj,hj',eq⟩|⟨a,ha,b,hb,hab,eq⟩
      · exact .inl ⟨j,hj,by omega,eq⟩
      exact .inr ⟨a,hl ha,b,hl hb,hab,eq⟩
    rcases ih hx with ⟨j,hj,hj',eq⟩|⟨a,ha,b,hb,hab,eq⟩
    · exact .inl ⟨j,by omega,by omega,eq⟩
    exact .inr ⟨a,hr ha,b,hr hb,hab,eq⟩

lemma forest_closed (h : ℕ) : Closed (forest h 0) := by
  have hp : 0 < 2^h := by positivity
  refine ⟨chain_mem (t:=0) (by omega) (by omega),chain_mem (t:=1) (by omega) (by omega),?_⟩
  intro x hx hx'
  rcases branch_known hx with ⟨t,_,ht,rfl⟩|he
  · match t with
    | 0 => exact (show ¬1 < 0 by decide) hx' |>.elim
    | 1 => exact (lt_irrefl _ hx').elim
    | t+2 =>
      exact ⟨_,chain_mem (t:=t) (by omega) (by omega),
        _,chain_mem (t:=t+1) (by omega) (by omega),chain_lt _,chain_next _⟩
  exact he

lemma chain_before (hc : Closed S) (he : chain t ∈ S) (hj : j ≤ t) : chain j ∈ S := by
  induction t, hj using Nat.le_induction with
  | base => exact he
  | succ t h ih =>
    apply ih
    match t with
    | 0 => exact hc.left
    | t+1 =>
      rw [chain_next] at he
      exact (hc.split he).2.1

lemma all_blocks (hc : Closed S) (he : tip h i ∈ S) : forest h i ⊆ S := by
  induction h generalizing i with
  | zero =>
    rw [tip,atom] at he
    have ht := (hc.split he).2.1
    rw [forest,block]
    refine insert_subset he (union_subset ?_ ?_)
    all_goals
      intro x hx
      obtain ⟨t,_,ht',rfl⟩ := mem_triple.mp hx
      exact chain_before hc ht (by omega)
  | succ h ih =>
    rw [forest]
    refine insert_subset he (union_subset ?_ ?_)
    · rw [tip] at he
      exact ih (hc.split he).1
    rw [tip] at he
    exact ih (hc.split he).2.1

theorem cone (h : ℕ) : Cone (tip h 0) (forest h 0) :=
  ⟨forest_closed h,tip_mem ..,fun _ hx => greatest hx,fun _ hc he => all_blocks hc he⟩

/-- One operation per non-input subterm. -/
def work (h : ℕ) := 8*2^h-3

@[simp] lemma work_zero : work 0 = 5 := rfl

lemma work_succ (h : ℕ) : work (h+1) = 2*work h + 3 := by
  have : 0 < 2^h := by positivity
  rw [work,work,pow_succ]
  omega

lemma forest_size (h : ℕ) : (forest h 0).card-2 = work h := by
  have := card h 0
  unfold work
  omega

lemma tip_bound (h : ℕ) : tip h 0 ≤ cap (work h) := by
  rw [← forest_size]
  exact (forest_closed h).history.bound (tip_mem ..)

theorem exact (C : Chart (work h) (tip h 0) d) :
    G (C.val 0) (C.val 1) = work h := by
  rw [exact_cost C (tip_large ..) (cone h) (forest_size h).le,forest_size]

end ShortGCD.Hierarchy
