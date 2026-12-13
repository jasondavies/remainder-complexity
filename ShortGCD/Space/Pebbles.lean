module

public import ShortGCD.Search.Free

@[expose] public section

/-! # Live values in a remainder computation

A position records the distinct labels currently present. A move
may discard any labels, and may add at most one. Both operands
must be present just before a new non-input label is added. It is
permitted to overwrite an operand, reload the inputs and recompute
any earlier result. There is no time limit.
-/

namespace ShortGCD.Space

open Search Finset

variable {a b c d i j k m n r : ℕ} {A B P Q S : Finset ℕ} {u : ℕ → Finset ℕ}

structure Move (P Q : Finset ℕ) : Prop where
  one : ∀ {x y}, x ∈ Q → x ∉ P → y ∈ Q → y ∉ P → x = y
  parents : ∀ {x}, x ∈ Q → x ∉ P → 1 < x →
    ∃ a ∈ P, ∃ b ∈ P, x = node a b

lemma Move.split (e : Move P Q) (hx : node a b ∈ Q) (hn : node a b ∉ P) :
    a ∈ P ∧ b ∈ P := by
  obtain ⟨x,hx',y,hy,he⟩ := e.parents hx hn (node_gt_one ..)
  obtain ⟨rfl,rfl⟩ := node_eq.mp he
  exact ⟨hx',hy⟩

lemma Move.stay (P : Finset ℕ) : Move P P :=
  ⟨fun hx hn _ _ => (hn hx).elim,fun hx hn _ => (hn hx).elim⟩

def Path (u : ℕ → Finset ℕ) : Prop := ∀ i, Move (u i) (u (i+1))

/-- A finite sequence of positions, each containing at most `k` labels. -/
inductive Walk (k : ℕ) : Finset ℕ → Finset ℕ → Prop
  | refl (P : Finset ℕ) : P.card ≤ k → Walk k P P
  | step {P Q S : Finset ℕ} : P.card ≤ k → Move P Q → Walk k Q S → Walk k P S

lemma Walk.path (h : Walk k P Q) :
    ∃ u : ℕ → Finset ℕ, Path u ∧ (∀ t, (u t).card ≤ k) ∧ u 0 = P ∧ ∃ n, u n = Q := by
  induction h with
  | refl P hp => exact ⟨fun _ => P,fun _ => .stay _,fun _ => hp,rfl,0,rfl⟩
  | @step P Q S hp hm _ ih =>
    obtain ⟨u,hu,hk,he,n,hn⟩ := ih
    refine ⟨fun t => Nat.casesOn t P u,?_,?_,rfl,n+1,hn⟩
    · rintro (_|t)
      · change Move P (u 0)
        exact he.symm ▸ hm
      exact hu t
    rintro (_|t)
    · exact hp
    exact hk t

lemma Walk.trans (h : Walk k P Q) (e : Walk k Q S) : Walk k P S := by
  induction h with
  | refl => exact e
  | step hp hm _ ih => exact .step hp hm (ih e)

/-- If a compound is newly available across an interval, the
operands were simultaneously present somewhere in that interval. -/
lemma Path.both (hu : Path u) (hle : m ≤ n) (he : node a b ∉ u m)
    (hf : node a b ∈ u n) : ∃ t, m ≤ t ∧ t < n ∧ a ∈ u t ∧ b ∈ u t := by
  induction n with
  | zero => exact (he (by rwa [show m = 0 by omega])).elim
  | succ n ih =>
    have hmn : m ≤ n := by
      by_contra! hl
      exact he (by rwa [show m = n+1 by omega])
    by_cases hn : node a b ∈ u n
    · obtain ⟨t,ht,ht',hb⟩ := ih hmn hn
      exact ⟨t,ht,by omega,hb⟩
    exact ⟨n,hmn,by omega,(hu n).split hf hn⟩

/-- A space requirement measured only inside `A`. Starting with no
labels in `A`, reaching `d` entails an instant with `k` labels in `A`. -/
structure Needs (k : ℕ) (A : Finset ℕ) (d : ℕ) : Prop where
  mem : d ∈ A
  peak : ∀ {u : ℕ → Finset ℕ}, Path u → ∀ {m n}, m ≤ n →
    Disjoint (u m) A → d ∈ u n →
    ∃ t, m < t ∧ t ≤ n ∧ k ≤ (u t ∩ A).card

lemma Needs.one (d : ℕ) : Needs 1 {d} d := by
  refine ⟨by simp,?_⟩
  intro u _ m n hmn hm hn
  refine ⟨n,lt_of_le_of_ne hmn ?_,le_rfl,card_pos.mpr ⟨d,mem_inter.mpr ⟨hn,by simp⟩⟩⟩
  rintro rfl
  exact disjoint_left.mp hm hn (mem_singleton_self _)

lemma last_empty (hle : m ≤ n) (he : Disjoint (u m) A) :
    ∃ t, m ≤ t ∧ t ≤ n ∧ Disjoint (u t) A ∧
      ∀ j, t < j → j ≤ n → (u j ∩ A).Nonempty := by
  let I := (Icc m n).filter (fun t => Disjoint (u t) A)
  have hI : I.Nonempty := ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hle⟩,he⟩⟩
  let t := I.max' hI
  obtain ⟨hi,ht⟩ := mem_filter.mp (max'_mem I hI)
  obtain ⟨hm,hn⟩ := mem_Icc.mp hi
  refine ⟨t,hm,hn,ht,?_⟩
  intro j hj hj'
  by_contra hemp
  have hd : Disjoint (u j) A := disjoint_left.mpr fun x hx ha =>
    hemp ⟨x,mem_inter.mpr ⟨hx,ha⟩⟩
  have he' : j ∈ I := mem_filter.mpr ⟨mem_Icc.mpr ⟨hm.trans hj.le,hj'⟩,hd⟩
  exact hj.not_ge (le_max' _ _ he')

lemma two_counts (hA : A ⊆ S) (hB : B ⊆ S) (hd : Disjoint A B) (P : Finset ℕ) :
    (P ∩ A).card + (P ∩ B).card ≤ (P ∩ S).card := by
  have he : Disjoint (P ∩ A) (P ∩ B) := hd.mono inter_subset_right inter_subset_right
  rw [← card_union_of_disjoint he]
  exact card_le_card (union_subset (inter_subset_inter (Subset.refl _) hA)
    (inter_subset_inter (Subset.refl _) hB))

/-- At the later of the two last empty positions, one subtree must be
built from scratch. During that computation the other must remain
represented. -/
lemma together (ha : Needs k A a) (hb : Needs k B b)
    (hA : A ⊆ S) (hB : B ⊆ S) (hd : Disjoint A B)
    (hu : Path u) (hle : m ≤ n) (he : Disjoint (u m) S)
    (ea : a ∈ u n) (eb : b ∈ u n) :
    ∃ t, m < t ∧ t ≤ n ∧ k+1 ≤ (u t ∩ S).card := by
  obtain ⟨i,hi,hi',ei,si⟩ := last_empty hle (he.mono_right hA)
  obtain ⟨j,hj,hj',ej,sj⟩ := last_empty hle (he.mono_right hB)
  rcases le_total i j with hij|hji
  · obtain ⟨t,ht,ht',hc⟩ := hb.peak hu hj' ej eb
    have := two_counts hA hB hd (u t)
    have := card_pos.mpr (si t (hij.trans_lt ht) ht')
    exact ⟨t,hj.trans_lt ht,ht',by omega⟩
  obtain ⟨t,ht,ht',hc⟩ := ha.peak hu hi' ei ea
  have := two_counts hA hB hd (u t)
  have := card_pos.mpr (sj t (hji.trans_lt ht) ht')
  exact ⟨t,hi.trans_lt ht,ht',by omega⟩

lemma Needs.join (ha : Needs k A a) (hb : Needs k B b) (hd : Disjoint A B) :
    Needs (k+1) (insert (node a b) (A ∪ B)) (node a b) := by
  refine ⟨mem_insert_self ..,?_⟩
  intro u hu m n hmn he hf
  have hn : node a b ∉ u m := fun e => disjoint_left.mp he e (mem_insert_self ..)
  obtain ⟨t,ht,ht',ea,eb⟩ := hu.both hmn hn hf
  obtain ⟨s,hs,hs',hc⟩ := together ha hb (subset_union_left.trans (subset_insert ..))
    (subset_union_right.trans (subset_insert ..)) hd hu ht he ea eb
  exact ⟨s,hs,hs'.trans ht'.le,hc⟩

theorem Needs.lower (h : Needs k A d) (hw : Walk r P Q)
    (hp : Disjoint P A) (hd : d ∈ Q) : k ≤ r := by
  obtain ⟨u,hu,hr,rfl,n,rfl⟩ := hw.path
  obtain ⟨t,_,_,ht⟩ := h.peak hu (Nat.zero_le _) hp hd
  exact ht.trans ((card_le_card inter_subset_left).trans (hr t))

end ShortGCD.Space
