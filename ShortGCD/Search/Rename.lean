module

public import ShortGCD.Search.Count

@[expose] public section

/-! # What a computation sees before testing the exceptional code

Relabel one chart by another. All zero tests, one tests and comparisons
are preserved on available values. A remainder also agrees unless it
is the single strict call at the exceptional code.
-/

namespace ShortGCD.Search.Chart
open Finset

variable {T d e g n i x y : ℕ} {S : Finset ℕ} {C : Chart T e g} {D : Chart T d g}

noncomputable def rename (C : Chart T e g) (D : Chart T d g) (x : ℕ) :=
  if h : ∃ i ≤ cap T, x = C.val i then D.val h.choose else 0

@[simp] lemma rename_zero (C : Chart T e g) (D : Chart T d g) : C.rename D 0 = 0 := by
  have h : ¬∃ i ≤ cap T, 0 = C.val i := fun ⟨_,hi,e⟩ => (C.positive hi).ne e
  simp [rename,h]

lemma rename_code (C : Chart T e g) (D : Chart T d g) (hi : i ≤ cap T) :
    C.rename D (C.val i) = D.val i := by
  have h : ∃ j ≤ cap T, C.val i = C.val j := ⟨i,hi,rfl⟩
  rw [rename,dite_eq_left h,C.injective h.choose_spec.1 hi h.choose_spec.2.symm]

lemma Holds.transfer (D : Chart T d g) (h : C.Holds S x)
    (hs : History n S) (ht : n ≤ T) : D.Holds S (C.rename D x) := by
  rcases h with rfl|⟨i,hi,rfl⟩
  · exact .inl (rename_zero ..)
  exact .inr ⟨i,hi,C.rename_code D ((hs.mono ht).bound hi)⟩

lemma Holds.back (D : Chart T d g) (h : C.Holds S x)
    (hs : History n S) (ht : n ≤ T) : D.rename C (C.rename D x) = x := by
  rcases h with rfl|⟨i,hi,rfl⟩
  · simp
  have he := (hs.mono ht).bound hi
  rw [rename_code _ _ he,rename_code _ _ he]

lemma Holds.zero (D : Chart T d g) (h : C.Holds S x)
    (hs : History n S) (ht : n ≤ T) : C.rename D x = 0 ↔ x = 0 := by
  rcases h with rfl|⟨i,hi,rfl⟩
  · simp
  have he := (hs.mono ht).bound hi
  rw [rename_code _ _ he]
  simp [(D.positive he).ne',(C.positive he).ne']

lemma Holds.one (D : Chart T d g) (h : C.Holds S x)
    (hs : History n S) (ht : n ≤ T) : C.rename D x = 1 ↔ x = 1 := by
  rcases h with rfl|⟨i,hi,rfl⟩
  · simp
  have he := (hs.mono ht).bound hi
  rw [rename_code _ _ he]
  have := D.large he
  have := C.large he
  have := C.pos
  omega

lemma Holds.lt (D : Chart T d g) (hx : C.Holds S x) (hy : C.Holds S y)
    (hs : History n S) (ht : n ≤ T) : C.rename D x < C.rename D y ↔ x < y := by
  rcases hx with rfl|⟨i,hi,rfl⟩
  · rw [rename_zero,Nat.pos_iff_ne_zero,Nat.pos_iff_ne_zero,ne_eq,hy.zero D hs ht]
  rcases hy with rfl|⟨j,hj,rfl⟩
  · simp
  have ai := (hs.mono ht).bound hi
  have aj := (hs.mono ht).bound hj
  rw [rename_code _ _ ai,rename_code _ _ aj]
  rcases lt_trichotomy i j with h|rfl|h
  · simp [(D.order h aj).not_gt,(C.order h aj).not_gt]
  · simp
  · simp [D.order h ai,C.order h ai]

/-- On the chart without an exception the same step can be used
against every input still consistent with the enlarged history. -/
theorem extend {C : Chart T 0 g} (hs : History n S) (ht : n < T)
    (hx : C.Holds S x) (hy : C.Holds S y) :
    ∃ U, History (n+1) U ∧ S ⊆ U ∧ C.Holds U (x%y) ∧
      ∀ {d}, ∀ D : Chart T d g, d ∉ U →
        C.rename D (x%y) = C.rename D x % C.rename D y := by
  rcases hy with rfl|⟨j,hj,rfl⟩
  · exact ⟨S,hs.mono (Nat.le_succ _),subset_rfl,by simpa,by simp⟩
  rcases hx with rfl|⟨i,hi,rfl⟩
  · exact ⟨S,hs.mono (Nat.le_succ _),subset_rfl,.inl (by simp),by simp⟩
  have ai := (hs.mono ht.le).bound hi
  have aj := (hs.mono ht.le).bound hj
  rcases lt_trichotomy i j with hl|rfl|hl
  · have hu := hs.push hi hj hl
    have an := (hu.mono ht).bound (mem_insert_self ..)
    have hn : node i j ≠ 0 := by have := node_gt_one i j; omega
    rw [C.rem hl an,ite_eq_right hn]
    refine ⟨_,hu,subset_insert ..,.inr ⟨_,mem_insert_self ..,rfl⟩,?_⟩
    intro d D hd
    have hne : node i j ≠ d := fun he => hd (he ▸ mem_insert_self ..)
    rw [rename_code _ _ an,rename_code _ _ ai,rename_code _ _ aj,D.rem hl an,ite_eq_right hne]
  · exact ⟨S,hs.mono (Nat.le_succ _),subset_rfl,.inl (by simp),by simp⟩
  · rw [Nat.mod_eq_of_lt (C.order hl ai)]
    refine ⟨S,hs.mono (Nat.le_succ _),subset_rfl,.inr ⟨i,hi,rfl⟩,?_⟩
    intro d D _
    rw [rename_code _ _ ai,rename_code _ _ aj,Nat.mod_eq_of_lt (D.order hl ai)]

end ShortGCD.Search.Chart
