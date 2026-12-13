module

public import ShortGCD.Search.Tags

@[expose] public section

/-! # Relabeling all terms carrying an untested answer

Before the tag of an exceptional code has appeared as a divisor,
replace every value with that tag by the gcd. Using one of them
as a dividend gives the gcd again. Every test for zero is preserved.
-/

namespace ShortGCD.Search.Chart
open Finset

variable {h i j d n T g x y : ℕ} {S L : Finset ℕ}
variable {C : Chart T 0 g} {D : Chart T d g}

noncomputable def image (D : Chart T d g) (h i : ℕ) : ℕ :=
  if tag h i = d then g else D.val i

noncomputable def shift (C : Chart T 0 g) (D : Chart T d g) (h x : ℕ) :=
  if he : ∃ i ≤ cap T, x = C.val i then D.image h he.choose else 0

@[simp] lemma shift_zero (C : Chart T 0 g) (D : Chart T d g) (h : ℕ) :
    C.shift D h 0 = 0 := by
  have he : ¬∃ i ≤ cap T, 0 = C.val i := fun ⟨_,hi,e⟩ => (C.positive hi).ne e
  simp [shift,he]

lemma shift_code (C : Chart T 0 g) (D : Chart T d g) (h) (hi : i ≤ cap T) :
    C.shift D h (C.val i) = D.image h i := by
  have he : ∃ j ≤ cap T, C.val i = C.val j := ⟨i,hi,rfl⟩
  rw [shift,dite_eq_left he,C.injective he.choose_spec.1 hi he.choose_spec.2.symm]

lemma shift_left (C : Chart T 0 g) (D : Chart T d g) (hd : d ∈ level h) (hh : 0 < h) :
    C.shift D h (C.val 0) = D.val 0 := by
  have := level_gt hd hh
  rw [shift_code _ _ _ (Nat.zero_le _),image,tag_left,ite_eq_right (by omega)]

lemma shift_right (C : Chart T 0 g) (D : Chart T d g) (hd : d ∈ level h) (hh : 0 < h) :
    C.shift D h (C.val 1) = D.val 1 := by
  have := level_gt hd hh
  rw [shift_code _ _ _ (cap_ge _),image,tag_right hh,ite_eq_right (by omega)]

lemma Holds.shift_zero_iff (D : Chart T d g) (h : ℕ) (hx : C.Holds S x)
    (hs : History n S) (ht : n ≤ T) : C.shift D h x = 0 ↔ x = 0 := by
  rcases hx with rfl|⟨i,hi,rfl⟩
  · simp
  have hb := (hs.mono ht).bound hi
  rw [shift_code _ _ _ hb,image]
  split <;> simp [(C.positive hb).ne',(D.positive hb).ne',D.pos.ne']

lemma image_lt (D : Chart T d g) (h : ℕ) (hl : j < i) (hi : i ≤ cap T) :
    D.image h i < D.val j := by
  rw [image]
  split
  · exact D.large (hl.le.trans hi)
  exact D.order hl hi

lemma image_mod (D : Chart T d g) (hd : d ∈ level h) (hl : i < j)
    (he : node i j ≤ cap T) (hj : tag h j ≠ d) :
    D.image h (node i j) = D.image h i % D.image h j := by
  rw [image,tag_node,image,image,ite_eq_right hj]
  by_cases hs : node i j ∈ level h
  · have hn : tag h i ≠ d := fun e => (tags_small (level_subset _ hs)).1 (e ▸ hd)
    rw [ite_eq_left hs,ite_eq_right hn,D.rem hl he]
  rw [ite_eq_right hs]
  split
  · exact (Nat.mod_eq_of_lt (D.large ((node_gt_right ..).le.trans he))).symm
  · have hn : node i j ≠ d := fun e => hs (e ▸ hd)
    rw [D.rem hl he,ite_eq_right hn]

theorem probe (hs : Record h n S L) (ht : n < T)
    (hx : C.Holds S x) (hy : C.Holds S y) (hp : 0 < y) :
    ∃ U L', Record h (n+1) U L' ∧ S ⊆ U ∧ L ⊆ L' ∧ C.Holds U (x%y) ∧
      ∀ d ∈ level h, ∀ D : Chart T d g, d ∉ L' →
        C.shift D h (x%y) = C.shift D h x % C.shift D h y := by
  rcases hy with rfl|⟨j,hj,rfl⟩
  · omega
  have idle := hs.spend hj (hs.toHistory.mono (Nat.le_succ _)) subset_rfl (.inl rfl)
  rcases hx with rfl|⟨i,hi,rfl⟩
  · obtain ⟨L',hl,he,_⟩ := idle
    exact ⟨S,L',hl,subset_rfl,he,.inl (by simp),by simp⟩
  have ai := (hs.toHistory.mono ht.le).bound hi
  have aj := (hs.toHistory.mono ht.le).bound hj
  rcases lt_trichotomy i j with hl|rfl|hl
  · obtain ⟨L',hr,he,hm⟩ := hs.strict hi hj hl
    have an := (hr.toHistory.mono ht).bound (mem_insert_self ..)
    have hn : node i j ≠ 0 := by have := node_gt_one i j; omega
    rw [C.rem hl an,ite_eq_right hn]
    refine ⟨_,_,hr,subset_insert ..,he,.inr ⟨_,mem_insert_self ..,rfl⟩,?_⟩
    intro d hd D nd
    rw [shift_code _ _ _ an,shift_code _ _ _ ai,shift_code _ _ _ aj]
    exact D.image_mod hd hl an (hm d hd nd)
  · obtain ⟨L',hr,he,_⟩ := idle
    exact ⟨S,L',hr,subset_rfl,he,.inl (by simp),by simp⟩
  · obtain ⟨L',hr,he,hm⟩ := idle
    rw [Nat.mod_eq_of_lt (C.order hl ai)]
    refine ⟨_,_,hr,subset_rfl,he,.inr ⟨i,hi,rfl⟩,?_⟩
    intro d hd D nd
    rw [shift_code _ _ _ ai,shift_code _ _ _ aj]
    have hden : D.image h j = D.val j := ite_eq_right (hm d hd nd)
    rw [hden,Nat.mod_eq_of_lt (D.image_lt h hl ai)]

end ShortGCD.Search.Chart
