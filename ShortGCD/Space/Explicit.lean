module

public import ShortGCD.Space.Agreement

@[expose] public section

/-! # Explicit terms with parameters, order and partial remainder

We use a single comparison `x ≤ y`. Booleans can be represented
by 0 and 1 in the pointed structure. Equality to any constant,
equality of two terms, strict order and nested conditionals
are available. The language includes every numerical literal up
to `B+1`. A zero divisor has no result.
-/

namespace ShortGCD.Space
open Finset

variable {B k a b c d m n u v x y : ℕ} {P Q : Finset ℕ}

inductive Term (B n : ℕ) where
  | var : Fin n → Term B n
  | lit : Fin (B+2) → Term B n
  | rem : Term B n → Term B n → Term B n
  | branch : Term B n → Term B n → Term B n → Term B n → Term B n

def Term.size : Term B n → ℕ
  | .var _ | .lit _ => 1
  | .rem s t => s.size + t.size + 1
  | .branch s t l r => s.size + t.size + l.size + r.size + 1

/-- Successful evaluation of an explicit term. -/
inductive Read (r : Fin n → ℕ) : Term B n → ℕ → Prop
  | var (i : Fin n) : Read r (.var i) (r i)
  | lit (i : Fin (B+2)) : Read r (.lit i) i.val
  | rem {s t : Term B n} {x y : ℕ} : Read r s x → Read r t y → 0 < y →
    Read r (.rem s t) (x%y)
  | yes {s t l p : Term B n} {x y v : ℕ} : Read r s x → Read r t y → x ≤ y →
    Read r l v → Read r (.branch s t l p) v
  | no {s t l p : Term B n} {x y v : ℕ} : Read r s x → Read r t y → y < x →
    Read r p v → Read r (.branch s t l p) v

/-- Values appearing in a tuple. -/
def slots (r : Fin n → ℕ) := univ.image r

theorem mem_slots (r : Fin n → ℕ) (i : Fin n) : r i ∈ slots r :=
  mem_image_of_mem r (mem_univ _)

theorem card_slots (r : Fin n → ℕ) : (slots r).card ≤ n := by
  simpa [slots] using (card_image_le (s := univ) (f := r))

theorem slots_pair (a b : ℕ) : slots ![a,b] = {a,b} := by
  ext x
  simp [slots,Fin.exists_fin_two,eq_comm]

namespace Agreement

variable (R : Agreement B k a b c d)
variable {r q : Fin n → ℕ} {e : Term B n}

/-- Keep the old values until the result has been obtained. The
test of a branch discards its temporaries before either arm. -/
lemma read (h : Read r e x) (hr : ∀ i, R.rel (r i) (q i))
    (hp : Live B k a b P) (hs : slots r ⊆ P) (hk : P.card + e.size ≤ k) :
    Live B k a b (insert x P) ∧ ∃ u, Read q e u ∧ R.rel x u := by
  induction h generalizing P with
  | var i =>
    rw [insert_eq_of_mem (hs (mem_slots r i))]
    exact ⟨hp,_,.var i,hr i⟩
  | lit i =>
    have hi : i.val ≤ B+1 := Nat.le_of_lt_succ i.isLt
    exact ⟨hp.add (.small hi) hk,_,.lit i,R.small hi⟩
  | @rem s t x y hx hy hy' ihx ihy =>
    rw [Term.size] at hk
    obtain ⟨hp',u,hu,hrx⟩ := ihx hp hs (by omega)
    have hi := card_insert_le x P
    obtain ⟨hp'',v,hv,hry⟩ := ihy hp' (hs.trans (subset_insert ..)) (by omega)
    have hm : x ∈ insert y (insert x P) := mem_insert_of_mem (mem_insert_self x P)
    have hn := mem_insert_self y (insert x P)
    refine ⟨hp''.step (.mod hm hn) (insert_subset_insert _ ?_) ?_,
      _,.rem hu hv ((R.pos hry).mp hy'),R.rem hp'' hm hn hrx hry⟩
    · exact (subset_insert ..).trans (subset_insert ..)
    exact (card_insert_le ..).trans (by omega)
  | yes _ _ he _ ihx ihy ih =>
    rw [Term.size] at hk
    obtain ⟨_,_,hu,hrx⟩ := ihx hp hs (by omega)
    obtain ⟨_,_,hv,hry⟩ := ihy hp hs (by omega)
    obtain ⟨hp',_,hz,hrz⟩ := ih hp hs (by omega)
    exact ⟨hp',_,.yes hu hv ((R.le hrx hry).mp he) hz,hrz⟩
  | no _ _ he _ ihx ihy ih =>
    rw [Term.size] at hk
    obtain ⟨_,_,hu,hrx⟩ := ihx hp hs (by omega)
    obtain ⟨_,_,hv,hry⟩ := ihy hp hs (by omega)
    obtain ⟨hp',_,hz,hrz⟩ := ih hp hs (by omega)
    exact ⟨hp',_,.no hu hv (lt_of_not_ge (fun h => he.not_ge ((R.le hrx hry).mpr h))) hz,hrz⟩

def width (es : Fin m → Term B n) := univ.sup (fun i => (es i).size)

/-- Explicit tuple evaluation keeps all the original arguments until
the entire new tuple has been assembled. -/
lemma tuple {es : Fin m → Term B n} {xs : Fin m → ℕ}
    (h : ∀ i, Read r (es i) (xs i)) (hr : ∀ i, R.rel (r i) (q i))
    (hp : Live B k a b (slots r)) (hk : n + m + width es ≤ k) :
    Live B k a b (slots xs) ∧
      ∃ ys : Fin m → ℕ, (∀ i, Read q (es i) (ys i)) ∧ ∀ i, R.rel (xs i) (ys i) := by
  have he (i : Fin m) : (es i).size ≤ width es :=
    le_sup (f := fun j => (es j).size) (mem_univ i)
  have hn := card_slots r
  constructor
  · have aux (I : Finset (Fin m)) : Live B k a b (I.image xs ∪ slots r) := by
      induction I using Finset.induction_on with
      | empty => simpa using hp
      | @insert i I _ ih =>
        rw [image_insert,insert_union]
        have ht := card_union_le (I.image xs) (slots r)
        have hm : (I.image xs).card ≤ m :=
          card_image_le.trans (by simpa using (card_le_univ I))
        exact (R.read (h i) hr ih subset_union_right (by have := he i; omega)).1
    exact (aux univ).thin subset_union_left
  have ha (i : Fin m) := (R.read (h i) hr hp (Subset.refl _) (by have := he i; omega)).2
  choose ys hy hy' using ha
  exact ⟨ys,hy,hy'⟩

end Agreement

end ShortGCD.Space
