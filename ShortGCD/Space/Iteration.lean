module

public import ShortGCD.Space.Explicit

@[expose] public section

/-! # Tail recursion as iteration of explicit terms

This is the form of Moschovakis (2B-8) and (2B-9). All four
components can be arbitrary nested explicit expressions. The
test is represented by its characteristic value, nonzero for
true. Only a finite sequence ending in an output has a value.
-/

namespace ShortGCD.Space
open Finset

variable {B k n a b c d x y z : ℕ}

lemma Read.unique {r : Fin n → ℕ} {e : Term B n}
    (h : Read r e x) (h' : Read r e y) : x = y := by
  induction h generalizing y with
  | var => cases h'; rfl
  | lit => cases h'; rfl
  | rem _ _ _ ih ih' =>
    cases h' with
    | rem h₁ h₂ _ => rw [ih h₁,ih' h₂]
  | yes _ _ he _ ih ih' ih'' =>
    cases h' with
    | yes _ _ _ h => exact ih'' h
    | no h₁ h₂ hl _ => rw [ih h₁,ih' h₂] at he; omega
  | no _ _ he _ ih ih' ih'' =>
    cases h' with
    | yes h₁ h₂ hl _ => rw [ih h₁,ih' h₂] at he; omega
    | no _ _ _ h => exact ih'' h

structure Iteration (B n : ℕ) where
  input : Fin n → Term B 2
  test : Term B n
  step : Fin n → Term B n
  output : Term B n

namespace Iteration

variable (p : Iteration B n)

inductive Run : (Fin n → ℕ) → ℕ → Prop
  | halt {r : Fin n → ℕ} {x t : ℕ} :
    Read r p.test t → 0 < t → Read r p.output x → Run r x
  | next {r s : Fin n → ℕ} {x : ℕ} :
    Read r p.test 0 → (∀ i, Read r (p.step i) (s i)) → Run s x → Run r x

def Returns (a b x : ℕ) : Prop :=
  ∃ r : Fin n → ℕ, (∀ i, Read ![a,b] (p.input i) (r i)) ∧ p.Run r x

variable {p} {r q : Fin n → ℕ}

lemma Run.unique (h : p.Run r x) (h' : p.Run r y) : x = y := by
  induction h with
  | halt ht ht' he =>
    cases h' with
    | halt _ _ he' => exact he.unique he'
    | next ht'' => exact (ht'.ne (ht''.unique ht)).elim
  | @next r s x ht hs _ ih =>
    cases h' with
    | halt ht' hv => exact (hv.ne (ht.unique ht')).elim
    | @next _ t _ _ hs' hr =>
      have he : s = t := funext fun i => (hs i).unique (hs' i)
      exact ih (he.symm ▸ hr)

theorem Returns.unique (h : p.Returns a b x) (h' : p.Returns a b y) : x = y := by
  obtain ⟨r,hr,hx⟩ := h
  obtain ⟨s,hs,hy⟩ := h'
  have he : r = s := funext fun i => (hr i).unique (hs i)
  exact hx.unique (he.symm ▸ hy)

variable (p)

/-- A uniform upper bound on the number of simultaneously live values. -/
def width := 2 + n + n + Agreement.width p.input + p.test.size +
  Agreement.width p.step + p.output.size

theorem two : 2 ≤ p.width := by unfold width; omega

variable {p} (R : Agreement B k a b c d)

theorem Run.transport (h : p.Run r x) (hk : p.width ≤ k)
    (hl : Live B k a b (slots r)) (hr : ∀ i, R.rel (r i) (q i)) :
    Live B k a b {x} ∧ ∃ y, p.Run q y ∧ R.rel x y := by
  unfold width at hk
  induction h generalizing q with
  | @halt r x t ht ht' he =>
    have := card_slots r
    obtain ⟨_,_,hv,hv'⟩ := R.read ht hr hl (Subset.refl _) (by omega)
    obtain ⟨hl',_,hy,hy'⟩ := R.read he hr hl (Subset.refl _) (by omega)
    exact ⟨hl'.thin (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)),
      _,.halt hv ((R.pos hv').mp ht') hy,hy'⟩
  | @next r s x ht hs _ ih =>
    have := card_slots r
    obtain ⟨_,v,hv,hv'⟩ := R.read ht hr hl (Subset.refl _) (by omega)
    obtain rfl : v = 0 := (R.zero hv').mp rfl
    obtain ⟨hl',_,ht',hr'⟩ := R.tuple hs hr hl (by omega)
    obtain ⟨he,_,hy,hy'⟩ := ih hl' hr'
    exact ⟨he,_,.next hv ht' hy,hy'⟩

theorem Returns.transport (h : p.Returns a b x) (hk : p.width ≤ k) :
    Live B k a b {x} ∧ ∃ y, p.Returns c d y ∧ R.rel x y := by
  obtain ⟨r,hr,hx⟩ := h
  have hp : Live B k a b (slots ![a,b]) := by
    rw [slots_pair]
    exact Live.inputs _ _ _ (p.two.trans hk)
  have ht (i : Fin 2) : R.rel (![a,b] i) (![c,d] i) := by
    fin_cases i
    · exact R.first
    exact R.second
  obtain ⟨hl,_,hs,hr'⟩ := R.tuple hr ht hp (by unfold width at hk; omega)
  obtain ⟨he,_,hy,hy'⟩ := hx.transport R hk hl hr'
  exact ⟨he,_,⟨_,hs,hy⟩,hy'⟩

end Iteration

def Tail (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ B n, ∃ p : Iteration B n, ∀ a b, p.Returns a b (f a b)

end ShortGCD.Space
