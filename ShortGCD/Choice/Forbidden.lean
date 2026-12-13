module

public import ShortGCD.Choice.Scan

@[expose] public section

/-! # A forbidden contiguous block

A word of the form `u v^n z` cannot contain equally long runs of
zeros then ones if both runs are longer than `|u|+|v|+|z|`. Two
positions a period apart, on opposite sides of the change of bit,
would then be inside the periodic part.
-/

namespace ShortGCD.Choice

open List Function

def border (n : ℕ) : Word := replicate n false ++ replicate n true

namespace Pattern

variable (p : Pattern)

def core (n : ℕ) : Word := (fun w => p.middle ++ w)^[n] []

lemma commute (n : ℕ) : p.core n ++ p.middle = p.middle ++ p.core n := by
  induction n with
  | zero => simp [core]
  | succ n ih =>
    have h : p.core (n+1) = p.middle ++ p.core n := iterate_succ_apply' _ _ _
    rw [h,append_assoc,ih]

lemma expand (n : ℕ) : p.word n = p.left ++ (p.core n ++ p.right) := by
  rw [word]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : p.core (n+1) = p.middle ++ p.core n := iterate_succ_apply' _ _ _
    rw [p.next,ih,h,append_assoc]

lemma same_bit (n i : ℕ) (hl : p.left.length ≤ i)
    (hr : i+p.middle.length+p.right.length < (p.word n).length) :
    (p.word n)[i+p.middle.length]? = (p.word n)[i]? := by
  rw [p.expand] at hr ⊢
  simp only [length_append] at hr
  have hm : i - p.left.length + p.middle.length < (p.core n).length := by omega
  rw [getElem?_append_right (by omega : p.left.length ≤ i+p.middle.length),
      getElem?_append_right hl,show i+p.middle.length-p.left.length =
        i-p.left.length+p.middle.length by omega,
      getElem?_append_left hm,getElem?_append_left (show i-p.left.length < (p.core n).length by omega),
      ← getElem?_append_left (l₂ := p.middle) hm,p.commute,
      getElem?_append_right (by omega : p.middle.length ≤ i-p.left.length+p.middle.length),
      Nat.add_sub_cancel]

def bound := p.left.length + p.middle.length + p.right.length

lemma short (n m : ℕ) (x y : Word) (he : p.word n = x ++ border m ++ y) :
    m ≤ p.bound := by
  by_contra! hm
  unfold bound at hm
  have hw := congrArg List.length he
  rw [p.length] at hw
  simp only [border,length_append,length_replicate] at hw
  have hv : 0 < p.middle.length := by
    by_contra! hv
    rw [Nat.eq_zero_of_le_zero hv,zero_mul] at hw
    omega
  let i := x.length + m - p.middle.length
  have hi : i + p.middle.length = x.length + m := by unfold i; omega
  have hr : i + p.middle.length + p.right.length < (p.word n).length := by rw [p.length]; omega
  have hl : x.length ≤ i := by omega
  have hb := p.same_bit n i (by omega) hr
  rw [he,hi,border,append_assoc,append_assoc,
    getElem?_append_right (Nat.le_add_right x.length m),
    getElem?_append_right hl,Nat.add_sub_cancel_left] at hb
  have hu : (replicate m false).length ≤ m := by simp
  have ht : i-x.length < (replicate m false).length := by rw [length_replicate]; omega
  rw [getElem?_append_right hu,getElem?_append_left ht,length_replicate,Nat.sub_self] at hb
  simp [show 0 < m by omega,show i-x.length < m by omega] at hb

end Pattern

/-- A single missing block length works for all words in any covered language. -/
theorem Covered.excludes {S : Set Word} (h : Covered S) :
    ∃ B, ∀ m : ℕ, B < m → ∀ x y, x ++ border m ++ y ∉ S := by
  obtain ⟨P,hp⟩ := h
  refine ⟨P.sup Pattern.bound,fun m hm x y h => ?_⟩
  obtain ⟨q,hq,n,hn⟩ := hp _ h
  exact hm.not_ge ((q.short n m x y hn).trans (Finset.le_sup hq))

/-- For every proposed search routine and each sufficiently large `m`,
no address containing `m` zeros then `m` ones can be solved for both marks. -/
theorem forbidden {α ι : Type} [Finite α] [Fintype ι] [DecidableEq ι]
    (p : Program α ι) (a : α) (i : ι) (aux : ι → Bool) :
    ∃ B, ∀ m : ℕ, B < m → ∀ x y, x ++ border m ++ y ∉ success p a i aux :=
  (cover p a i aux).excludes

theorem border_impossible (stack : Bool) : ¬Searchable (Set.range border) stack := by
  intro h
  obtain ⟨P,hp⟩ := h.necessary
  let m := P.sup Pattern.bound + 1
  obtain ⟨p,he,n,hn⟩ := hp (border m) (Set.mem_range_self _)
  have h' := p.short n m [] [] (by simpa using hn)
  exact Nat.not_succ_le_self _ (h'.trans (Finset.le_sup he))

end ShortGCD.Choice
