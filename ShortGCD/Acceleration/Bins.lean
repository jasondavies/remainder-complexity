module

public import ShortGCD.Acceleration.Families

@[expose] public section

/-! # Selecting well separated values

Two kinds of bins are useful. Narrow bins give a multiplicative gap
between successive representatives. Squaring the endpoints instead
controls the quotients of any two values in the same bin.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset Deterministic.Initialization
open scoped Classical

variable {T : Finset ℕ} {b n t m u v x y z i j : ℕ}


theorem split {α : Type} {A : Finset α} (p : α → Prop) [DecidablePred p]
    (hc : #(A.filter p) + n ≤ #A) : n ≤ #(A.filter (fun a => ¬p a)) := by
  have := card_filter_add_card_filter_not (s := A) p
  omega

theorem dichotomy {α : Type} {A : Finset α} (p : α → Prop) [DecidablePred p]
    (hc : 2*n ≤ #A) :
    (n ≤ #(A.filter p)) ∨ (n ≤ #(A.filter (fun a => ¬p a))) := by
  have := card_filter_add_card_filter_not (s := A) p
  omega

/-- A one-sided greedy packing. -/
theorem pack (r : ℕ → ℕ) (hr : ∀ a ∈ T, a < r a)
    (hb : ∀ a ∈ T, #{x ∈ T | a ≤ x ∧ x < r a} ≤ b)
    (hc : b*n ≤ #T) (h : 0 < b) :
    ∃ A ⊆ T, n ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, x < y → r x ≤ y := by
  induction n generalizing T with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hc
    have ht : T.Nonempty := card_pos.mp (by omega)
    let a := T.min' ht
    have ha : a ∈ T := min'_mem ..
    let R := {x ∈ T | ¬(a ≤ x ∧ x < r a)}
    have hs : R ⊆ T := filter_subset ..
    have hl : ∀ x ∈ R, r a ≤ x := by
      intro x hx
      obtain ⟨hx',he⟩ := mem_filter.mp hx
      have : a ≤ x := min'_le _ x hx'
      omega
    have hn : b*n ≤ #R := split (fun x => a ≤ x ∧ x < r a) (by
      have := hb a ha
      omega)
    obtain ⟨A,hA,hc',hgap⟩ := ih (T := R) (fun x hx => hr x (hs hx)) (by
      intro x hx
      exact (card_le_card (filter_subset_filter _ hs)).trans (hb x (hs hx))) hn
    have := hr a ha
    have he : a ∉ A := fun he => by have := hl a (hA he); omega
    refine ⟨insert a A,insert_subset ha (hA.trans hs),by rw [card_insert_of_notMem he]; omega,?_⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hy with rfl|hy
    · have : x ∈ T := insert_subset ha (hA.trans hs) hx
      have := min'_le T x this
      omega
    rcases mem_insert.mp hx with rfl|hx
    · exact hl _ (hA hy)
    exact hgap _ hx _ hy hxy

theorem count_width (hx : 0 < x)
    (hl : ∀ y ∈ T, u ≤ y ∧ y < u+b*x)
    (hs : ∀ y ∈ T, ∀ z ∈ T, y < z → y+x ≤ z) : #T ≤ b := by
  let f := fun y => (y-u)/x
  have hh : ∀ y ∈ T, x*f y ≤ y-u ∧ y-u < x*f y + x := by
    intro y _
    exact ⟨Nat.mul_div_le ..,by simpa only [Nat.mul_succ] using Nat.lt_mul_div_succ (y-u) hx⟩
  have hi : Set.InjOn f ↑T := by
    intro y hy z hz he
    have h₁ := hl y hy
    have h₂ := hl z hz
    have h₃ := hh y hy
    rw [he] at h₃
    have h₄ := hh z hz
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have := hs y hy z hz h
      omega
    · have := hs z hz y hy h
      omega
  rw [← card_image_of_injOn hi,← card_range b]
  apply card_le_card
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hx).mpr (by have := hl _ hz; omega))

theorem thin (hx : 0 < x) (hb : 0 < b)
    (hs : ∀ y ∈ T, ∀ z ∈ T, y < z → y+x ≤ z)
    (hc : b*(n+1) ≤ #T) :
    ∃ A ⊆ T, n ≤ #A ∧ (∀ y ∈ A, b*x ≤ y) ∧
      ∀ y ∈ A, ∀ z ∈ A, y < z → y+b*x ≤ z := by
  obtain ⟨A,ha,hn,hg⟩ := pack (fun y => y+b*x) (T := T) (by
    intro y _
    have : 0 < b*x := by positivity
    omega) (by
    intro a _
    apply count_width (u:=a) hx (fun y hy => (mem_filter.mp hy).2)
    exact fun y hy z hz => hs _ (mem_filter.mp hy).1 _ (mem_filter.mp hz).1) hc hb
  let a := A.min' (card_pos.mp (by omega))
  have he : a ∈ A := min'_mem ..
  have hA := erase_subset a A
  refine ⟨A.erase a,hA.trans ha,by rw [card_erase_of_mem he]; omega,?_,
    fun y hy z hz => hg _ (hA hy) _ (hA hz)⟩
  intro y hy
  have hne := (mem_erase.mp hy).1
  have hl : a ≤ y := min'_le A y (hA hy)
  have := hg a he y (hA hy) (by omega)
  omega


theorem scales
    (ht : ∀ y ∈ T, 2*b ≤ y ∧ y < 2^(2^t)*b)
    (hc : (t+1)*n ≤ #T) :
    ∃ w ≥ 2, ∃ A ⊆ T, n ≤ #A ∧ ∀ y ∈ A, w*b ≤ y ∧ y < w*(w*b) := by
  let f := fun y => if h : ∃ j : ℕ, y < 2^(2^j)*b then Nat.find h else 0
  have hs : ∀ y ∈ T, 0 < f y ∧ f y ≤ t ∧
      2^(2^(f y-1))*b ≤ y ∧ y < 2^(2^(f y-1))*(2^(2^(f y-1))*b) := by
    intro y hy
    obtain ⟨hl,hu⟩ := ht y hy
    have h : ∃ j : ℕ, y < 2^(2^j)*b := ⟨t,hu⟩
    have hp : 0 < Nat.find h := by
      by_contra! he
      have h' := Nat.find_spec h
      rw [show Nat.find h = 0 by omega] at h'
      simpa using hl.not_gt h'
    unfold f
    rw [dite_eq_left h]
    refine ⟨hp,Nat.find_min' h hu,le_of_not_gt (Nat.find_min h (by omega)),?_⟩
    have he : 2^(Nat.find h) = 2^(Nat.find h-1) + (2:ℕ)^(Nat.find h-1) := by
      rw [← two_mul,← pow_succ',Nat.sub_add_cancel hp]
    rw [← mul_assoc,← pow_add,← he]
    exact Nat.find_spec h
  obtain ⟨A,ha,hn,hf⟩ := bins f (t+1) (T := T) (by omega)
    (fun y hy => Nat.lt_succ_of_le (hs y hy).2.1) hc
  by_cases he : A.Nonempty
  · obtain ⟨z,hz⟩ := he
    refine ⟨2^(2^(f z-1)),by exact Nat.le_self_pow (by positivity) _,A,ha,hn,?_⟩
    intro y hy
    rw [hf _ hz _ hy]
    exact (hs y (ha hy)).2.2
  · exact ⟨2,le_rfl,A,ha,hn,fun y hy => (he ⟨y,hy⟩).elim⟩

theorem ratio_or_narrow (hn : 0 < n) (ht : ∀ y ∈ T, 0 < y)
    (hc : 1024*n*t ≤ #T) :
    (∃ A ⊆ T, n ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, 8*x ≤ 9*y) ∨
    (∃ A ⊆ T, t ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, x < y → 128*x ≤ y) := by
  by_cases hh : ∃ a ∈ T, 1024*n ≤ #{x ∈ T | a ≤ x ∧ x < 128*a}
  · left
    obtain ⟨a,ha,hb⟩ := hh
    have hp := ht a ha
    obtain ⟨A,hA,hc',hf⟩ := bins (fun x => 8*x/a) 1024 (by decide) (by
      intro x hx
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      have : x < 128*a := (mem_filter.mp hx).2.2
      omega) hb
    refine ⟨A,hA.trans (filter_subset ..),hc',?_⟩
    intro x hx y hy
    have hi : a ≤ y := (mem_filter.mp (hA hy)).2.1
    have he : 8*x/a = 8*y/a := hf x hx y hy
    have h₁ := Nat.lt_mul_div_succ (8*x) hp
    rw [he,Nat.mul_succ] at h₁
    have := Nat.mul_div_le (8*y) a
    omega
  · right
    push Not at hh
    exact pack (fun a => 128*a) (fun a ha => by have := ht a ha; omega)
      (fun a ha => (hh a ha).le) hc (by positivity)

end ShortGCD.Acceleration
