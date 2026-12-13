module

public import ShortGCD.Space.Levels
public import ShortGCD.Space.Separation

@[expose] public section

/-! # Exact storage for the recursive numerical witness

With free input reloads and complete freedom to choose operations,
the worst-case number of live values at Euclidean division count
`L` is `⌊L/2⌋+1`. For `L≥3` even the coprime inputs suffice.
-/

namespace ShortGCD.Space

open TotalGuess Finset Search

variable {B A L k a b : ℕ}

lemma one_slot {P : Finset ℕ} (h : Live B k a b P) (hk : k ≤ 1) :
    ∀ x ∈ P, x ≤ B+1 ∨ x = a ∨ x = b := by
  induction h with
  | empty => simp
  | @step P Q z hp hs hsub _ ih =>
    intro x hx
    rcases mem_insert.mp (hsub hx) with rfl|hx
    · cases hs with
      | small h => exact .inl h
      | first => exact .inr (.inl rfl)
      | second => exact .inr (.inr rfl)
      | @mod x y h₁ h₂ =>
        have he := card_le_one.mp (hp.card.trans hk) x h₁ y h₂
        rw [he,Nat.mod_self]
        omega
    exact ih _ hx

lemma two_example (g : ℕ) (hg : 0 < g) :
    divisions (3*g) (2*g) = 2 ∧ separate (3*g) (2*g) = g := by
  have he : 3*g % (2*g) = g := by
    rw [Nat.mul_mod_mul_right]
    change 1*g = g
    exact one_mul g
  have ht : 2*g % g = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_left g 2)
  constructor
  · rw [divisions_step _ (by omega : 2*g ≠ 0),he,divisions_step _ hg.ne',ht,divisions_zero]
  rw [separate,value,he,ht,clock,dite_eq_left (.inl rfl),combine,he]

/-- The cutoff on the inputs and the fixed parameter bound can both
be arbitrary. The moves in the upper bound are chosen separately
for each input. -/
theorem exact (B A k L : ℕ) (hL : 0 < L) :
    (∀ a b : ℕ, b < a → A < b → divisions a b = L →
      Live B k a b {separate a b}) ↔ L/2+1 ≤ k := by
  constructor
  · intro h
    rcases lt_or_ge L 3 with hl|hl
    · let g := A+B+2
      have hg : 0 < g := by unfold g; omega
      rcases (show L = 1 ∨ L = 2 by omega) with rfl|rfl
      · have hd : divisions (2*g) g = 1 := by
          rw [divisions_step _ hg.ne',Nat.mod_eq_zero_of_dvd (dvd_mul_left g 2),divisions_zero]
        have hk := (h _ _ (by omega) (by unfold g; omega) hd).card
        rw [card_singleton] at hk
        exact hk
      obtain ⟨hd,he⟩ := two_example g hg
      have hv := h _ _ (by omega) (by unfold g; omega) hd
      rw [he] at hv
      by_contra! hm
      have := one_slot hv (by omega) g (mem_singleton_self _)
      unfold g at *
      omega
    obtain ⟨a,b,hab,hb,_,he,hw⟩ := extremal B A L hl
    exact (hw k).mp (h a b hab hb he)
  intro h a b _ hb he
  exact sufficient B _ _ (by omega) (he.symm ▸ h)

theorem coprime_exact (B A k L : ℕ) (hL : 3 ≤ L) :
    (∀ a b : ℕ, b < a → A < b → Nat.Coprime a b → divisions a b = L →
      Live B k a b {separate a b}) ↔ L/2+1 ≤ k := by
  constructor
  · intro h
    obtain ⟨a,b,hab,hb,hc,he,hw⟩ := extremal B A L hL
    exact (hw k).mp (h a b hab hb hc he)
  intro h a b hab hb _ he
  exact (exact B A k L (by omega)).mpr h _ _ hab hb he

end ShortGCD.Space
