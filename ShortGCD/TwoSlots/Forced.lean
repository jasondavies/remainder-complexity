module

public import ShortGCD.TwoSlots.Reload

@[expose] public section

/-! # A long path when reloads are forbidden

At the second call the operand retained from the first call can be either
original input. Both choices of keeping that operand instead of the divisor
leave a pair with a nontrivial common divisor.
-/

namespace ShortGCD.TwoSlots

open Finset

open Hierarchy

variable {a b c r k s t n : ℕ}

lemma forced (hx : c < a) (hr : 1 < r) (he : a%c = r) (hc : r < c)
    (blocked : ∃ p, 1 < p ∧ p ∣ a ∧ p ∣ r) (h : Solo.Reach k a c) :
    1 ≤ k ∧ Solo.Reach (k-1) c r := by
  cases h with
  | done h => omega
  | small _ _ _ h => exact ⟨by omega,by simpa only [he,Nat.add_sub_cancel] using h⟩
  | large _ _ _ h =>
    rw [he] at h
    obtain ⟨p,hp,h₁,h₂⟩ := blocked
    have h₃ := Nat.eq_one_of_dvd_one (h.common_divisor h₁ h₂)
    omega

namespace Shortcut

lemma reduce (h : Shortcut a b c r) (hr : 2 ∣ r)
    (ht : Solo.Reach k a b) : 2 ≤ k ∧ Solo.Reach (k-2) c r := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.levels
  have hc := h.first
  have hh := h.large
  have hb : 2 ∣ b := by rw [← Nat.dvd_mod_iff hr,h.two]
  cases ht with
  | done hm => omega
  | @small j _ _ _ _ _ ht =>
    rw [h₃] at ht
    obtain ⟨_,hf⟩ := forced hc (by omega) h.second h₁ ⟨2,by decide,hb,hr⟩ ht
    exact ⟨by omega,by rwa [show j+1-2 = j-1 by omega]⟩
  | @large j _ _ _ _ _ ht =>
    rw [h₃] at ht
    obtain ⟨_,hf⟩ := forced (hc.trans h₂) (by omega) h₄ h₁ h.blocked ht
    exact ⟨by omega,by rwa [show j+1-2 = j-1 by omega]⟩

lemma extend (h : Shortcut a b c r) (ht : Solo.Reach k c r) : Solo.Reach (k+2) a b := by
  obtain ⟨h₁,h₂,h₃,_⟩ := h.levels
  have hc := h.first
  have hh := h.large
  apply Solo.Reach.small (by omega) h₂ (by omega)
  rw [h₃]
  exact .small (by omega) hc (by rw [h.second]; omega) (by rwa [h.second])

end Shortcut

def Profile (a b L : ℕ) : Prop :=
  G a b = 4 ∧ FinalRead a b 4 ∧
    (∀ t, 1 ∈ OptimalPaths.rounds t {a,b} ↔ 4 ≤ t) ∧
    ∀ (allow : Bool) (s t : ℕ), 2 ≤ s →
    (Can a b s t allow ↔ (if allow = false ∧ s = 2 then L else 4) ≤ t)

lemma profile (h : Shortcut a b (Solo.O n) (Solo.E n)) :
    Profile a b (2*n+3) := by
  obtain ⟨_,ha,_,_⟩ := h.levels
  have he : ∀ t, Can a b 2 t false ↔ 2*n+3 ≤ t := by
    intro t
    rw [Can,h.cop.gcd_eq_one,reload,ite_eq_right (by decide),no_reload ha]
    constructor
    · intro ht
      have hlow := h.reduce (Solo.hard_properties n).2.2.1 ht
      have := (Solo.hard_lower n).1 _ hlow.2
      omega
    · intro ht
      exact (h.extend (Solo.hard_upper n).1).mono t ht
  refine ⟨h.exact,h.final,h.parallel,fun allow s t hs => ?_⟩
  split_ifs with e
  · simpa [e.1,e.2] using he t
  constructor
  · exact fun ht => h.exact.symm.le.trans ht.lower
  · intro ht
    by_cases hv : 3 ≤ s
    · exact h.fast.2.expand hv ht
    have hall : allow = true := by
      cases allow
      · exact False.elim (e ⟨rfl,by omega⟩)
      rfl
    subst allow
    obtain ⟨i,hi,P,hp,hg⟩ := h.fast.1
    exact ⟨i,hi.trans ht,P,hp.widen hs,hg⟩

end ShortGCD.TwoSlots
