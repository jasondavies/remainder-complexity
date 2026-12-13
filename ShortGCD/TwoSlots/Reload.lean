module

public import ShortGCD.Hierarchy.Registers
public import ShortGCD.TwoSlots.Solo
public import ShortGCD.OptimalPaths

@[expose] public section

/-! # How a single reload can separate optimal costs

The first two positive remainders on `a = b+c,b` will be `c` and `r`.
No earlier operand yields one in a third call. Holding `b` for a third
call and then reloading `a` attains the resulting lower bound of four.
-/

namespace ShortGCD.TwoSlots

open Finset

open Hierarchy OptimalPaths

variable {a b c r k n t : ℕ}

/-- The two-slot tuple and the live-set formulation have the same
normalized search when the target is one and reloading is disabled. -/
lemma no_reload (ha : b < a) :
    Hierarchy.Reach remGate {a,b} ∅ 2 k 1 ↔ Solo.Reach k a b := by
  rw [register_iff (by decide)]
  simp only [Solo.inputs_pair,← Solo.normal_iff_run,Solo.Normal,max_eq_left ha.le,
    min_eq_right ha.le]

/-- Two is reached without any reload. One read, immediately before the
last call and in the other register, suffices to reach one. -/
def FinalRead (a b t : ℕ) :=
  ∃ k x, t = k+1 ∧ x ∈ ({a,b} : Finset ℕ) ∧ x%2 = 1 ∧
    Hierarchy.Reach remGate {a,b} ∅ 2 k 2

theorem FinalRead.both (h : FinalRead a b t) (hc : a.Coprime b) :
    Can a b 2 t true ∧ Can a b 3 t false := by
  obtain ⟨k,x,rfl,hx,he,i,hi,P,hp,hr⟩ := h
  rw [Can,Can,hc.gcd_eq_one]
  have gate : remGate x 2 1 := ⟨by decide,he⟩
  have hread : Trace remGate {a,b} 2 {a,b} i {x,2} :=
    (hp.free (by simp)).read hx
      (insert_subset_insert _ (singleton_subset_iff.mpr hr))
      ((card_insert_le ..).trans (by simp))
  have hkeep : Trace remGate ∅ 3 {a,b} i (insert x P) := by
    have ht := hp.keep x
    rw [insert_eq_of_mem hx] at ht
    exact ht
  exact ⟨⟨i+1,Nat.succ_le_succ hi,{1},
    hread.step (by simp) (by simp) gate (by simp) (by simp),by simp⟩,
    ⟨i+1,Nat.succ_le_succ hi,{1},hkeep.step (by simp) (by simp [hr]) gate
      (by simp) (by simp),by simp⟩⟩

/-- An input-level test for the exact four-call shortcut. -/
structure Shortcut (a b c r : ℕ) : Prop where
  add : a = b+c
  first : c < b
  second : b%c = r
  large : 2 < r
  rest : c%r ≠ 1
  two : b%r = 2
  odd : a%2 = 1
  blocked : ∃ p, 1 < p ∧ p ∣ a ∧ p ∣ r
  cop : a.Coprime b

namespace Shortcut

lemma levels (h : Shortcut a b c r) : r < c ∧ b < a ∧ a%b = c ∧ a%c = r := by
  have h₁ := h.large
  have h₂ := h.first
  have h₃ := h.second
  have hc : 0 < c := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.mod_zero] at h₃
    have hb := h.two
    rw [h₃,Nat.mod_self] at hb
    omega
  rw [h.add]
  exact ⟨h₃ ▸ Nat.mod_lt b hc,by omega,by rw [Nat.add_mod_left,Nat.mod_eq_of_lt h₂],
    by rw [Nat.add_mod_right,h₃]⟩

theorem final (h : Shortcut a b c r) : FinalRead a b 4 := by
  refine ⟨3,a,rfl,by simp,h.odd,?_⟩
  obtain ⟨h₀,_,he,_⟩ := h.levels
  have ht := h.large
  have hc := h.first
  have h₁ : Trace remGate ∅ 2 {a,b} 0 {a,b} :=
    .start _ ((card_insert_le ..).trans (by simp))
  have h₂ : Trace remGate ∅ 2 {a,b} 1 {b,c} :=
    h₁.step (by simp) (by simp) (show remGate a b c from ⟨by omega,he⟩)
      (insert_subset (by simp) (singleton_subset_iff.mpr (by simp)))
      ((card_insert_le ..).trans (by simp))
  have h₃ : Trace remGate ∅ 2 {a,b} 2 {b,r} :=
    h₂.step (by simp) (by simp) (show remGate b c r from ⟨by omega,h.second⟩)
      (insert_subset (by simp) (singleton_subset_iff.mpr (by simp)))
      ((card_insert_le ..).trans (by simp))
  exact ⟨3,le_rfl,{2},h₃.step (by simp) (by simp)
    (show remGate b r 2 from ⟨by omega,h.two⟩) (by simp) (by simp),by simp⟩

theorem fast (h : Shortcut a b c r) : Can a b 2 4 true ∧ Can a b 3 4 false :=
  h.final.both h.cop

lemma blocked_mod {p : ℕ} (hp : 1 < p) (ha : p ∣ a) (hr : p ∣ r) :
    a%r ≠ 1 := by
  intro e
  have h := (Nat.dvd_mod_iff hr).mpr ha
  rw [e] at h
  exact hp.ne (Nat.eq_one_of_dvd_one h).symm

lemma early (h : Shortcut a b c r) : 1 ∉ rounds 3 {a,b} := by
  obtain ⟨h₀,ha,h₁,h₂⟩ := h.levels
  have hc := h.first
  have hb := h.second
  have ht := h.large
  have e₁ : rounds 1 {a,b} ⊆ ({0,a,b,c} : Set ℕ) := by
    rw [rounds_succ,rounds]
    rintro z (hm|⟨u,hu,v,hv,_,rfl⟩)
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm ⊢
      tauto
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
      simp [h₁,Nat.mod_eq_of_lt ha]
  have e₂ : rounds 2 {a,b} ⊆ ({0,a,b,c,r} : Set ℕ) := by
    rw [rounds_succ]
    rintro z (hm|⟨u,hu,v,hv,_,rfl⟩)
    · have hh := e₁ hm
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh ⊢
      tauto
    have hu' := e₁ hu
    have hv' := e₁ hv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu' hv'
    rcases hu' with rfl|rfl|rfl|rfl <;> rcases hv' with rfl|rfl|rfl|rfl <;>
      simp [h₁,h₂,hb,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt (hc.trans ha)]
  obtain ⟨p,hp,hpa,hpr⟩ := h.blocked
  have hex := blocked_mod hp hpa hpr
  have hr := h.rest
  have he := h.two
  rw [rounds_succ]
  rintro (hm|⟨u,hu,v,hv,_,hm⟩)
  · have hh := e₂ hm
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh
    omega
  have hu' := e₂ hu
  have hv' := e₂ hv
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu' hv'
  rcases hu' with rfl|rfl|rfl|rfl|rfl <;> rcases hv' with rfl|rfl|rfl|rfl|rfl <;>
    (try simp only [Nat.zero_mod,Nat.mod_self,Nat.mod_zero,h₁,h₂,hb,he,Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt (hc.trans ha),Nat.mod_eq_of_lt h₀,
      Nat.mod_eq_of_lt (h₀.trans hc),Nat.mod_eq_of_lt (h₀.trans (hc.trans ha))] at hm) <;> omega

theorem exact (h : Shortcut a b c r) : G a b = 4 := by
  apply le_antisymm h.fast.1.lower
  by_contra! he
  have hx : Nat.gcd a b ∈ rounds 3 {a,b} :=
    generated ((generates_G a b).mono_cost (by omega)) (by simp)
  rw [h.cop.gcd_eq_one] at hx
  exact h.early hx

theorem parallel (h : Shortcut a b c r) (t : ℕ) :
    1 ∈ rounds t {a,b} ↔ 4 ≤ t := by
  constructor
  · intro ht
    by_contra! he
    exact h.early (rounds_mono (by omega : t ≤ 3) ht)
  · intro ht
    have hx : Nat.gcd a b ∈ rounds t {a,b} :=
      generated ((generates_G a b).mono_cost (h.exact.le.trans ht)) (by simp)
    rwa [h.cop.gcd_eq_one] at hx

end Shortcut
end ShortGCD.TwoSlots
