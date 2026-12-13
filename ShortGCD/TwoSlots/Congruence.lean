module

public import ShortGCD.TwoSlots.Forced

@[expose] public section

/-! # The congruences that force the slow branch

For indices congruent to five modulo twenty, `E n` is a multiple of
nineteen and `O n` is congruent to minus two. These two residues keep
both choices of original input from bypassing the long alternation.
-/

namespace ShortGCD.TwoSlots

open Finset

open Solo
variable {n b : ℕ}

def observe (n : ℕ) := (E n % 19, O n % 19)

def advance (x : ℕ × ℕ) : ℕ × ℕ :=
  let a := (2*x.2+x.1)%19
  (a,(3*a+x.2)%19)

lemma observe_succ (n : ℕ) : observe (n+1) = advance (observe n) := by
  have aux (i x y : ℕ) : (i*x+y)%19 = (i*(x%19)+y%19)%19 := by
    rw [Nat.add_mod_mod,← Nat.mod_add_mod (i*(x%19)),Nat.mul_mod_mod,Nat.mod_add_mod]
  simp only [observe,advance,O_succ,E_succ]
  exact Prod.ext (aux 2 (O n) (E n)) (by
    rw [aux 3 (2*O n+E n) (O n),aux 2 (O n) (E n)])

lemma observe_add (n k : ℕ) : observe (n+k) = advance^[k] (observe n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,observe_succ,ih,Function.iterate_succ_apply']

lemma cycle (j : ℕ) : observe (20*j+5) = (0,17) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 20*(j+1)+5 = (20*j+5)+20 by omega,observe_add,ih]
    decide

lemma residue (j : ℕ) : 19 ∣ E (20*j+5) ∧ 19 ∣ 2+O (20*j+5) := by
  have ⟨h₁,h₂⟩ := Prod.mk.inj (cycle j)
  refine ⟨Nat.dvd_of_mod_eq_zero h₁,Nat.dvd_of_mod_eq_zero ?_⟩
  rw [Nat.add_mod,h₂]

lemma odd (n : ℕ) : O n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : 2 ∣ 3*E (n+1) := dvd_mul_of_dvd_right (hard_properties _).2.2.1 _
    rw [O_succ,Nat.add_mod,Nat.mod_eq_zero_of_dvd he,ih]

lemma good_tail (hn : 0 < n) : 2 < E n ∧ O n % E n ≠ 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp := hard_properties n
  rw [O_mod_E,E_succ]
  omega

lemma shortcut (hn : 0 < n) (he : 19 ∣ E n) (ho : 19 ∣ 2+O n)
    (hb : O n < b) (hc : b ≡ E n [MOD O n]) (hd : b ≡ 2 [MOD E n]) :
    Shortcut (b+O n) b (O n) (E n) := by
  have ⟨hr,hr'⟩ := good_tail hn
  have hp := hard_properties n
  have h2 : 2 ∣ b := (hd.dvd_iff hp.2.2.1).mpr (dvd_refl _)
  refine ⟨rfl,hb,Eq.trans hc ?_,hr,hr',Eq.trans hd ?_,?_,?_,?_⟩
  · exact Nat.mod_eq_of_lt hp.2.1
  · exact Nat.mod_eq_of_lt hr
  · rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h2,odd]
  · have h19 : b+O n ≡ 2+O n [MOD E n] := hd.add_right _
    exact ⟨19,by decide,(h19.dvd_iff he).mpr ho,he⟩
  · rw [Nat.coprime_self_add_left,Nat.coprime_comm,Nat.Coprime,hc.gcd_eq]
    exact hp.2.2.2.2

end ShortGCD.TwoSlots
