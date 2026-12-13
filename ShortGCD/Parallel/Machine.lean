module

public import ShortGCD.Parallel.Contraction
public import ShortGCD.Packed.Startup

@[expose] public section

/-! # Installing the approximation network on the reusable machine
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

open FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {L : Menu} {S : Finset Item} {A : Network}
  {s : Finset ℕ} {P U x y H d e i m z v a b c : ℕ} {w : Table} {u : State}

variable {R : ℕ}

def bank (A : Network) (h : Pool P s) (m : ℕ) :=
  powers (P^32) ∪ A.menu h m

theorem bank_size (A : Network) (hp : 1024 ≤ P) (h : Pool P s)
    (hm : m ≤ P) (hd : 0 < d) (hcost : (A.steps.length+1)*d ≤ m-1) :
    #(bank A h m) ≤ 4*P^32 := by
  apply ((card_union_le ..).trans (Nat.add_le_add (powers_card _) (menu_size A h m))).trans
  have h₁ := (Nat.le_mul_of_pos_right _ hd).trans hcost
  have h₂ : 1024*P ≤ P^32 := calc
    _ ≤ P*P := Nat.mul_le_mul_right _ hp
    _ = P^2 := (sq _).symm
    _ ≤ P^32 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem blueprint (hp : 1024 ≤ P) (h : Pool P s)
    (ht : Solves P s A m) (hm : m ≤ P)
    (hd : 0 < d) (hcost : (A.steps.length+1)*d ≤ m-1)
    (hr : P^64 = 16*R) : Blueprint (2^(P^64)) (2^R) 1 (P^4) d (bank A h m) := by
  have hp' : 0 < P := by omega
  have hsq : (P^32)^2 = P^64 := by rw [← pow_mul]
  have h₁ : P ≤ P^4 := Nat.le_self_pow (by decide) _
  have h₂ := Nat.pow_le_pow_right hp' (show 4 ≤ 20 by decide)
  have h₃ := bit_room hp hr
  have hu : space P ≤ 2^R := Nat.pow_le_pow_right (by decide) h₃
  have hH : m ≤ P^4 := hm.trans h₁
  have hb : 2^(P^64) = (2^R:ℕ)^16 := by rw [hr,←pow_mul,mul_comm R]
  constructor
  · intro a ha
    apply le_trans _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    rcases mem_union.mp ha with ha|ha
    · exact powers_bound (by positivity) (by rw [hsq]) ha
    · exact (menu_fit hp h hm ha).trans
        (hu.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  intro M n δ he hbasic
  have O : Arithmetic M ⟨bank A h m,δ⟩ (2^R) := by
    refine ⟨he.trans hb,?_,hbasic (by simp [basic]),hbasic (by simp [basic]),
      hbasic (by simp [basic]),P^32,R,by positivity,rfl,he.trans (by rw [hsq]),
      by omega,subset_union_left⟩
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ R by omega)
  refine ⟨O,hbasic (by simp [basic]),Nat.pow_le_pow_right (by decide) (by omega),hd,?_,?_⟩
  · have := (Nat.le_mul_of_pos_left d (Nat.succ_pos _)).trans hcost
    omega
  intro V x y c i O' _
  exact step O' hp h hu ht subset_union_right hm hH hd hcost

theorem available (hp : 1024 ≤ P) (he : Even P) (h : Pool P s)
    (ht : Solves P s A m) (hm : m ≤ P)
    (hd : 2^40 ≤ d) (hcost : (A.steps.length+1)*d ≤ m-1) : Available P d := by
  intro N hn hn'
  have hp' : 0 < P := by omega
  have hd' : d ≤ P := by
    have := (Nat.le_mul_of_pos_left d (Nat.succ_pos _)).trans hcost
    omega
  have hdvd : 16 ∣ P^64 := dvd_trans (pow_dvd_pow_of_dvd he.two_dvd 4)
    (pow_dvd_pow P (by decide))
  obtain ⟨R,hR⟩ := hdvd
  obtain ⟨_,hm',hc⟩ := prices hp hd'
  have hs := (Nat.pow_le_pow_right hp' (show 4 ≤ 20 by decide)).trans (bit_room hp hR)
  have hl := bank_size A hp h hm (show 0 < d by omega) hcost
  obtain ⟨M,L,p,G,hN,hW,hD,hL⟩ := assemble (blueprint hp h ht hm (by omega) hcost hR)
    hR rfl rfl hd (by positivity) hm' hs (Nat.one_le_pow _ _ (by decide)) hn hn'
    ((Nat.mul_le_mul_right _ hl).trans hc)
  exact ⟨M,L,p,G,hN,hW,hD,hL ▸ hl⟩

end ShortGCD.Parallel
