module

public import ShortGCD.Parallel.Machine
public import ShortGCD.Packed.Recurrence

@[expose] public section

/-! # A finite transfer from networks to unrestricted remainder complexity
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

variable {s : Finset ℕ} {P p e r x y a b k t U V : ℕ} {w : ℕ → ℕ → ℕ}

variable {m n d C ℓ : ℕ} {A : Network}

theorem charge_rate (hn : 0 < n) (h : 0 < t) (hk : k ≤ 2*n)
    (hs : ∀ d : ℕ, 2^40 ≤ d → t*d ≤ m-1 → (k+2)*d ≤ C*n) :
    (k+2)*m ≤ (4*2^40+2*C)*n*t := by
  let d := (m-1)/t
  have h₁ : t*d ≤ m-1 := Nat.mul_div_le ..
  have h₂ : m ≤ t*(d+1) := by
    have : m-1 < t*(d+1) := Nat.lt_mul_div_succ (m-1) h
    omega
  conv_rhs => rw [add_mul,add_mul]
  rcases lt_or_ge d (2^40) with hd|hd
  · apply le_add_right
    calc
      _ ≤ 4*n*(t*2^40) :=
        Nat.mul_le_mul (by omega) (h₂.trans (Nat.mul_le_mul_left _ hd))
      _ = _ := by ring
  · apply le_add_left
    have h₃ := hs d hd h₁
    calc
      _ ≤ (k+2)*(t*(2*d)) := Nat.mul_le_mul_left _ (h₂.trans (Nat.mul_le_mul_left _ (by omega)))
      _ = 2*((k+2)*d)*t := by ring
      _ ≤ 2*(C*n)*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₃)
      _ = _ := by ring

/-- A single constant works for all prime sets, networks and precision parameters.
Here n counts input bits in the remainder problem and m sets the precision in the network. -/
theorem transfer : ∃ C : ℕ, 0 < C ∧
    ∀ {P n m : ℕ} {s : Finset ℕ} {A : Network}, 1024 ≤ P → Even P → Pool P s →
      P^256 ≤ n → n ≤ 2^(P^4) → m ≤ P → Solves P s A m →
      (sizeCost (2^n)+2)*m ≤ C*n*(A.steps.length+1) := by
  obtain ⟨ℓ,C,_,D⟩ := fixed_packet
  refine ⟨4*2^40+2*(128*Prefix.price ℓ C+4),by positivity,?_⟩
  intro P n m s A hp he h hn hn' hm ht
  have hp' : 0 < P := by omega
  have hh := (Nat.le_self_pow (by decide : 256 ≠ 0) _).trans hn
  apply charge_rate (by omega) (Nat.succ_pos _) (elementary n)
  intro d hd hcost
  have hd' : d ≤ P := by
    have := (Nat.le_mul_of_pos_left d (Nat.succ_pos _)).trans hcost
    omega
  have hr := Prefix.bound D hd hd' (available hp he h ht hm hd hcost) hn hn'
  rw [add_mul]
  rw [add_mul] at hr ⊢
  omega

end ShortGCD.Parallel
