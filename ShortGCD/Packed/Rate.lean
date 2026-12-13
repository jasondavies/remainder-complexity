module

public import ShortGCD.Packed.Recurrence
public import ShortGCD.Deterministic.IteratedLog

@[expose] public section

/-! # The packed-divisors upper bound in terms of binary length -/

noncomputable section

namespace ShortGCD.Packed

open Finset

open Deterministic

variable {ℓ C k P n a b : ℕ}

lemma schedule_range (hn : 0 < n) (hk : 2^40 ≤ k)
    (hk' : k = Nat.log 2 n/512) (hp : P = 2^(2*k)) :
    P^256 ≤ n ∧ n ≤ 2^(P^4) ∧ bitLength n ≤ 1024*k ∧ speed k ≤ n := by
  have h₁ : P^256 ≤ n := by
    rw [hp,←pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      2*k*256 ≤ Nat.log 2 n)).trans (Nat.pow_log_le_self _ hn.ne')
  have h₂ : bitLength n ≤ 1024*k := by unfold bitLength; omega
  have h₃ : 1024*k ≤ P := by
    rw [hp]
    calc
      _ ≤ 2^10*2^k := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le)
      _ ≤ _ := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp' : 0 < P := by omega
  have h₄ : P ≤ P^4 := by simpa using Nat.pow_le_pow_right hp' (by decide : 1 ≤ 4)
  have h₅ : P ≤ P^256 := by simpa using Nat.pow_le_pow_right hp' (by decide : 1 ≤ 256)
  refine ⟨h₁,?_,h₂,((speed_le _).trans_eq hp.symm).trans (h₅.trans h₁)⟩
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (h₂.trans (h₃.trans h₄)))

lemma square_speed (hk : 0 < k) : k^2 ≤ 2*speed k*bitLength k := by
  let L := bitLength k
  have hl : 0 < L := bitLength_pos _
  have hp : L ≤ k := Nat.log_lt_self 2 hk.ne'
  have hd : 0 < k/L := Nat.div_pos hp hl
  have he : k ≤ 2*(k/L)*L := by
    have hg : k/L+1 ≤ 2*(k/L) := by omega
    exact (Nat.lt_div_mul_add hl (a:=k)).le.trans
      (by rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right _ hg)
  rw [sq]
  exact (Nat.mul_le_mul_left _ he).trans_eq (by unfold speed L bitLength; ring)

lemma configured (D : FromPacket ℓ C) (hn : 0 < n)
    (hk : 2^40 ≤ k) (hk' : k = Nat.log 2 n/512) :
    (sizeCost (2^n)+2)*bitLength n^2 ≤
      (2*1024^2*(128*Prefix.price ℓ C+4))*n*bitLength (bitLength n) := by
  obtain ⟨hl,hu,hb,hs⟩ := schedule_range hn hk hk' rfl
  have hd := hk.trans (speed_ge (by omega : 1 ≤ k))
  have ha : Available (2^(2*k)) (speed k) := fun _ hn hn' => design hk rfl hn hn'
  have hr := Prefix.bound D hd (speed_le k) ha hl hu
  have h₁ : (sizeCost (2^n)+2)*speed k ≤ (128*Prefix.price ℓ C+4)*n := by
    rw [add_mul]
    have := Nat.mul_le_mul_left 2 hs
    rw [add_mul] at hr ⊢
    omega
  have h₂ : bitLength k ≤ bitLength (bitLength n) :=
    Nat.succ_le_succ (Nat.log_mono_right (by unfold bitLength; omega))
  have h₃ : bitLength n^2 ≤ 1024^2*(2*speed k*bitLength (bitLength n)) := by
    apply (Nat.pow_le_pow_left hb 2).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ ((square_speed (by omega)).trans (Nat.mul_le_mul_left _ h₂))
  calc
    _ ≤ (sizeCost (2^n)+2)*(1024^2*(2*speed k*bitLength (bitLength n))) :=
      Nat.mul_le_mul_left _ h₃
    _ = 2*1024^2*((sizeCost (2^n)+2)*speed k)*bitLength (bitLength n) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁)).trans_eq (by ring)

/-- Uniform finite statement, including small sizes. The two extra calls are useful
for encoding the two input slots of a graph. -/
theorem size_bound : ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    (sizeCost (2^n)+2)*bitLength n^2 ≤ C*n*bitLength (bitLength n) := by
  obtain ⟨ℓ,C,_,D⟩ := fixed_packet
  let B := 2*1024^2*(128*Prefix.price ℓ C+4)
  let A := 4*(512*2^40)^2
  refine ⟨max A B,fun n hn => ?_⟩
  rcases le_or_gt (2^40) (Nat.log 2 n/512) with hk|hk
  · exact (configured D hn hk rfl).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))
  have ht : bitLength n ≤ 512*2^40 := by unfold bitLength; omega
  have he : sizeCost (2^n)+2 ≤ 4*n := by have := elementary n; omega
  calc
    _ ≤ 4*n*(512*2^40)^2 := Nat.mul_le_mul he (Nat.pow_le_pow_left ht _)
    _ = A*n := by unfold A; ring
    _ ≤ max A B*n := Nat.mul_le_mul_right _ (le_max_left _ _)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (bitLength_pos _)

lemma by_left (a b n : ℕ) (ha : a ≤ 2^n) :
    G a b ≤ 1+sizeCost (2^n) := by
  rcases Nat.eq_zero_or_pos a with rfl|hp
  · rw [G_symm,G_zero_right]; omega
  have hd : Derives {a,b} 1 (insert (b%a) {a,b}) :=
    .step (.refl _) (by simp) (by simp) hp
  apply G_le
  rw [Nat.gcd_rec]
  exact hd.then_generate ((sizeCost_bound _ _ _ ((Nat.mod_lt b hp).le.trans ha) ha).enlarge
    (by simp))

lemma by_smaller (a b n : ℕ) (h : min a b / Nat.gcd a b ≤ 2^n) :
    G a b ≤ 1+sizeCost (2^n) := by
  rcases Nat.eq_zero_or_pos (Nat.gcd a b) with he|hp
  · simp only [Nat.gcd_eq_zero_iff] at he
    simp [he.1,he.2]
  rw [G_normalize hp]
  rcases le_total a b with h'|h'
  · rw [min_eq_left h'] at h
    exact by_left _ _ _ h
  · rw [min_eq_right h'] at h
    rw [G_symm]; exact by_left _ _ _ h

/-- The generation bound in terms of an upper bound on the reduced smaller input.
The larger input is unrestricted. -/
theorem generation : ∃ C : ℕ, ∀ n : ℕ, 0 < n →
    ∀ a b : ℕ, min a b / Nat.gcd a b ≤ 2^n →
      (G a b+1)*bitLength n^2 ≤ C*n*bitLength (bitLength n) := by
  obtain ⟨C,hC⟩ := size_bound
  refine ⟨C,fun n hn a b h => ?_⟩
  have := by_smaller a b n h
  exact (Nat.mul_le_mul_right _ (by omega : G a b+1 ≤ sizeCost (2^n)+2)).trans (hC n hn)

end ShortGCD.Packed
