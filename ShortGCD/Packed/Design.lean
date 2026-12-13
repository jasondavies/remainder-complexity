module

public import ShortGCD.Packed.Menu

@[expose] public section

/-! # Instantiating the schedule with the large-gcd multiplier list -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {P k d N R : ℕ}

def speed (k : ℕ) := k*(k/(Nat.log 2 k+1))

lemma speed_le (k : ℕ) : speed k ≤ 2^(2*k) := by
  rw [mul_comm 2 k,pow_mul,sq]
  have h := Nat.lt_two_pow_self (n:=k)
  exact Nat.mul_le_mul h.le ((Nat.div_le_self ..).trans h.le)

lemma speed_ge (hk : 1 ≤ k) : k ≤ speed k :=
  Nat.le_mul_of_pos_right _ (Nat.div_pos (Nat.log_lt_self 2 (by omega : k ≠ 0)) (by omega))

lemma bit_room (hp : 1024 ≤ P) (hr : P^64 = 16*R) :
    P^20 ≤ R := by
  have hp' : 0 < P := by omega
  have h : 16*P^20 ≤ 16*R := calc
    _ ≤ P*P^20 := Nat.mul_le_mul_right _ (by omega)
    _ = P^21 := by ring
    _ ≤ P^64 := Nat.pow_le_pow_right hp' (by decide)
    _ = _ := hr
  omega

lemma prices (hp : 1024 ≤ P) (hd : d ≤ P) :
    (P^2+4)*d ≤ P^4 ∧ P^4*d ≤ P^64 ∧ 4*P^32*d ≤ P^64 := by
  have hp' : 0 < P := by omega
  refine ⟨?_,?_,?_⟩
  · have h : P^2+4 ≤ P^3 := by
      have hh : 2*P^2 ≤ P^3 := (Nat.mul_le_mul_right _ (by omega : 2 ≤ P)).trans_eq (by ring)
      have hi : P ≤ P^2 := by simpa using Nat.pow_le_pow_right hp' (show 1 ≤ 2 by decide)
      omega
    exact (Nat.mul_le_mul h hd).trans_eq (by ring)
  · exact (Nat.mul_le_mul_left _ hd).trans
      (by rw [←pow_succ]; exact Nat.pow_le_pow_right hp' (by decide))
  · calc
      _ ≤ P*P^32*P := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hd
      _ = P^34 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hp' (by decide)

theorem design (hk : 2^40 ≤ k) (hp : P = 2^(2*k))
    (hn : 0 < N) (hn' : N ≤ 2^(P^4)) :
    ∃ (M : Device) (L : Menu) (p : Schedule), Setup M blank L p ∧
      p.N = N ∧ p.W = P^64 ∧ p.d = speed k ∧ #L.items ≤ 4*P^32 := by
  have hp' : 1024 ≤ P := hp ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ 2*k)
  have hp₀ : 0 < P := by omega
  have hd := hk.trans (speed_ge (by omega : 1 ≤ k))
  have hd' := (speed_le k).trans_eq hp.symm
  have hh : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  obtain ⟨s,l,hs,hl⟩ := ready_list (by omega : 8 ≤ k) hp (by omega : 2 ≤ Nat.log 2 k+1)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le (rfl : k/(Nat.log 2 k+1) = _)
  have hdvd : 16 ∣ P^64 := by
    rw [hp,←pow_mul]
    exact pow_dvd_pow 2 (by omega : 4 ≤ 2*k*64)
  obtain ⟨R,hR⟩ := hdvd
  obtain ⟨hprice,hm,hcount⟩ := prices hp' hd'
  have hlarge := bit_room hp' hR
  have hpow : P ≤ P^20 := by simpa using Nat.pow_le_pow_right hp₀ (by decide : 1 ≤ 20)
  have hsize : 256 ≤ 2^R := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ R)
  have hsq : (P^32)^2 = P^64 := by rw [←pow_mul]
  have h₁ := Nat.pow_le_pow_right hp₀ (by decide : 2 ≤ 4)
  have h₂ := Nat.pow_le_pow_right hp₀ (by decide : 4 ≤ 20)
  have h₃ : P ≤ P^4 := by simpa using Nat.pow_le_pow_right hp₀ (by decide : 1 ≤ 4)
  obtain ⟨q,hq⟩ := hs.constants hp'
  have ht : modulus s*2^(P^4) ≤ 2^R := by
    refine (Nat.mul_le_mul_right _ hs.bound).trans ?_
    rw [←pow_add]
    have hhi : 2*P^4 ≤ P^20 := by
      calc
        _ ≤ P*P^4 := Nat.mul_le_mul_right _ (by omega)
        _ = P^5 := by ring
        _ ≤ _ := Nat.pow_le_pow_right hp₀ (by decide)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hst : 16*modulus s ≤ 2^(P^2+4) := by
    rw [pow_add,mul_comm _ (2^4)]
    exact Nat.mul_le_mul_left _ hs.bound
  have hb := blueprint (d:=speed k) hl (s:=P^32) (B:=2^(P^64)) (by rw [hsq]) rfl
    (hsq.trans hR) hsize (by positivity) hs.pos ht hst hprice
    (by omega) (hd'.trans h₃) (hq.enlarge (Nat.pow_le_pow_right (by decide) hlarge))
  have hmenu := menu_size (q:=q) hp' hl
  obtain ⟨M,L,p,G,he,hw,hd₀,he'⟩ := assemble hb hR rfl rfl hd (by positivity) hm
    (by omega) (hs.bound.trans (Nat.pow_le_pow_right (by decide) h₁)) hn hn'
    ((Nat.mul_le_mul_right _ hmenu).trans hcount)
  exact ⟨M,L,p,G,he,hw,hd₀,he' ▸ hmenu⟩

end ShortGCD.Packed
