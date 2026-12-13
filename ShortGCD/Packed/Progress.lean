module

public import ShortGCD.Packed.Obtain
public import ShortGCD.Packed.Transfer

@[expose] public section

/-! # Charging a decrease obtained from the stored prefix -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

namespace Prefix

open GreedyProbe Acceleration.Packet

variable {ℓ k P n m r C N t d : ℕ} {S : Finset ℝ} {e : ℕ → ℕ}

structure Range (k P n : ℕ) : Prop where
  large : 2^40 ≤ k
  power : P = 2^(2*k)
  small : P^97 ≤ n
  big : n ≤ 2^(P^4)

lemma Range.pos (h : Range k P n) : 0 < speed k :=
  lt_of_lt_of_le (by have := h.large; omega : 0 < k) (speed_ge (by have := h.large; omega))

lemma Range.fit (h : Range k P n) : speed k ≤ n/64 := by
  have hu : 64 ≤ P := h.power ▸
    Nat.pow_le_pow_right (by decide : 0 < 2) (by have := h.large; omega : 6 ≤ 2*k)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
  calc
    _ ≤ P*P := Nat.mul_le_mul ((speed_le k).trans_eq h.power.symm) hu
    _ = P^2 := by rw [sq]
    _ ≤ P^97 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := h.small

lemma Range.size (h : Range k P n) : 64 ≤ n := by
  have := h.pos
  have := h.fit
  omega

lemma threshold (hn : 64 ≤ n) :
    2*(cutoff (2^(n/64)) (2^(2*(n/64))))^2 ≤ 2^(n/4) := by
  unfold cutoff
  rw [←pow_succ',←pow_succ',←pow_add,←pow_mul,←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

def stepFactor (ℓ C : ℕ) :=
  expense 1 + packetCost ℓ (size ℓ+5) + 256*C

private lemma paid (h : Range k P n) (ht : t*speed k ≤ C*(P^97+n)) :
    (packetCost ℓ (size ℓ+5)+t)*speed k ≤ stepFactor ℓ C*(n/64) := by
  have h₁ := h.size
  have h₂ : P^97+n ≤ 256*(n/64) := by have := h.small; omega
  have h₃ := ht.trans (Nat.mul_le_mul_left C h₂)
  rw [mul_left_comm,←mul_assoc] at h₃
  rw [add_mul,stepFactor,add_mul,add_mul]
  exact Nat.add_le_add
    ((Nat.mul_le_mul_left _ h.fit).trans (Nat.le_add_left ..)) h₃

theorem progress (D : FromPacket ℓ C) (h : Range k P n) (s : Segment e N)
    (hc : (e 0).Coprime (e 1)) (he : e 0 ≤ 2^(n/64)*e N)
    (hl : prefixLength (size ℓ) (speed k) ≤ N)
    (hs : ∀ j ≤ N, (e j:ℝ) ∈ S) (hm : (m:ℝ) ∈ S)
    (hm' : m ≤ 2^n) (h₀ : 2^(n/4) < m) :
    ∃ z t d, 0 < z ∧ 0 < d ∧ 2^d*z ≤ m ∧
      t*speed k ≤ stepFactor ℓ C*d ∧ Route S t {(z:ℝ)} := by
  have hp : 0 < m := Nat.zero_lt_of_lt h₀
  obtain ⟨U,hu,hq⟩ := opening_list s he hl hc (by positivity)
    ((threshold h.size).trans_lt h₀)
  have hf (x : ℕ) (hx : x ∈ U) : Calc S 1 (x:ℝ) := by
    obtain ⟨j,hj,rfl⟩ := hu _ hx
    exact Printing.mod_nat (.get (hs j hj)) (.get hm)
  rcases hq with ⟨z,hz,hz',hg⟩|hr
  · have hb : expense 1 ≤ stepFactor ℓ C :=
      (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    exact ⟨z,_,speed k,hz,h.pos,hz',Nat.mul_le_mul_right _ hb,Route.get (reach hg hf)⟩
  have hu' (x : ℕ) (hx : x ∈ U) : x ≤ m := by
    obtain ⟨j,_,rfl⟩ := hu _ hx
    exact (Nat.mod_lt _ hp).le
  obtain ⟨q,hx,hg,hh⟩ := packet_cost hr hf hu' hm
  have hv : 0 < q.gcd := Nat.gcd_pos_of_pos_left _ q.pos
  have hq₁ := hx.trans hm'
  obtain ⟨t,ht,hp⟩ := D _ _ _ h.large h.power (by have := h.size; omega) h.big q n
    hq₁ (hq₁.trans (Nat.le_mul_of_pos_right _ hv))
  refine ⟨q.gcd,_,n/64,hv,h.pos.trans_le h.fit,?_,paid h ht,hh.trans hp⟩
  apply (Nat.mul_le_mul_left _ hg).trans
  rw [←mul_assoc,←pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by have := h.fit; omega))).trans (Nat.mul_div_le ..)

end Prefix

end ShortGCD.Packed
