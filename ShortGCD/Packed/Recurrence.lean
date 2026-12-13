module

public import ShortGCD.Packed.Long

@[expose] public section

/-! # A finite recurrence at a fixed choice of speed -/

noncomputable section

namespace ShortGCD.Packed

open Finset

namespace Prefix
open Acceleration Acceleration.Packet

variable {ℓ k P n m C d H : ℕ}

def price (ℓ C : ℕ) := 112*sparseSize (size ℓ)+3 + stepFactor ℓ C

lemma prefix_budget (h : Range k P n) (H : ℕ) :
    (prefixLength H (speed k)+2)*speed k ≤ (112*sparseSize H+3)*n := by
  have hd : speed k ≤ P := (speed_le _).trans_eq h.power.symm
  have hp : 0 < P := h.pos.trans_le hd
  have h₁ : speed k+1 ≤ 2*P := by omega
  have h₂ : stride (speed k) ≤ 14*P := by unfold stride; omega
  have h₃ : sampleCount H (speed k) ≤ 2*P*(sparseSize H*(2*P)) :=
    Nat.mul_le_mul h₁ (Nat.mul_le_mul_left _ h₁)
  unfold prefixLength
  calc
    _ ≤ (2*(2*P*(sparseSize H*(2*P)))*(14*P)+1+2)*P :=
      Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₃) h₂) _) _) hd
    _ = 112*sparseSize H*P^4+3*P := by ring
    _ ≤ 112*sparseSize H*n + 3*n := Nat.add_le_add
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hp (by decide : 4 ≤ 97)).trans h.small))
      (Nat.mul_le_mul_left _ (by simpa using
        (Nat.pow_le_pow_right hp (by decide : 1 ≤ 97)).trans h.small))
    _ = _ := by rw [add_mul]

theorem recurrence (D : FromPacket ℓ C) (h : Range k P n) :
    sizeCost (2^n)*speed k ≤ price ℓ C*n +
      max (sizeCost (2^(n-n/64))*speed k) (2*(sizeCost (2^(n/4))*speed k)) := by
  let N := prefixLength (size ℓ) (speed k)
  have hn : 0 < N := Nat.succ_pos _
  have hp := prefix_budget h (size ℓ)
  apply (Nat.le_div_iff_mul_le h.pos).mp
  refine cost_of_coprime fun a b hab hb ha hc => (Nat.le_div_iff_mul_le h.pos).mpr ?_
  rcases euclid_dichotomy hab hb hc (Nat.one_le_pow (n-n/64) 2 (by decide)) hn with
    ⟨x,y,j,T,hj,hd,hx,hy,hx',hy',hxy⟩|⟨hv,hd⟩
  · have hg := (sizeCost_bound _ _ _ hx' hy').enlarge
      (show ({x,y}:Finset ℕ) ⊆ T from by
        rw [insert_subset_iff, singleton_subset_iff]; exact ⟨hx,hy⟩)
    rw [hxy.gcd_eq_one] at hg
    have hi := hd.then_generate hg
    rw [←hc.gcd_eq_one] at hi
    refine (Nat.mul_le_mul_right _ (G_le hi)).trans ?_
    rw [add_mul,price,add_mul]
    exact Nat.add_le_add
      (((Nat.mul_le_mul_right _ (by omega : j ≤ N+2)).trans hp).trans
        (Nat.le_add_right ..)) (le_max_left ..)
  · refine (long_branch D h hab ha hc le_rfl hv hd).trans ?_
    rw [price,add_mul _ (stepFactor ℓ C) n]
    exact Nat.add_le_add (Nat.add_le_add_right hp _) (le_max_right ..)

lemma early_charge (hn : 64 ≤ n) (B L : ℕ) :
    B*n + (128*B*(n-n/64)+L*Nat.sqrt (n-n/64)) ≤ 128*B*n+L*Nat.sqrt n := by
  rw [←add_assoc]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ (Nat.sqrt_le_sqrt (Nat.sub_le ..)))
  calc
    _ = B*(n+128*(n-n/64)) := by ring
    _ ≤ B*(128*n) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

lemma late_charge (n B L : ℕ) :
    B*n + 2*(128*B*(n/4)+L*Nat.sqrt (n/4)) ≤ 128*B*n+L*Nat.sqrt n := by
  have hs : 2*Nat.sqrt (n/4) ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt,mul_mul_mul_comm]
    exact (Nat.mul_le_mul_left 4 (Nat.sqrt_le _)).trans (Nat.mul_div_le ..)
  rw [mul_add,←add_assoc]
  refine Nat.add_le_add ?_ (by rw [mul_left_comm 2 L]; exact Nat.mul_le_mul_left _ hs)
  calc
    _ = B*(n+256*(n/4)) := by ring
    _ ≤ B*(128*n) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- The square-root term pays for leaves too small for the fixed schedule. -/
theorem iterate (D : FromPacket ℓ C) (hk : 2^40 ≤ k) (hp : P = 2^(2*k))
    (hn : n ≤ 2^(P^4)) :
    sizeCost (2^n)*speed k ≤ 128*price ℓ C*n+2*P^98*Nat.sqrt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_or_ge n (P^97) with hsmall|hlarge
    · apply (Nat.mul_le_mul_right _ (elementary n)).trans
      rcases Nat.eq_zero_or_pos n with rfl|hpos
      · simp
      have hs : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr hpos
      apply le_trans _ (Nat.le_add_left ..)
      calc
        _ ≤ 2*P^97*P := Nat.mul_le_mul (Nat.mul_le_mul_left _ hsmall.le)
          ((speed_le _).trans_eq hp.symm)
        _ = 2*P^98 := by rw [mul_assoc,←pow_succ]
        _ ≤ _ := Nat.le_mul_of_pos_right _ hs
    have h : Range k P n := ⟨hk,hp,hlarge,hn⟩
    have := h.size
    have he := ih (n-n/64) (by omega) (by omega)
    have hl := ih (n/4) (by omega) (by omega)
    apply (recurrence D h).trans
    rw [add_max]
    exact max_le ((Nat.add_le_add_left he _).trans (early_charge h.size _ _))
      ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _).trans (late_charge ..))

theorem bound (D : FromPacket ℓ C) (hk : 2^40 ≤ k) (hp : P = 2^(2*k))
    (hn : P^256 ≤ n) (hn' : n ≤ 2^(P^4)) :
    sizeCost (2^n)*speed k ≤ (128*price ℓ C+2)*n := by
  have hp' : 0 < P := by rw [hp]; positivity
  have hs : P^98 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt',←pow_mul]
    exact (Nat.pow_le_pow_right hp' (by decide)).trans hn
  apply (iterate D hk hp hn').trans
  rw [add_mul,mul_assoc 2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hs).trans
    (Nat.sqrt_le n))) _

end Prefix

end ShortGCD.Packed
