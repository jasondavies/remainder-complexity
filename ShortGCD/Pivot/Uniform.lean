module

public import ShortGCD.Pivot.TurnRate
public import ShortGCD.Pivot.Stages

@[expose] public section

/-! # A single polynomial list of linear-bit multipliers for the entire grid
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

open Deterministic

variable {n k P m : ℕ} {s : Finset ℕ}

def Size (n : ℕ) (s : Finset ℕ) :=
  1 ∈ s ∧ #s ≤ n^3 ∧ ∀ A ∈ s, 0 < A ∧ A ≤ 2^(3*n)

def Covers (n m : ℕ) (s : Finset ℕ) := ∀ x y : ℕ, x.Coprime y → y < x →
  0 < y → y ≤ 2^n → Possible s m (x,y)

lemma Size.fits (h : Size n s) (hn : 2 ≤ n) : (simple s).Fits (n^3) := by
  have he : 3*n ≤ n^3 := by
    have hb : 3 ≤ n^2 := by nlinarith
    exact (Nat.mul_le_mul_right n hb).trans_eq (by ring)
  refine simple_fits (by positivity) h.2.1 (fun a ha => ?_)
  have hl := h.2.2 a ha
  exact ⟨hl.1,hl.2.trans (Nat.pow_le_pow_right (by decide) he)⟩

theorem large (hn : 0 < n) (hk : 2^40 ≤ k)
    (hp : P = 2^(2*k)) (h : k = Nat.log 2 n/512) :
    ∃ (s : Finset ℕ) (m : ℕ), Size n s ∧ Covers n m s ∧ (m+1)*Packed.speed k ≤ 7*n := by
  obtain ⟨V,T,hV,hl,hv,_,ht,hT,ha,hb⟩ := design hn hk hp h
  obtain ⟨U,hU,hu,hc⟩ := preparation ht n
  obtain ⟨hm,_,_,hd⟩ := Packed.schedule_range hn hk h hp
  have hP : 1024 ≤ P := hp ▸ Nat.pow_le_pow_right
    (by decide : 0 < 2) (by omega : 10 ≤ 2*k)
  let s := insert 1 (U ∪ V)
  let d := Packed.speed k
  have hd' : 0 < d := lt_of_lt_of_le (by omega : 0 < k) (Packed.speed_ge (by omega))
  let u := n/d + 1
  refine ⟨s,2*P^4+2*u,⟨mem_insert_self ..,?_,?_⟩,?_,?_⟩
  · have h₀ : count n 1 ≤ count n (P^4) := by
      unfold count
      gcongr
      exact one_le_pow₀ (by omega)
    have h₁ := hU.trans h₀
    have h₂ := card_union_le U V
    have h₃ : #(U ∪ V) ≤ count n (P^4)*(P+1) := by
      nlinarith
    exact (card_insert_le ..).trans ((Nat.add_le_add_right h₃ 1).trans (list_bound hP hm))
  · intro A hA
    rcases mem_insert.mp hA with rfl|he
    · exact ⟨by decide,one_le_pow₀ (by decide)⟩
    rcases mem_union.mp he with he|he
    · exact ⟨(hu A he).1,(hu A he).2.trans
        (Nat.pow_le_pow_right (by decide) (by omega : 2*n ≤ 3*n))⟩
    · exact hv A he
  · intro x y hg hx hy hs
    apply stages hT hn ha rfl hc hb (fun A h => (hu A h).1) hg hx hy hs
    have h₁ : n ≤ u*d := by rw [mul_comm]; exact (Nat.lt_mul_div_succ n hd').le
    exact hs.trans (Nat.pow_le_pow_right (by decide) h₁)
  · have h₀ : P^4 * d ≤ n := by
      calc
        _ ≤ P^4 * P := Nat.mul_le_mul_left _ ((Packed.speed_le k).trans_eq hp.symm)
        _ = P^5 := by ring
        _ ≤ _ := (Nat.pow_le_pow_right (by omega) (show 5 ≤ 256 by decide)).trans hm
    have h₁ : u*d ≤ 2*n := by
      unfold u
      rw [add_mul,one_mul]
      have h₂ : d ≤ n := hd
      have h₃ := Nat.div_mul_le_self n d
      omega
    change (2*P^4+2*u+1)*d ≤ 7*n
    change d ≤ n at hd
    linarith

/-- The bit lengths on each side measure the second input.
There is no bound on the first. -/
theorem uniform :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∃ (s : Finset ℕ) (m : ℕ),
      Size n s ∧ Covers n m s ∧
      (m+1)*bitLength n^2 ≤ C*n*bitLength (bitLength n) := by
  let A := 3 * (512*2^40)^2
  let B := 14*1024^2
  refine ⟨max A B,?_⟩
  intro n hn
  let k := Nat.log 2 n/512
  rcases le_or_gt (2^40) k with hk|hk
  · obtain ⟨s,m,hs,hc,hm⟩ := large hn hk rfl rfl
    obtain ⟨_,_,hb,_⟩ := Packed.schedule_range hn hk rfl rfl
    have hl : bitLength k ≤ bitLength (bitLength n) :=
      Nat.succ_le_succ (Nat.log_mono_right (by unfold bitLength k; omega))
    have h₁ : bitLength n^2 ≤ 1024^2*(2*Packed.speed k*bitLength (bitLength n)) := by
      apply (Nat.pow_le_pow_left hb 2).trans
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ ((Packed.square_speed (by omega)).trans (Nat.mul_le_mul_left _ hl))
    refine ⟨s,m,hs,hc,?_⟩
    calc
      _ ≤ (m+1)*(1024^2*(2*Packed.speed k*bitLength (bitLength n))) :=
        Nat.mul_le_mul_left _ h₁
      _ = 2*1024^2*((m+1)*Packed.speed k)*bitLength (bitLength n) := by ring
      _ ≤ B*n*bitLength (bitLength n) :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2*1024^2) hm)).trans_eq (by unfold B; ring)
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))
  · refine ⟨{1},2*n,?_,?_,?_⟩
    · refine ⟨mem_singleton_self _,by rw [card_singleton]; exact one_le_pow₀ hn,?_⟩
      intro a ha
      obtain rfl := mem_singleton.mp ha
      exact ⟨by decide,one_le_pow₀ (by decide)⟩
    · exact fun _ _ hc hx hy hb => endgame (finish hc hx hy hb) (mem_singleton_self _)
    have hb : bitLength n ≤ 512*2^40 := by unfold bitLength; unfold k at hk; omega
    calc
      _ ≤ (3*n)*(512*2^40)^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hb 2)
      _ = A*n := by unfold A; ring
      _ ≤ max A B * n := Nat.mul_le_mul_right _ (le_max_left _ _)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (bitLength_pos _)

end ShortGCD.Pivot
