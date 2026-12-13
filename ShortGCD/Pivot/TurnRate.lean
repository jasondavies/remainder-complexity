module

public import ShortGCD.Pivot.Turn
public import ShortGCD.Pivot.Cover
public import ShortGCD.Pivot.Endgame
public import ShortGCD.Packed.Rate

@[expose] public section

/-! # Shortening the second input without increasing the gcd
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

open Packed Deterministic

variable {S U : Finset ℕ} {n k P d J : ℕ}

theorem turn (h : Offers S n (modulus U) d) (hu : ∀ p ∈ U, Nat.Prime p ∧ 2*#U ≤ p)
    (hc : 2 ≤ #U) (hj : #U ≤ P) (ha : lower n (modulus U) ≤ 2^(P^4))
    (hb : P+2 ≤ 2^n) (hl : (P+2)*2^(d/2) ≤ 2^d) :
    Contracts S (P+1) n (P^4) (d/2) := by
  intro x y hg hx h₁ hy
  have h₂ : 1 < y := lt_of_le_of_lt (one_le_pow₀ (by decide)) h₁
  obtain ⟨i,hi,he⟩ := avoids h₂ hg hu hc
  obtain ⟨hi,hj'⟩ := mem_Icc.mp hi
  obtain ⟨hw,hw',hc'⟩ := shear_bounds h₂ hg hi
  let w := shear x y i
  have hw₁ : w < (P+2)*y := hw'.trans_le (Nat.mul_le_mul_right _ (by omega))
  have hw₂ : w < top n := by
    apply hw₁.trans_le
    rw [top,two_mul,pow_add]
    exact Nat.mul_le_mul hb hy
  obtain ⟨A,hA,hp,hz,hw₃,hs⟩ :=
    h y w (h₂.trans hw) hw hc'.symm he ((ha.trans h₁.le).trans hw.le) hw₂
  let z := residue A y w
  have hh : z < w := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^d)).trans_lt hs
  refine ⟨w,z,.packed hx (by omega) hi (by omega) hA hp hw hz,hw₃,hh,hz,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < P+2)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right z hl).trans (hs.trans hw₁).le

lemma speed_ge_eight (hk : 2^40 ≤ k) : 8*k ≤ speed k := by
  have hn : 0 < k := by omega
  have ha : 40 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) hk
  have hl := (sixteen (show 8 ≤ Nat.log 2 k by omega)).trans (Nat.pow_log_le_self _ hn.ne')
  have hb : 8 ≤ k / (Nat.log 2 k+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  rw [speed,mul_comm 8]
  exact Nat.mul_le_mul_left _ hb

lemma allowance (hk : 2^40 ≤ k) (hp : P = 2^(2*k)) :
    (P+2)*2^(speed k/2) ≤ 2^speed k := by
  have h₁ := speed_ge_eight hk
  have h₂ : 2 ≤ P := hp ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 2*k)
  calc
    _ ≤ 2^(2*k+1) * 2^(speed k/2) := by rw [pow_succ,← hp]; gcongr; omega
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

lemma lower_threshold (hn : 0 < n) (hk : 2^40 ≤ k)
    (hp : P = 2^(2*k)) (h : k = Nat.log 2 n/512) (hs : Pool P U) :
    lower n (modulus U) ≤ 2^(P^4) := by
  have hm : 16 ≤ P := hp ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 2*k)
  have h₁ : 1024*k ≤ P := calc
    _ ≤ 2^10*2^k := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le)
    _ ≤ _ := by rw [hp,←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ := (schedule_range hn hk h hp).2.2.1
  have h₃ : n < 2^P := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
    (Nat.pow_le_pow_right (by decide) (h₂.trans h₁))
  have h₄ : 2*n+1 ≤ 2^(P+1) := by rw [pow_succ]; omega
  have h₅ : 16+(P+1)*2+P^2*2 ≤ P^4 := by
    have ha : 16*P^2 ≤ P^3 := (Nat.mul_le_mul_right _ hm).trans_eq (by ring)
    have hb := Nat.pow_le_pow_right (by omega : 0 < P) (by decide : 3 ≤ 4)
    nlinarith
  calc
    _ ≤ 2^16*(2^(P+1))^2*(2^(P^2))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₄ 2))
        (Nat.pow_le_pow_left hs.bound 2)
    _ = 2^(16+(P+1)*2+P^2*2) := by rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h₅

lemma list_bound (hp : 1024 ≤ P) (hn : P^256 ≤ n) :
    count n (P^4)*(P+1) + 1 ≤ n^3 := by
  have h₀ : 0 < P := by omega
  have h : 0 < n := lt_of_lt_of_le (by positivity) hn
  have he : 240*(P+1) ≤ P^2 := by nlinarith
  have hb : P^6+1 ≤ n := by
    have := Nat.pow_lt_pow_right (by omega : 1 < P) (by decide : 6 < 256)
    omega
  unfold count
  calc
    _ ≤ 16*P^4*(3*n)*(5*n)*(P+1)+n^2 := by
      gcongr <;> first | omega | exact one_le_pow₀ h
    _ = (P^4*(240*(P+1))+1)*n^2 := by ring
    _ ≤ (P^6+1)*n^2 := Nat.mul_le_mul_right _
      (Nat.add_le_add_right ((Nat.mul_le_mul_left (P^4) he).trans_eq (by ring)) _)
    _ ≤ _ := (Nat.mul_le_mul_right _ hb).trans_eq (by ring)

/-- One list for all coprime input pairs up to the prescribed
denominator length. Both the labels and the bit budget are explicit. -/
theorem design (hn : 0 < n) (hk : 2^40 ≤ k)
    (hp : P = 2^(2*k)) (h : k = Nat.log 2 n/512) :
    ∃ (S : Finset ℕ) (T : ℕ), #S ≤ count n (P^4) ∧ P+2 ≤ n ∧
      (∀ A ∈ S, 0 < A ∧ A ≤ 2^(3*n)) ∧
      Contracts S (P+1) n (P^4) (speed k/2) ∧
      0 < T ∧ T ≤ 2^n ∧ lower n T ≤ 2^(P^4) ∧ Offers S n T (speed k) := by
  obtain ⟨hn',_,_,_⟩ := schedule_range hn hk h hp
  have hP : 1024 ≤ P := hp ▸ Nat.pow_le_pow_right
    (by decide : 0 < 2) (by omega : 10 ≤ 2*k)
  have hv : P^2 ≤ n := (Nat.pow_le_pow_right (by omega) (show 2 ≤ 256 by decide)).trans hn'
  have ht : P+2 ≤ n := by nlinarith
  obtain ⟨U,hu,h₁,h₂,h₃⟩ := prime_family (by omega : 8 ≤ k) hp
  let r := k/(Nat.log 2 k+1)
  have hr : r ≤ k := Nat.div_le_self ..
  have hj : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hd := dense_residues (r:=r) hu (by omega) (by omega) h₃
    (density_cost (by omega) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le rfl
      (by omega) hp)
  have hb : Pool P U := ⟨h₂,fun p h₄ => (hu p h₄).1,fun p h₄ => (hu p h₄).2.2.2⟩
  rw [← pow_mul] at hd
  obtain ⟨S,hs,ha,hc⟩ := Pivot.menu hb.pos hd n
  have hT := lower_threshold hn hk hp h hb
  refine ⟨S,modulus U,hs,ht,?_,?_,hb.pos,
    hb.bound.trans (Nat.pow_le_pow_right (by decide) hv),hT,hc⟩
  · intro A he
    obtain ⟨ha₁,ha₂⟩ := ha A he
    refine ⟨ha₁,ha₂.trans ?_⟩
    calc
      _ ≤ 2^(P^2)*2^(2*n) := Nat.mul_le_mul_right _ hb.bound
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact turn hc (fun p he => ⟨(hu _ he).1,(hu _ he).2.1⟩) (by omega) h₂
      hT (ht.trans Nat.lt_two_pow_self.le) (allowance hk hp)

end ShortGCD.Pivot
