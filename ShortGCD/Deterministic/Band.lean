module

public import ShortGCD.Deterministic.Weight

@[expose] public section

/-! # A logarithmic number of bands

If a band carries too much weight relative to all preceding bands,
the accumulated weight increases by a fixed factor. The height
of the final threshold therefore depends on the bit length of
the average, even for a very rapidly growing choice of window.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open scoped Classical

variable {d m : ℕ → ℕ} {i K M N p t : ℕ}

def endpoint (m : ℕ → ℕ) (K : ℕ) := K + 100*((m K+2)*K)*(K+1)

def bandCount (t : ℕ) := 10^8 * t

def extent (m : ℕ → ℕ) (K t : ℕ) := (endpoint m)^[bandCount t] K

lemma endpoints (m : ℕ → ℕ) (K : ℕ) :
    Monotone fun i => (endpoint m)^[i] K := by
  apply monotone_nat_of_le_succ
  intro i
  rw [Function.iterate_succ_apply']
  exact Nat.le_add_right ..

lemma extent_large (m : ℕ → ℕ) (K t : ℕ) : K ≤ extent m K t := endpoints m K (Nat.zero_le _)

lemma extent_height (hm : Elementary m) {v : ℕ → ℕ} (hv : LinearHeight v) (C : ℕ) :
    LinearHeight (fun j => extent m (v j) (C*(j+1))) := by
  have he : Elementary (endpoint m) :=
    Elementary.identity.add (((Elementary.const 100).mul
      ((hm.add (.const 2)).mul .identity)).mul (Elementary.identity.add (.const 1)))
  unfold extent bandCount
  simp_rw [← Nat.mul_assoc]
  exact hv.iterate he (10^8*C)

lemma half_small (hk : 0 < K) (hkp : 2*p ≤ K)
    (hp : ∀ i < N, 0 < d i) (hd : mass d N ≤ p*N) :
    N ≤ 2 * mass (small d K) N := by
  have h : mass (fun _ => K) N ≤ mass (fun i => K * small d K i + d i) N := by
    apply mass_le
    intro i hi
    unfold small
    split
    · exact (Nat.le_mul_of_pos_right K (hp _ hi)).trans (Nat.le_add_right ..)
    omega
  rw [mass_const,mass_add,mass_scale,Nat.mul_comm N] at h
  have hl := Nat.mul_le_mul_right N hkp
  rw [Nat.mul_assoc] at hl
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [mul_left_comm K 2]
  omega

private lemma doubling {F : ℕ → ℕ} (h : ∀ j < N, F j + 10^8*F j ≤ 10^8*F (j+1))
    (hi : i + 10^8 ≤ N) : 2 * F i ≤ F (i + 10^8) := by
  have he (l : ℕ) (hl : i + l ≤ N) :
      l * F i + 10^8 * F i ≤ 10^8 * F (i+l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have ht := ih (by omega)
      have hu := h (i+l) (by omega)
      rw [Nat.succ_mul,← Nat.add_assoc i l]
      omega
  have := he (10^8) hi
  omega

private lemma slow_increase (F : ℕ → ℕ) (h : F (bandCount t) < 2^t * F 0) :
    ∃ i < bandCount t, 10^8*F (i+1) ≤ F i + 10^8*F i := by
  by_contra! he
  have hl (s : ℕ) (hs : s ≤ t) : 2^s * F 0 ≤ F (bandCount s) := by
    induction s with
    | zero => simp [bandCount]
    | succ s ih =>
      rw [pow_succ',Nat.mul_assoc]
      have hf : bandCount (s+1) = bandCount s + 10^8 := Nat.mul_succ ..
      rw [hf]
      refine (Nat.mul_le_mul_left 2 (ih (by omega))).trans
        (doubling (N:=bandCount t) (fun j hj => (he j hj).le) ?_)
      rw [← hf]
      exact Nat.mul_le_mul_left _ hs
  exact h.not_ge (hl _ le_rfl)

lemma band_mass (h : K ≤ M) (d : ℕ → ℕ) (N : ℕ) :
    mass (small d K) N + mass (medium d K M) N = mass (small d M) N := by
  rw [← mass_add]
  congr 1
  funext j
  unfold small medium
  split_ifs <;> omega


lemma find_band (m : ℕ → ℕ) (hk : 0 < K) (hkp : 2*p ≤ K)
    (ht : 2*p < 2^t) (hN : extent m K t = N)
    (hp : ∀ j < N, 0 < d j) (hd : mass d N ≤ p*N) :
    ∃ L, K ≤ L ∧ endpoint m L ≤ N ∧
      10^8 * mass (medium d L (endpoint m L)) N ≤ mass (small d L) N := by
  let F (i : ℕ) := mass (small d ((endpoint m)^[i] K)) N
  have hu : N ≤ 2 * F 0 := half_small hk hkp hp hd
  have hn : 0 < N := hk.trans_le ((extent_large m K t).trans hN.le)
  have hv : F (bandCount t) < 2^t * F 0 := by
    have hl : F (bandCount t) ≤ mass d N := by
      apply mass_le
      intro i _
      unfold small
      split <;> omega
    refine hl.trans_lt (hd.trans_lt ?_)
    have := Nat.mul_lt_mul_of_pos_right ht hn
    rw [mul_assoc] at this
    have hh := Nat.mul_le_mul_left (2^t) hu
    rw [mul_left_comm] at hh
    omega
  obtain ⟨i,hi,h⟩ := slow_increase F hv
  let L := (endpoint m)^[i] K
  have he : (endpoint m)^[i+1] K = endpoint m L := Function.iterate_succ_apply' ..
  refine ⟨L,endpoints m K (Nat.zero_le i),he.ge.trans ((endpoints m K hi).trans hN.le),?_⟩
  have hh : F (i+1) = F i + mass (medium d L (endpoint m L)) N := by
    dsimp only [F]
    rw [he,← band_mass (K:=L) (M:=endpoint m L) (Nat.le_add_right ..)]
  rw [hh] at h
  change _ ≤ F i
  omega

theorem find_cut (m : ℕ → ℕ) (hk : 0 < K) (hkp : 2*p ≤ K)
    (ht : 2*p < 2^t) (hN : extent m K t = N)
    (hp : ∀ j < N, 0 < d j) (hd : mass d N ≤ p*N) :
    ∃ L M h, K ≤ L ∧ L ≤ M ∧ M ≤ N ∧ m L+2 ≤ h ∧ h+(m L+2) < N ∧ Good d N L M h ∧
      PassRight (credit d N L M) (penalty d N L M (m L)) N h ∧
      PassLeft (credit d N L M) (penalty d N L M (m L)) h := by
  obtain ⟨L,hl,hm,hb⟩ := find_band m hk hkp ht hN hp hd
  have h₀ : 0 < L := hk.trans_le hl
  have h₁ : L ≤ endpoint m L := Nat.le_add_right ..
  have h₂ : 100*((m L+2)*L)*(p+1) ≤ endpoint m L :=
    (Nat.mul_le_mul_left _ (show p+1 ≤ L+1 by omega)).trans (Nat.le_add_left ..)
  obtain ⟨h,hs⟩ := weighted_cut h₀ h₁ hm h₂ (half_small h₀ (by omega) hp hd) hd hb
  exact ⟨L,endpoint m L,h,hl,h₁,hm,hs⟩

end ShortGCD.Deterministic.Initialization
