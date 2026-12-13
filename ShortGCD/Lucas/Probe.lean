module

public import ShortGCD.Lucas.Reflection

@[expose] public section

/-! # Recognizing an admissible doubling of a gap

The first pair has indices N,N-1 and the second N-k,N-k-1.
The test either recovers the pair at N-2k or certifies N ≤ 2k+2.
We only need this dichotomy when k is even and 3k+4 ≤ 2N.
The proof works with total remainder. The eventual program guards
every remainder whose divisor might vanish.
-/

namespace ShortGCD.Lucas

variable {c g i j k m n r s t x y z : ℕ}

def pair (c n : ℕ) := (U c n,U c (n-1))

def jump (a p : ℕ × ℕ) :=
  let z := p.1 % (a.1 % p.1)
  (z,(a.2 % p.1) % z)

def Accept (a p : ℕ × ℕ) :=
  p.2 < a.1 % p.1 ∧ a.2 % p.1 < p.2 ∧ 0 < (jump a p).2

lemma gap (hc : 0 < c) (hm : 5 ≤ m) (hl : i+2 < m) :
    U c i + U c (m-1) < U c m := by
  have h := sum_le hc (m-2)
  rw [show m-2+1 = m-1 by omega,Nat.sub_add_cancel (by omega)] at h
  have h' := strict hc (show 3 ≤ m-2 by omega) (show i < m-2 by omega)
  omega

lemma past (hc : 0 < c) (hm : 5 ≤ m) (hr : 0 < r) (hl : r+2 ≤ m) :
    ¬ Accept (pair c (2*m+r)) (pair c m) := by
  rintro ⟨h₁,h₂,h₃⟩
  simp only [pair,jump,show 2*m+r-1 = 2*m+(r-1) by omega] at h₁ h₂ h₃
  rcases sign (U c m) m with hs|hs
  · have e := translate c r (show 0 < m by omega)
    rw [hs,one_mul] at e
    rw [mod_pos e (strict hc (by omega) (by omega))] at h₁
    exact (not_lt_of_ge (mono hc (by omega))) h₁
  have e := translate c (r-1) (show 0 < m by omega)
  rw [hs,neg_one_mul] at e
  by_cases hz : r-1 = 0
  · rw [hz,zero,Nat.cast_zero,neg_zero] at e
    rw [hz,mod_zero e,Nat.zero_mod] at h₃
    omega
  rw [mod_neg e (pos hc (by omega)) (mono hc (by omega))] at h₂
  have := gap hc hm (show r-1+2 < m by omega)
  omega

lemma direct (hc : 0 < c) (hk : 4 ≤ k) (he : Even k) (hl : k < m) :
    (jump (pair c (m+k)) (pair c m) =
      (U c (m-k),U c (m-k+1) % U c (m-k))) ∧
    (Accept (pair c (m+k)) (pair c m) ↔ 0 < U c (m-k+1) % U c (m-k)) := by
  have ha := reflect c hl.le
  have hb := reflect c (show k-1 ≤ m by omega)
  rw [pow_succ,he.neg_one_pow,one_mul,neg_one_mul] at ha
  rw [Nat.sub_add_cancel (by omega),he.neg_one_pow,one_mul,
    show m-(k-1) = m-k+1 by omega] at hb
  have hx := mod_neg ha (pos hc (by omega)) (mono hc (by omega))
  have hy := mod_pos hb (strict hc (by omega) (by omega))
  have h₁ := gap hc (show 5 ≤ m by omega) (show m-k+2 < m by omega)
  have h₂ := strict hc (show 3 ≤ m-1 by omega) (show m-k+1 < m-1 by omega)
  have hz : U c m % (U c m - U c (m-k)) = U c (m-k) := by
    have ht := mono hc (show m-k ≤ m-1 by omega)
    conv_lhs => lhs; rw [show U c m = U c (m-k) + (U c m - U c (m-k)) by omega]
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  simp only [Accept,pair,jump,show m+k-1 = m+(k-1) by omega,hx,hy,hz]
  exact ⟨trivial,⟨fun h => h.2.2,fun h => ⟨by omega,h₂,h⟩⟩⟩

/-- Detecting the boundary does not require knowing c, n or k. -/
theorem probe (hc : 0 < c) (hk : 4 ≤ k) (he : Even k) (hl : 3*k+4 ≤ 2*n) :
    (Accept (pair c n) (pair c (n-k)) →
      2*k+2 ≤ n ∧ jump (pair c n) (pair c (n-k)) = pair c (n-2*k)) ∧
    (¬ Accept (pair c n) (pair c (n-k)) → n ≤ 2*k+2) := by
  rcases lt_trichotomy n (2*k) with h|h|h
  · have hf := past hc (show 5 ≤ n-k by omega) (show 0 < n-2*(n-k) by omega)
      (show n-2*(n-k)+2 ≤ n-k by omega)
    rw [show 2*(n-k)+(n-2*(n-k)) = n by omega] at hf
    exact ⟨fun ha => False.elim (hf ha),fun _ => by omega⟩
  · subst n
    have hx := reflect c (le_refl k)
    simp only [Nat.sub_self,zero,Nat.cast_zero,mul_zero] at hx
    simp only [two_mul,Nat.add_sub_cancel]
    refine ⟨fun ha => ?_,fun _ => by omega⟩
    have h₁ := ha.1
    simp only [pair,mod_zero hx] at h₁
    omega
  obtain ⟨hj,ha⟩ := direct hc hk he (show k < n-k by omega)
  rw [Nat.sub_add_cancel (by omega),show n-k-k = n-2*k by omega] at hj ha
  by_cases hs : 3 ≤ n-2*k
  · have hm := mod_step hc (show 2 ≤ n-2*k-1 by omega)
    rw [show n-2*k-1+2 = n-2*k+1 by omega,Nat.sub_add_cancel (by omega)] at hm
    rw [hm] at hj ha
    exact ⟨fun _ => ⟨by omega,hj⟩,fun hf => False.elim (hf (ha.mpr (pos hc (by omega))))⟩
  refine ⟨fun h' => ?_,fun _ => by omega⟩
  have hw := ha.mp h'
  have h₂ : n-2*k = 2 := by
    by_contra hh
    rw [show n-2*k = 1 by omega,one,Nat.mod_one] at hw
    omega
  rw [h₂,mod_first] at hj hw
  have h₃ : 1 < U c 2 := by
    have := pos hc (show 0 < 2 by decide)
    by_contra hh
    rw [show U c 2 = 1 by omega,Nat.mod_one] at hw
    omega
  rw [Nat.mod_eq_of_lt h₃] at hj
  rw [h₂]
  exact ⟨by omega,by simpa [pair] using hj⟩

end ShortGCD.Lucas
