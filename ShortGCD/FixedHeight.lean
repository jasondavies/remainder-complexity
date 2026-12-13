module

public import ShortGCD.FixedPrepare

@[expose] public section

/-! # Separation of small combinations of Euclidean values

A direct two-coordinate descent proves the separation estimate without
any theorems on continued fractions. The weights in `height` keep the
coefficients under control when passing to the next pair.
-/

noncomputable section

namespace ShortGCD.FixedRegister

structure Descent (V : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < V i
  lt : ∀ i, V (i+1) < V i
  step : ∀ i, ∃ q : ℕ, 0 < q ∧ V i = q*V (i+1) + V (i+2)

variable {V : ℕ → ℝ} {i j k a b : ℕ} {C T R : ℝ}

namespace Descent

variable (D : Descent V)
include D

theorem anti : StrictAnti V := strictAnti_nat_of_succ_lt D.lt

theorem twice (i : ℕ) : 2 * V (i+2) < V i := by
  obtain ⟨q,hq,he⟩ := D.step i
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  linarith [D.lt (i+1),mul_le_mul_of_nonneg_right hp (D.pos (i+1)).le]

theorem geometric (i n : ℕ) : 2^n * V (i+2*n) ≤ V i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (D.twice _).le (by positivity)).trans ih

/-- The positive sum `u Vᵢ + v Vᵢ₊₁` and the crossed quantity `v a + u b`
are both invariant when subtracting Euclidean quotients from the two
columns. They exclude nonzero coefficients on both sides at the last pair. -/
theorem height (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hab : 0 < a+b)
    (ht : V (i+n) * (v*a + u*b) < u*V i + v*V (i+1)) :
    V (i+n+1) ≤ |(a:ℝ)*V i - b*V (i+1)| := by
  induction n generalizing i a b u v with
  | zero =>
    simp only [Nat.add_zero] at ht ⊢
    by_cases ha : a = 0
    · have hb : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      rw [ha,Nat.cast_zero,zero_mul,zero_sub,abs_neg,abs_of_nonneg (by have := D.pos (i+1); positivity)]
      exact le_mul_of_one_le_left (D.pos _).le hb
    by_cases hb : b = 0
    · have ha' : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      rw [hb,Nat.cast_zero,zero_mul,sub_zero,abs_of_nonneg (by have := D.pos i; positivity)]
      exact (D.lt i).le.trans (le_mul_of_one_le_left (D.pos _).le ha')
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    exfalso
    have h1 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hv ha') (D.pos i).le
    have h2 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu hb') (D.pos i).le
    linarith [mul_le_mul_of_nonneg_left (D.lt i).le hv]
  | succ n ih =>
    obtain ⟨q,hq,he⟩ := D.step i
    by_cases h : b ≤ q*a
    · have ha : (1:ℝ) ≤ a := by
        have ha : 1 ≤ a := by
          by_contra! hn
          have ha0 : a = 0 := by omega
          rw [ha0,mul_zero] at h
          omega
        exact_mod_cast ha
      have hb : (b:ℝ) ≤ q*(a:ℝ) := by exact_mod_cast h
      refine le_trans (D.anti.antitone (show i+2 ≤ i+n.succ+1 by omega))
        (le_trans ?_ (le_abs_self _))
      rw [he]
      linarith [mul_le_mul_of_nonneg_right hb (D.pos (i+1)).le,
        le_mul_of_one_le_left (D.pos (i+2)).le ha]
    have hab' : 0 < b-q*a+a := by omega
    have hsub : ((b-q*a:ℕ):ℝ) = (b:ℝ)-q*a := by rw [Nat.cast_sub (by omega),Nat.cast_mul]
    have ht' : V (i+1+n) * (u*(↑(b-q*a:ℕ):ℝ)+(u*q+v)*a) <
        (u*q+v)*V (i+1) + u*V (i+1+1) := by
      rw [Nat.add_right_comm,Nat.add_assoc,hsub]
      rw [he] at ht
      linarith
    have ih' := ih (by positivity) hu hab' ht'
    rw [hsub] at ih'
    rw [show i+n.succ+1 = i+1+n+1 by omega,he]
    convert ih' using 1
    rw [← abs_neg]
    congr 1
    ring


theorem consecutive (hik : i ≤ k) (hab : 0 < a+b) (hsmall : (b:ℝ)*V k < V i) :
    V (k+1) ≤ |(a:ℝ)*V i - b*V (i+1)| := by
  rw [← Nat.add_sub_of_le hik]
  exact D.height (u:=1) (v:=0) _ (by norm_num) (by norm_num) hab
    (by rw [Nat.add_sub_of_le hik]; simpa [mul_comm] using hsmall)

/-- Separation for any two distinct indices in a triple of consecutive values.
Only the coefficient of the smaller value needs a bound. -/
theorem local_gap {l : ℕ} (hil : i < l) (hl : l ≤ i+2) (hlk : l ≤ k)
    (ha : 0 < a) (hsmall : (b:ℝ)*V k < V l) :
    V (k+1) ≤ |(a:ℝ)*V i - b*V l| := by
  by_cases h : l = i+1
  · subst l
    exact D.consecutive (by omega) (by omega) (hsmall.trans (D.lt i))
  have hli : l = i+2 := by omega
  subst l
  obtain ⟨q,hq,he⟩ := D.step i
  rw [he]
  by_cases hba : b ≤ a
  · have hcast : (b:ℝ) ≤ a := by exact_mod_cast hba
    have hone : (1:ℝ) ≤ (a:ℝ)*q := by exact_mod_cast (show 1 ≤ a*q by exact Nat.mul_pos ha hq)
    refine (D.anti.antitone (show i+1 ≤ k+1 by omega)).trans (le_trans ?_ (le_abs_self _))
    linarith [mul_le_mul_of_nonneg_right hcast (D.pos (i+2)).le,
      le_mul_of_one_le_left (D.pos (i+1)).le hone]
  have he' : (a:ℝ)*(q*V (i+1)+V (i+2))-b*V (i+2) =
      ↑(a*q)*V (i+1)-↑(b-a:ℕ)*V (i+1+1) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [he']
  exact D.consecutive (by omega) (by omega) ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le b a)) (D.pos k).le).trans_lt (hsmall.trans (D.lt (i+1))))


/-- Locate C between two terms, leaving two older terms available. -/
theorem locate (hp : 0 < C) (hle : C ≤ V 2) :
    ∃ i, V (i+3) < C ∧ C ≤ V (i+2) := by
  have hex : ∃ j, V (j+3) < C := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (V 3 / C) (by norm_num : (1:ℝ)<2)
    have ht : 2^n * V (3+2*n) ≤ V 3 := D.geometric 3 n
    refine ⟨2*n,?_⟩
    rw [Nat.add_comm]
    exact lt_of_mul_lt_mul_left (ht.trans_lt (by
      exact (div_lt_iff₀ hp).mp hn)) (by positivity)
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  cases he : Nat.find hex with
  | zero => exact hle
  | succ i =>
    have hn := Nat.find_min hex (m:=i) (by omega)
    exact le_of_not_gt hn

/-- For two candidates at a common scale the height loss is at most
the coefficient exponent plus two local logarithmic gaps. -/
theorem separation {r l j : ℕ} (hT : 1 ≤ T)
    (h₀ : V (i+3) < C) (h₁ : C ≤ V (i+2))
    (hs : ∀ k, i ≤ k → k ≤ i+3+2*r → V k ≤ T*V (k+1))
    (hij : i ≤ j) (hjl : j < l) (hli : l ≤ i+2)
    (ha : 0 < a) (hb : (b:ℝ) ≤ 2^r) :
    C ≤ (2^r * T^2) * |(a:ℝ)*V j - b*V l| := by
  have hex : ∃ k : ℕ, 2^r * V k < C :=
    ⟨_,(D.geometric (i+3) r).trans_lt h₀⟩
  let k := Nat.find hex
  have hk : 2^r * V k < C := Nat.find_spec hex
  have hkl : i+2 < k := by
    apply D.anti.lt_iff_gt.mp
    exact (le_mul_of_one_le_left (D.pos k).le (one_le_pow₀ (n := r) (by norm_num : (1:ℝ) ≤ 2))).trans_lt (hk.trans_le h₁)
  have hku : k ≤ i+3+2*r := Nat.find_min' hex ((D.geometric (i+3) r).trans_lt h₀)
  have hp : C ≤ 2^r * V (k-1) := le_of_not_gt (Nat.find_min hex (by change k-1 < k; omega))
  have hs' : V (k-1) ≤ T^2 * V (k+1) := by
    have h := hs (k-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    rw [sq,mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (hs k (by omega) hku) (by linarith))
  have hlt : (b:ℝ)*V k < V l := ((mul_le_mul_of_nonneg_right hb (D.pos k).le).trans_lt
    hk).trans_le (h₁.trans (D.anti.antitone hli))
  have hgap := D.local_gap hjl (by omega) (by omega : l ≤ k) ha hlt
  rw [mul_assoc]
  exact hp.trans (mul_le_mul_of_nonneg_left (hs'.trans
    (mul_le_mul_of_nonneg_left hgap (sq_nonneg T))) (by positivity))

end Descent

end ShortGCD.FixedRegister
