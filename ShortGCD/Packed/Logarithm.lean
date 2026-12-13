module

public import ShortGCD.Packed.Prime
public import ShortGCD.Packed.Indicator

@[expose] public section

/-! # Adding logarithms by reduction modulo T^e

There is a separate integer weight for each prime. The rational
approximations only enter the choice of constants. The computation
itself uses natural numbers.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset Polynomial

variable {p T e c P x : ℕ} {s : Finset ℕ}

theorem Pool.squarefree (h : Pool P s) : Squarefree (modulus s) := by
  refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    fun p hp => (h.prime p hp).squarefree
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (h.prime p hp) (h.prime q hq)).mpr hpq

theorem Pool.dvd (_h : Pool P s) (hp : p ∈ s) : p ∣ modulus s :=
  dvd_prod_of_mem (fun p : ℕ => p) hp

theorem Pool.gcd_prod (h : Pool P s) (x : ℕ) :
    (modulus s).gcd x = ∏ p ∈ s with p ∣ x, p := by
  have hf : (modulus s).primeFactors = s := Nat.primeFactors_prod h.prime
  have hg := Nat.gcd_pos_of_pos_left x h.pos
  have he : ((modulus s).gcd x).primeFactors = s.filter (· ∣ x) := by
    ext p
    have hi : p ∈ s ↔ p.Prime ∧ p ∣ modulus s := by
      simpa only [hf] using (Nat.mem_primeFactors_of_ne_zero (p:=p) h.pos.ne')
    rw [mem_filter, hi, Nat.mem_primeFactors_of_ne_zero hg.ne', Nat.dvd_gcd_iff]
    tauto
  have hs := h.squarefree.squarefree_of_dvd (Nat.gcd_dvd_left _ x)
  exact (Nat.prod_primeFactors_of_squarefree hs).symm.trans (by rw [he])

theorem Pool.log_gcd (h : Pool P s) (x : ℕ) :
    Real.log ((modulus s).gcd x) = ∑ p ∈ s with p ∣ x, Real.log p := by
  rw [h.gcd_prod, Nat.cast_prod, Real.log_prod]
  exact fun p hp => by exact_mod_cast (h.prime p (mem_filter.mp hp).1).ne_zero

theorem Pool.log_bound (h : Pool P s) (x : ℕ) :
    Real.log ((modulus s).gcd x) ≤ (P^2:ℕ) := by
  have h₁ := Nat.gcd_le_left x h.pos
  apply (Real.log_le_log (by exact_mod_cast Nat.gcd_pos_of_pos_left x h.pos)
    (show (↑((modulus s).gcd x):ℝ) ≤ 2^(P^2) by exact_mod_cast h₁.trans h.bound)).trans
  rw [Real.log_pow]
  simpa [show (2:ℝ)-1 = 1 by norm_num] using mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
    (by positivity : (0:ℝ) ≤ ↑(P^2:ℕ))

def weight (c e p : ℕ) := ⌊(p:ℝ)^e * Real.log p / c⌋₊

def logs (s : Finset ℕ) (c e : ℕ) :=
  ∑ p ∈ s, weighted (modulus s) e p (weight c e p)

def code (s : Finset ℕ) (c e x : ℕ) :=
  ∑ p ∈ s with p ∣ x, (modulus s / p)^e * weight c e p

theorem Pool.code_mod (h : Pool P s) (he : 0 < e) (x c : ℕ) :
    (logs s c e).eval x ≡ code s c e x [MOD (modulus s)^e] := by
  rw [logs,eval_finsetSum,code,sum_filter]
  exact Nat.ModEq.sum fun p hp => weighted_mod (h.prime p hp) he (h.dvd hp) x _

lemma weight_le (hp : p.Prime) (hc : p ≤ c) (e : ℕ) : weight c e p ≤ p^e := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hc' : (0:ℝ) < c := hp'.trans_le (by exact_mod_cast hc)
  have h₁ : Real.log p ≤ c := by
    linarith [Real.log_le_sub_one_of_pos hp', (show (p:ℝ) ≤ c by exact_mod_cast hc)]
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ hc',Nat.cast_pow]
  gcongr

lemma compare_weight (hp : p.Prime) (hc : 0 < c) (hd : p ∣ T)
    (ht : 0 < T) (e : ℕ) :
    let x : ℝ := c * (↑((T/p)^e * weight c e p) : ℝ) / ↑(T^e:ℕ)
    x ≤ Real.log p ∧ Real.log p ≤ x + c/(2:ℝ)^e := by
  let w := weight c e p
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpp : (0:ℝ) < p := by linarith
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have htp : (0:ℝ) < ↑(T/p:ℕ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd ht hd) hp.pos
  have h₁ : (w:ℝ)*c ≤ (p:ℝ)^e * Real.log p := by
    have : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    exact (le_div_iff₀ hc').mp (Nat.floor_le (by positivity))
  have h₂ : (p:ℝ)^e * Real.log p ≤ ((w:ℝ)+1)*c := by
    exact ((div_lt_iff₀ hc').mp (Nat.lt_floor_add_one _)).le
  have hq : (↑(T/p:ℕ):ℝ)^e * p^e = ↑(T^e:ℕ) := by
    exact_mod_cast (show (T/p)^e * p^e = T^e by rw [← mul_pow,Nat.div_mul_cancel hd])
  have he : (c:ℝ) * (↑((T/p)^e * weight c e p) : ℝ) / ↑(T^e:ℕ) =
      c * (w:ℝ) / (p:ℝ)^e := by
    rw [← hq, Nat.cast_mul, Nat.cast_pow]
    change _ * (_ * (w:ℝ)) / _ = _
    field_simp
  dsimp only
  rw [he]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · have hm : (c:ℝ)/(p:ℝ)^e ≤ c/(2:ℝ)^e := by gcongr
    apply le_trans _ (add_le_add (le_refl _) hm)
    rw [← add_div,le_div_iff₀ (by positivity)]
    linarith


theorem Pool.log_estimate (h : Pool P s) (hc : 0 < c) (e x : ℕ) :
    let z := (c:ℝ) * code s c e x / (↑((modulus s)^e:ℕ):ℝ)
    let y := Real.log ((modulus s).gcd x)
    z ≤ y ∧ y ≤ z + P * (c/(2:ℝ)^e) := by
  let u := s.filter (· ∣ x)
  let f (p : ℕ) := (c:ℝ) * ↑((modulus s / p)^e * weight c e p) / ↑((modulus s)^e:ℕ)
  have he : (c:ℝ) * code s c e x / ↑((modulus s)^e:ℕ) = ∑ p ∈ u, f p := by
    rw [code, Nat.cast_sum,mul_sum,sum_div]
  have hh (p : ℕ) (hp : p ∈ u) :
      f p ≤ Real.log p ∧ Real.log p ≤ f p + c/(2:ℝ)^e :=
    compare_weight (h.prime p (mem_filter.mp hp).1) hc
      (h.dvd (mem_filter.mp hp).1) h.pos e
  dsimp only
  rw [he,h.log_gcd]
  constructor
  · exact sum_le_sum fun p hp => (hh p hp).1
  · have h' : (#u:ℝ) ≤ (P:ℝ) := by
      exact_mod_cast (card_le_card (filter_subset _ _)).trans h.size
    apply le_trans (sum_le_sum (s:=u) (g:=fun p => f p + c/(2:ℝ)^e) fun p hp => (hh p hp).2)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    gcongr

/-- Set the scale and precision to leave room for exact recovery. -/
def scale (P : ℕ) := 2*P^2

def precision (P : ℕ) := 4*P^2

theorem Pool.unwrap (h : Pool P s) (hp : 2 ≤ P) (x : ℕ) :
    (logs s (scale P) (precision P)).eval x % (modulus s)^precision P =
      code s (scale P) (precision P) x := by
  let e := precision P
  have he : 0 < e := by unfold e precision; positivity
  have hc : 0 < scale P := by unfold scale; positivity
  have hl := (h.log_estimate hc e x).1.trans (h.log_bound x)
  have hz : (0:ℝ) < ↑((modulus s)^e:ℕ) := by exact_mod_cast pow_pos h.pos e
  have h₁ : (↑(P^2:ℕ):ℝ) < scale P := by
    exact_mod_cast (by unfold scale; nlinarith : P^2 < scale P)
  have h₂ := (div_lt_iff₀ hz).mp (hl.trans_lt h₁)
  have h₃ := lt_of_mul_lt_mul_left h₂ (by positivity)
  exact Eq.trans (h.code_mod he x (scale P)) (Nat.mod_eq_of_lt (by exact_mod_cast h₃))

theorem accuracy (hp : 2 ≤ P) :
    (2:ℝ)^(P^2) * (P * (scale P / (2:ℝ)^precision P)) ≤ 1/8 := by
  have h₁ : 2^(P^2) * (P*scale P) * 8 ≤ 2^precision P := by
    calc
      _ = 2^(P^2) * P^3 * 2^4 := by unfold scale; ring
      _ ≤ 2^(P^2) * (2^P)^3 * 2^4 := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      _ ≤ _ := by
        rw [← pow_mul,← pow_add, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        unfold precision
        nlinarith
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast h₁

theorem Pool.precise (h : Pool P s) (hp : 2 ≤ P) (x : ℕ) :
    let z := (scale P:ℝ) * code s (scale P) (precision P) x / ↑((modulus s)^precision P:ℕ)
    let F := (modulus s).gcd x
    z ≤ Real.log F ∧ F * (Real.log F - z) ≤ 1/8 := by
  have hc : 0 < scale P := by unfold scale; positivity
  obtain ⟨h₁,h₂⟩ := h.log_estimate hc (precision P) x
  refine ⟨h₁,?_⟩
  apply le_trans _ (accuracy hp)
  have hg : (↑((modulus s).gcd x):ℝ) ≤ 2^(P^2) := by
    exact_mod_cast (Nat.gcd_le_left x h.pos).trans h.bound
  exact mul_le_mul hg (by linarith) (sub_nonneg.mpr h₁) (by positivity)

end ShortGCD.Packed
