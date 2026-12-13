module

public import ShortGCD.Modulus.Divisors

@[expose] public section

/-! # Coprime numerators on subintervals of a fixed grid

Elementary inclusion-exclusion, including a discrepancy estimate and
a lower bound for the density in terms of the number of distinct primes.
-/

open Finset Filter Real
open scoped Classical

namespace ShortGCD.Modulus.Sieve

noncomputable def sift (s : Finset ℕ) (x y : ℝ) :=
  (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => ∀ p ∈ s, ¬ p ∣ n)

noncomputable def density (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s, (1 - 1 / (p : ℝ))

variable {s : Finset ℕ} {x y : ℝ} {n p : ℕ}

lemma mem (hx : 0 ≤ x) (hy : 0 ≤ y) :
    n ∈ sift s x y ↔ (x < n ∧ n ≤ y) ∧ ∀ p ∈ s, ¬ p ∣ n := by
  simp only [sift, mem_filter, mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff hy]

lemma coprime (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p ∈ sift n.primeFactors x y ↔ (x < p ∧ p ≤ y) ∧ n.Coprime p := by
  rw [mem hx hy]
  refine and_congr_right (fun _ => ⟨fun h => ?_, fun h q hq => ?_⟩)
  · exact Nat.coprime_of_dvd fun q hq hqn => h q (Nat.mem_primeFactors.2 ⟨hq, hqn, hn.ne'⟩)
  · exact fun hdvd => Nat.not_coprime_of_dvd_of_dvd
      (Nat.prime_of_mem_primeFactors hq).one_lt (Nat.dvd_of_mem_primeFactors hq) hdvd h

lemma split (hs : ∀ q ∈ s, Nat.Prime q) (hp : Nat.Prime p) (hps : p ∉ s)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (sift (insert p s) x y).card + (sift s (x / p) (y / p)).card = (sift s x y).card := by
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hm (a : ℕ) : a ∈ sift s (x / p) (y / p) ↔ p * a ∈ sift s x y := by
    rw [mem (div_nonneg hx hpos.le) (div_nonneg hy hpos.le), mem hx hy,
      div_lt_iff₀ hpos, le_div_iff₀ hpos, Nat.cast_mul, mul_comm (p : ℝ)]
    refine and_congr_right (fun _ => ⟨fun h q hq hdvd => ?_, fun h q hq hdvd => ?_⟩)
    · rcases (hs q hq).dvd_mul.1 hdvd with hqp | hqa
      · exact hps ((hp.dvd_iff_eq (hs q hq).ne_one).1 hqp ▸ hq)
      · exact h q hq hqa
    · exact h q hq (dvd_mul_of_dvd_right hdvd p)
  have he : sift (insert p s) x y = (sift s x y).filter (fun a => ¬ p ∣ a) := by
    ext a
    simp only [mem hx hy, mem_filter, forall_mem_insert]
    tauto
  have hd : (sift s (x / p) (y / p)).card = ((sift s x y).filter (fun a => p ∣ a)).card := by
    refine card_bij (fun a _ => p * a) ?_ ?_ ?_
    · exact fun a ha => mem_filter.2 ⟨(hm a).1 ha, dvd_mul_right p a⟩
    · exact fun _ _ _ _ heq => mul_left_cancel₀ hp.ne_zero heq
    · intro a ha
      obtain ⟨ha', b, rfl⟩ := mem_filter.1 ha
      exact ⟨b, (hm b).2 ha', rfl⟩
  rw [he, hd, add_comm]
  exact card_filter_add_card_filter_not _

/-- A real interval of length y − x contains its expected count of survivors
up to an additive error bounded by the number of subsets of the primes. -/
theorem discrepancy (hs : ∀ q ∈ s, Nat.Prime q) (hx : 0 ≤ x) (hxy : x ≤ y) :
    |((sift s x y).card : ℝ) - (y - x) * density s| ≤ 2 ^ s.card := by
  induction s using Finset.induction_on generalizing x y with
  | empty =>
    have hy := hx.trans hxy
    simp only [sift, notMem_empty, false_implies, implies_true, filter_true,
      Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono hxy), density, prod_empty, card_empty, pow_zero]
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le hx, Nat.floor_le hy, Nat.lt_floor_add_one x, Nat.lt_floor_add_one y]
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have ha := ih hs' hx hxy
    have hb := ih hs' (div_nonneg hx hp0.le) (div_le_div_of_nonneg_right hxy hp0.le)
    have hsplit := split hs' hp hps hx (hx.trans hxy)
    have hD : density (insert p s) = (1 - 1 / (p : ℝ)) * density s := prod_insert hps
    have hid :
        ((sift (insert p s) x y).card : ℝ) - (y - x) * density (insert p s) =
        ((sift s x y).card - (y - x) * density s) -
          ((sift s (x / p) (y / p)).card - (y / p - x / p) * density s) := by
      rw [← hsplit, Nat.cast_add, hD]; ring
    rw [hid, card_insert_of_notMem hps, pow_succ, mul_two]
    exact (abs_sub _ _).trans (add_le_add ha hb)

/-- The j-th smallest prime is at least j+1. Multiplying the resulting
lower bounds for (p−1)/p gives the telescoping product 1/(k+1). -/
lemma density_ge (hs : ∀ q ∈ s, Nat.Prime q) :
    1 / ((s.card : ℝ) + 1) ≤ density s := by
  induction s using Finset.induction_on_max with
  | empty => simp [density]
  | insert p s hmax ih =>
    have hp := hs p (mem_insert_self _ _)
    have hps : p ∉ s := fun h => lt_irrefl _ (hmax p h)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hsub : s ⊆ Ico 2 p := fun q hq => mem_Ico.2 ⟨(hs' q hq).two_le, hmax q hq⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have hmin : (s.card : ℝ) + 2 ≤ p := by
      have := hp.two_le
      exact_mod_cast (show s.card + 2 ≤ p by omega)
    have hfac : 1 - 1 / ((s.card : ℝ) + 2) ≤ 1 - 1 / (p : ℝ) :=
      sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hmin) _
    have hpos : 0 ≤ 1 - 1 / ((s.card : ℝ) + 2) :=
      sub_nonneg.2 ((div_le_iff₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) s.card]))
    rw [card_insert_of_notMem hps, Nat.cast_add, Nat.cast_one,
      show density (insert p s) = (1 - 1 / (p : ℝ)) * density s from prod_insert hps]
    calc 1 / ((s.card : ℝ) + 1 + 1)
        = (1 - 1 / ((s.card : ℝ) + 2)) * (1 / ((s.card : ℝ) + 1)) := by field_simp; ring
      _ ≤ _ := mul_le_mul hfac (ih hs') (by positivity) (hpos.trans hfac)

lemma primes_le_log (hn : 0 < n) :
    (n.primeFactors.card : ℝ) ≤ log n / log 2 := by
  have hm : 2 ^ n.primeFactors.card ≤ n := by
    refine le_trans ?_ (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _))
    simpa only [prod_const] using
      (Finset.prod_le_prod (s := n.primeFactors) (f := fun _ => 2) (g := fun i => i)
        (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le))
  have hlog := log_le_log (by positivity) (show (2 : ℝ) ^ n.primeFactors.card ≤ n by exact_mod_cast hm)
  rw [log_pow] at hlog
  exact (le_div_iff₀ (log_pos (by norm_num))).2 hlog

lemma subsets_le_divisors (hn : 0 < n) : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn.ne', ← prod_const]
  apply Finset.prod_le_prod
  intro p hp
  have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
    (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- A lower bound for the number of integers in any nonnegative interval
that are coprime to the prescribed denominator. -/
theorem lower (hn : 0 < n) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) / (log n / log 2 + 1) - n.divisors.card ≤ (sift n.primeFactors x y).card := by
  have hpr : ∀ p ∈ n.primeFactors, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  have hd : 1 / (log n / log 2 + 1) ≤ density n.primeFactors :=
    (one_div_le_one_div_of_le (by positivity) (add_le_add_left (primes_le_log hn) 1)).trans (density_ge hpr)
  have he := mul_le_mul_of_nonneg_left hd (sub_nonneg.2 hxy)
  rw [← mul_div_assoc, mul_one] at he
  have hf : (2 : ℝ) ^ n.primeFactors.card ≤ n.divisors.card := by exact_mod_cast subsets_le_divisors hn
  have := (abs_le.1 (discrepancy hpr hx hxy)).1
  linarith

end ShortGCD.Modulus.Sieve
