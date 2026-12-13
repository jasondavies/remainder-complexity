module

public import ShortGCD.Depth.Table
public import ShortGCD.Depth.Lower

@[expose] public section

/-! # Explicit logarithmic thresholds for the depth bounds -/

namespace ShortGCD.ClosureDepth

open Real

namespace Fast

/-- The positive root above one of the bit-capacity recurrence. -/
theorem root : ∃ r : ℝ, 1.46557 ≤ r ∧ r ≤ 1.46558 ∧ r^3 = r^2+1 := by
  let f (s : ℝ) := s^3 - s^2
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨r, ⟨hl,hu⟩, he⟩ := intermediate_value_Icc (by norm_num : (1.46557:ℝ) ≤ 1.46558)
    hf.continuousOn (show (1:ℝ) ∈ Set.Icc (f 1.46557) (f 1.46558) by
      constructor <;> norm_num [f])
  exact ⟨r, hl, hu, sub_eq_iff_eq_add'.mp he⟩

variable {r : ℝ}

theorem capacity (hr : 1 < r) (he : r^3 = r^2+1) (k : ℕ) : r^k ≤ bits k * r^2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hp : 0 < r := by linarith
    by_cases hk : k < 3
    · have hb : bits k = 1 := by interval_cases k <;> rfl
      rw [hb, Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hr.le (by omega)
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = i+3 := ⟨k-3, by omega⟩
    rw [bits, Nat.cast_add, pow_add, he, mul_add, mul_one, ← pow_add, add_mul]
    exact add_le_add (ih (i+2) (by omega)) (ih i (by omega))

noncomputable def budget (r : ℝ) (N : ℕ) := ⌈logb r (logb 2 N)⌉₊ + 2

theorem budget_spec (hr : 1 < r) (he : r^3 = r^2+1) (N : ℕ) (hn : 2 ≤ N) :
    N < R (budget r N) * R (budget r N) := by
  let k := ⌈logb r (logb 2 N)⌉₊
  have hp : 0 < r := by linarith
  have hN : 1 < (N:ℝ) := by exact_mod_cast hn
  have ht : 0 < logb 2 N := logb_pos (by norm_num) hN
  have hl : logb 2 N ≤ r^k := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow hr ht]
    exact Nat.le_ceil _
  have hu : r^k ≤ bits (k+2) := by
    apply le_of_mul_le_mul_right _ (show 0 < r^2 by positivity)
    rw [← pow_add]
    exact capacity hr he _
  have hv := hl.trans hu
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast] at hv
  have hR : N ≤ R (budget r N) := by
    unfold R budget
    exact_mod_cast hv
  exact hR.trans_lt (by nlinarith)

end Fast

theorem Pell.log_bound (N : ℕ) (hN : 4096 ≤ N) :
    ∃ a b : ℕ, 1 ≤ b ∧ b < a ∧ a ≤ N ∧ logb 3 (logb 2 N / 12) < depth a b := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h : (12:ℝ) ≤ logb 2 N := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hp]
    norm_num
    exact_mod_cast hN
  let x := logb 2 N / 12
  have hx : 1 ≤ x := by unfold x; linarith
  have hx' : 0 < x := by linarith
  let j := ⌊logb 3 x⌋₊
  have hj : (j:ℝ) ≤ logb 3 x := Nat.floor_le (logb_nonneg (by norm_num) hx)
  rw [Real.le_logb_iff_rpow_le (by norm_num) hx', Real.rpow_natCast] at hj
  have hu : ((5 + 7 * 3^j : ℕ) : ℝ) ≤ logb 2 N := by
    have hn : (1:ℝ) ≤ 3^j := one_le_pow₀ (by norm_num)
    push_cast
    unfold x at hj
    linarith
  rw [Real.le_logb_iff_rpow_le (by norm_num) hp, Real.rpow_natCast] at hu
  have hN' : 15 * Pell.threshold j ≤ N := by
    have hpow : 2^(5 + 7*3^j) ≤ N := by exact_mod_cast hu
    rw [pow_add, pow_mul] at hpow
    change 32 * 128^(3^j) ≤ N at hpow
    unfold Pell.threshold
    omega
  obtain ⟨a,b,hl,hm,hb,hd⟩ := Pell.worst _ _ hN'
  exact ⟨a,b,hl,hm,hb,(Nat.lt_floor_add_one (logb 3 x)).trans_le
    (by exact_mod_cast (show j+1 ≤ depth a b from hd))⟩

/-- The pointwise upper bound depends only on the first input. -/
theorem pointwise_bound {r : ℝ} (hr : 1 < r) (he : r^3 = r^2+1)
    (a b : ℕ) (ha : 2 ≤ a) :
    depth a b ≤ ⌈logb r (logb 2 a)⌉₊ + 5 :=
  Fast.gcd b (Fast.budget_spec hr he a ha) (by omega)

/-- Read two inputs in order from a binary table. -/
def coords (a b : ℕ) : Bool → ℕ
  | false => a
  | true => b

def GcdTable (N : ℕ) (t : Lookup Bool) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a ≤ N → b ≤ N → t.eval (coords a b) = Nat.gcd a b

lemma stage_comm (a b : ℤ) (k : ℕ) : stage a b k = stage b a k := by
  induction k with
  | zero =>
    ext z
    simp only [stage, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  | succ j ih => simp only [stage, ih]

/-- Logical tests do not permit an output to evade pointwise closure depth. -/
theorem GcdTable.lower {N a b : ℕ} {t : Lookup Bool} (ht : GcdTable N t)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hua : a ≤ N) (hub : b ≤ N) :
    depth a b ≤ t.arithDepth := by
  obtain ⟨i,s,hs,he⟩ := t.leaf_witness (coords a b)
  rw [ht a b ha hb hua hub] at he
  apply Nat.sInf_le
  simp only [Set.mem_ofPred_eq, Int.gcd_natCast_natCast]
  rw [← he]
  apply stage_mono _ _ hs
  cases i with
  | false => exact s.mem_stage a b
  | true => rw [stage_comm]; exact s.mem_stage b a

theorem finite_table (N : ℕ) {k : ℕ} (hk : N < Fast.R k * Fast.R k) :
    ∃ t : Lookup Bool, GcdTable N t ∧ t.arithDepth ≤ k+4 := by
  classical
  let S := Finset.image₂ coords (Finset.Icc 1 N) (Finset.Icc 1 N)
  let f (x : Bool → ℕ) := Nat.gcd (x false) (x true)
  have hx (x) (h : x ∈ S) (i : Bool) : 1 ≤ x i ∧ x i ≤ N := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_image₂.mp h
    cases i
    · exact Finset.mem_Icc.mp ha
    · exact Finset.mem_Icc.mp hb
  obtain ⟨t,ht,he⟩ := Fast.divisors S f hk (fun x h i => (hx x h i).2)
    (fun x h => ⟨false, (hx x h false).1, Nat.gcd_dvd_left _ _⟩)
  refine ⟨t, ?_, ht⟩
  intro a b ha hb ua ub
  exact he (coords a b)
    (Finset.mem_image₂.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha,ua⟩,b, Finset.mem_Icc.mpr ⟨hb,ub⟩,rfl⟩)

/-- Both quantitative bounds for the arithmetic depth of a single term on
the entire positive square. The lower bound uses only one input in the square. -/
theorem table_bounds {r : ℝ} (hr : 1 < r) (he : r^3 = r^2+1)
    (N : ℕ) (hN : 4096 ≤ N) :
    (∃ t : Lookup Bool, GcdTable N t ∧ t.arithDepth ≤ ⌈logb r (logb 2 N)⌉₊ + 6) ∧
    (∀ t : Lookup Bool, GcdTable N t → logb 3 (logb 2 N / 12) < t.arithDepth) := by
  constructor
  · exact finite_table _ (Fast.budget_spec hr he N (by omega))
  · intro t ht
    obtain ⟨a,b,hb,hle,ha,hd⟩ := Pell.log_bound N hN
    exact hd.trans_le (by exact_mod_cast (ht.lower (by omega : 1 ≤ a) hb ha (by omega)))

end ShortGCD.ClosureDepth
