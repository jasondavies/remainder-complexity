module

public import ShortGCD.Counting.Savings

@[expose] public section

/-! # A simultaneous tradeoff between expression count and joint price
-/

noncomputable section

namespace ShortGCD.Counting

open Finset Real
open scoped Classical


namespace Profile

variable {k n Y : ℕ} {G : Finset Point} {r : ℝ}

def stretch (n k : ℕ) : ℝ := 1 + n/((k:ℝ)+1)

def expense (n k : ℕ) : ℝ :=
  log ((k+2).factorial:ℝ) + (100 + 16*log (stretch n k))*(k+1)

lemma stretch_ge (n k : ℕ) : 1 ≤ stretch n k :=
  le_add_of_nonneg_right (by positivity)

lemma expense_nonneg (n k : ℕ) : 0 ≤ expense n k := by
  have h := log_nonneg (stretch_ge n k)
  have hl : 0 ≤ log ((k+2).factorial:ℝ) :=
    log_nonneg (by exact_mod_cast Nat.factorial_pos _)
  unfold expense
  positivity

lemma extra (n k : ℕ) :
    log ((k+2).factorial:ℝ) + shapeRate (stretch n k)⁻¹ * (k+1) +
      2*(stretch n k)⁻¹*n*log 2 + 2*(k+1)*log 2 ≤ expense n k := by
  have h := stretch_ge n k
  have hp := zero_lt_one.trans_le h
  have ht := inv_le_one_of_one_le₀ h
  have hn : (stretch n k)⁻¹ * n ≤ k+1 := by
    rw [inv_mul_le_iff₀ hp,stretch,add_mul,div_mul_cancel₀ _ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have h₁ : log 900 ≤ 10*log 2 := by
    have hh := log_le_log (by norm_num : (0:ℝ)<900) (by norm_num : (900:ℝ) ≤ 2^10)
    simpa [log_pow] using hh
  have h₂ : log 18 ≤ 5*log 2 := by
    have hh := log_le_log (by norm_num : (0:ℝ)<18) (by norm_num : (18:ℝ) ≤ 2^5)
    simpa [log_pow] using hh
  have hu : shapeRate (stretch n k)⁻¹ + 4*log 2 ≤ 100 + 16*log (stretch n k) := by
    rw [shapeRate,overhead,slope,log_inv]
    linarith [log_two_lt_d9,mul_le_mul_of_nonneg_right ht two_log.le]
  rw [expense]
  linarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (k:ℝ)+1),
    mul_le_mul_of_nonneg_right hn two_log.le]

lemma threshold (h : 0 ≤ r) (hc : log Y + expense n k ≤ (2*n-2*r)*log 2) :
    (1+(stretch n k)⁻¹)*log Y + log ((k+2).factorial:ℝ) +
      shapeRate (stretch n k)⁻¹ * (k+1) ≤ (2*n-2*r-2*(k+1))*log 2 := by
  have hu : log Y ≤ 2*n*log 2 := by
    linarith [expense_nonneg n k,mul_nonneg h two_log.le]
  have hh := inv_nonneg.mpr (zero_le_one.trans (stretch_ge n k))
  linarith [extra n k,mul_le_mul_of_nonneg_left hu hh]

lemma one_level (hG : ∀ x ∈ G, Box (2^n) x) (hr : 0 ≤ r) (hy : 0 < Y)
    (hc : log Y + expense n k ≤ (2*n-2*r)*log 2) :
    (#(compact G k Y):ℝ) ≤ (2:ℝ)^(2*n-r) * (1/2)^(k+1) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have hp := inv_pos.mpr (zero_lt_one.trans_le (stretch_ge n k))
  apply (compact_tilted hG k hy hp).trans
  conv_rhs =>
    rw [rpow_def_of_pos (by norm_num),one_div,inv_pow,bits_exp,←exp_neg,←exp_add,sq,
      ←exp_add,Nat.cast_succ]
  rw [exp_le_exp]
  linarith [threshold hr hc]

lemma compact_mono {Z : ℕ} (h : Y ≤ Z) : compact G k Y ⊆ compact G k Z := by
  intro x hx
  obtain ⟨hg,l,g,hs,hc,he⟩ := mem_filter.mp hx
  obtain ⟨hg',a,ha⟩ := Graph.mem_cheap.mp he
  exact mem_filter.mpr ⟨hg,l,g,hs,hc,Graph.mem_cheap.mpr ⟨hg',a,
    {ha with cheap := ha.cheap.trans h}⟩⟩

def bad (G : Finset Point) (n : ℕ) (r : ℝ) :=
  G.filter fun x => ∃ k Y : ℕ, 0 < Y ∧ x ∈ compact G k Y ∧
    log Y + expense n k ≤ (2*n-2*r)*log 2

lemma geometric (S : Finset ℕ) : ∑ i ∈ S, (1/2:ℝ)^(i+1) ≤ 1 := by
  simp_rw [pow_succ]
  rw [←sum_mul]
  have hh := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).sum_le_tsum S (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hh
  linarith

/-- A single exceptional set, with no a priori limit on the size,
expression budget, or repetitions of a competing program. -/
theorem count (hG : ∀ x ∈ G, Box (2^n) x) (hr : 0 ≤ r) :
    (#(bad G n r):ℝ) ≤ 2^(2*n-r) := by
  let S := bad G n r
  have he (x : Point) (hx : x ∈ S) :
      ∃ k Y : ℕ, 0 < Y ∧ x ∈ compact G k Y ∧ log Y + expense n k ≤ (2*n-2*r)*log 2 :=
    (mem_filter.mp hx).2
  choose! level price hp hc hl using he
  have ht (i : ℕ) (hi : i ∈ S.image level) :
      ∑ x ∈ S with level x = i, (1:ℝ) ≤ 2^(2*n-r) * (1/2)^(i+1) := by
    let T := S.filter fun x => level x = i
    obtain ⟨x,hx,hh⟩ := mem_image.mp hi
    obtain ⟨u,hu,hm⟩ := exists_max_image T price ⟨x,mem_filter.mpr ⟨hx,hh⟩⟩
    obtain ⟨hs,hi'⟩ := mem_filter.mp hu
    have hsub : T ⊆ compact G i (price u) := by
      intro y hy
      have hv := (mem_filter.mp hy).2
      exact compact_mono (hm _ hy) (hv ▸ hc y (mem_filter.mp hy).1)
    have hcost := hl u hs
    rw [hi'] at hcost
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (one_level hG hr (hp _ hs) hcost)
  have hf := sum_fiberwise_of_maps_to (s:=S) (t:=S.image level) (g:=level)
    (fun _ hx => mem_image_of_mem _ hx) (fun _ => (1:ℝ))
  have hh := (sum_le_sum ht)
  rw [hf,sum_const,nsmul_eq_mul,mul_one,←mul_sum] at hh
  exact hh.trans (mul_le_of_le_one_right (by positivity) (geometric _))

variable {x : Point} {l : ℕ} {g : Graph l} {a : Flags l}

lemma cost_pos (hG : ∀ x ∈ G, Box (2^n) x) (hx : x ∈ G)
    (ha : g.Valid G Y x a) : 0 < g.cost G x a := by
  obtain ⟨w,_,hh⟩ := Expr.encode hG (g.term a.anchor) (g.depth a.anchor)
  have hw : 0 < weight (w x) := Modulus.Transfer.qProd_pos _
  have hu := hw.trans_le (hh x hx (ha.strict _))
  exact Nat.mul_pos (Nat.pos_of_mul_pos_left hu) (Modulus.Transfer.qProd_pos _)

theorem trade (hG : ∀ x ∈ G, Box (2^n) x) (hx : x ∈ G) (hb : x ∉ bad G n r)
    (hg : Corpus g.support) (ha : g.Valid G Y x a) :
    (2*n-2*r)*log 2 < log (g.cost G x a) + expense n #(compound g.support) := by
  by_contra! he
  have ht : g.Valid G (g.cost G x a) x a := {ha with cheap := le_rfl}
  have hi : x ∈ compact G #(compound g.support) (g.cost G x a) :=
    mem_filter.mpr ⟨hx,l,g,hg,le_rfl,Graph.mem_cheap.mpr ⟨hx,a,ht⟩⟩
  exact hb (mem_filter.mpr ⟨hx,_,_,cost_pos hG hx ha,hi,he⟩)

end Profile

end ShortGCD.Counting
