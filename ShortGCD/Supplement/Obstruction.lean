module

public import ShortGCD.Packed.Hits
public import ShortGCD.Supplement.Majority

@[expose] public section

/-! # Discrete moments for arbitrary input distributions

The cover by short productive graphs applies to every distribution on the
coprime square. Translate the graph indices into the append-only convention
of the decision tree, then use just the summands with final value one.
-/

namespace ShortGCD.Moments

open Finset Packed Packed.Graph Deterministic

/-- Newest-first computed indices become chronological positions, while the two
inputs at positions `n` and `n+1` move to the front. -/
def position (n i : ℕ) := if i < n then n + 1 - i else i - n

def translate : Code → Scheme
  | [] => []
  | (i,j) :: c => translate c ++ [(position c.length i, position c.length j)]

lemma length_translate (c : Code) : (translate c).length = c.length := by
  induction c with
  | nil => rfl
  | cons p c ih => cases p; simp [translate,ih]

variable {a b n i x : ℕ} {c : Code} {v : List ℕ}

theorem register (h : Run a b c v) (hi : v[i]? = some x) :
    regVal (translate c) a b (position c.length i) = x := by
  induction h generalizing i x with
  | start =>
    simp only [translate, regVal, execScheme, position, List.length_nil,
      Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    simp [List.getD_eq_getElem?_getD, hi]
  | @step c v j l y z h hj hl _ _ _ _ ih =>
    have hu := ih hj
    have hw := ih hl
    unfold regVal at hu hw ⊢
    rw [translate, execScheme_append, execScheme, execScheme, hu, hw, getD_append_single,
      execScheme_length, length_translate, List.length_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      have hp : position (c.length + 1) 0 = [a,b].length + c.length := by
        simp [position]; omega
      rw [hp, ite_eq_right (lt_irrefl _), ite_eq_left rfl, hi]
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      have hp : position (c.length + 1) (i+1) = position c.length i := by
        unfold position
        split_ifs <;> omega
      have hlt : position c.length i < [a,b].length + c.length := by
        have hi' := (List.getElem?_eq_some_iff.mp hi).choose
        rw [h.len] at hi'
        simp only [List.length_cons,List.length_nil]
        unfold position
        split <;> omega
      rw [hp, ite_eq_left hlt]
      exact ih hi

/-- Every productive hit in the coprime square yields one at the last new position. -/
theorem last_hit (hn : 4 ≤ n) (p : ℕ × ℕ) (hp : p ∈ hits n c) :
    0 < c.length ∧ regVal (translate c) p.1 p.2 (c.length + 1) = 1 := by
  obtain ⟨hw,_,v,h⟩ := mem_hits.mp hp
  have hpos : 0 < c.length := by
    obtain ⟨hb,ha,_,_⟩ := mem_pairs.mp hw
    have hgt := (one_lt_pow₀ (by decide : 1 < 2) (by omega : n - 1 ≠ 0)).trans_le hb
    by_contra! h0
    have he := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h0)
    subst c
    have hu := h.unique .start
    simp at hu
    omega
  exact ⟨hpos,by simpa [position,hpos] using register h (i := 0) (x := 1) (by simp)⟩

variable (w : ℕ × ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)

include hw

private lemma union_sum (s : Finset Code) :
    ∑ p ∈ s.biUnion (hits n), w p ≤ ∑ c ∈ s, ∑ p ∈ hits n c, w p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s h ih =>
    rw [biUnion_insert, sum_insert h]
    refine (le_add_of_nonneg_right (sum_nonneg (s := hits n c ∩ s.biUnion (hits n))
      fun p _ => hw p)).trans ?_
    rw [sum_union_inter]
    exact add_le_add_right ih _

/-- For every positive total weight, some shortest productive graph achieves at
least the average weight over the entire code space. -/
theorem weighted (hn : 4 ≤ n) (hpos : 0 < ∑ p ∈ pairs n, w p) :
    ∃ c : Code, 0 < c.length ∧ c.length ≤ sizeCost (2^n) ∧
      ∑ p ∈ pairs n, w p ≤ (2:ℝ)^(9*(sizeCost (2^n)+2)*bitLength n) *
        ∑ p ∈ hits n c, w p := by
  let K := sizeCost (2^n)
  have he : (codes K).Nonempty :=
    ⟨[],codes_mono (Nat.zero_le K) (by simp [codes])⟩
  obtain ⟨c,_,hc⟩ := exists_max_image _ (fun c => ∑ p ∈ hits n c, w p) he
  have htop : ∑ p ∈ pairs n, w p ≤ (#(codes K) : ℝ) * ∑ p ∈ hits n c, w p := by
    apply (sum_le_sum_of_subset_of_nonneg (cover hn) (fun p _ _ => hw p)).trans
    apply (union_sum w hw _).trans
    simpa using sum_le_sum (s := codes K) hc
  have hne : (hits n c).Nonempty := by
    by_contra! hh
    rw [hh,sum_empty,mul_zero] at htop
    exact hpos.not_ge htop
  obtain ⟨p,hp⟩ := hne
  have hl := (last_hit hn _ hp).1
  obtain ⟨hv,hh,_⟩ := mem_hits.mp hp
  obtain ⟨_,hab,ha,_⟩ := mem_pairs.mp hv
  refine ⟨c,hl,hh.trans_le (G_le_sizeCost ha.le (hab.trans ha).le),htop.trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun p _ => hw p)
  have h : #(codes K) ≤ 2^(9*(K+2)*bitLength n) := by
    apply ((Packed.Graph.count K).trans
      (Nat.pow_le_pow_left (width (by omega) (elementary n)) _)).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  exact_mod_cast h

/-- Contribution of the last register to the moment of order `σ`. -/
noncomputable def term (S : Scheme) (σ : ℝ) (p : ℕ × ℕ) : ℝ :=
  let u := regVal S p.1 p.2 (S.length+1)
  if u = 0 then 0 else ((p.1:ℝ) / u)^σ

/-- A single list witnesses the bound for all nonnegative orders. -/
theorem uniform_moments (hn : 4 ≤ n) (hpos : 0 < ∑ p ∈ pairs n, w p) :
    ∃ c : Code, 0 < c.length ∧ c.length ≤ sizeCost (2^n) ∧
      ∀ σ : ℝ, 0 ≤ σ →
        ((2:ℝ)^(n-1))^σ * (∑ p ∈ pairs n, w p) ≤
          (2:ℝ)^(9*(sizeCost (2^n)+2)*bitLength n) *
            ∑ p ∈ pairs n, w p * term (translate c) σ p := by
  obtain ⟨c,hl,hu,hh⟩ := weighted w hw hn hpos
  refine ⟨c,hl,hu,fun σ hσ => ?_⟩
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ((2:ℝ)^(n-1))^σ)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
    (fun p hp => (mem_hits.mp hp).1) ?_)
  · intro p hp
    have hh := (last_hit hn p hp).2
    obtain ⟨hb,ha,_,_⟩ := mem_pairs.mp (mem_hits.mp hp).1
    rw [mul_comm]
    unfold term
    simp only [length_translate,hh,one_ne_zero,↓reduceIte,Nat.cast_one,div_one]
    apply mul_le_mul_of_nonneg_left _ (hw p)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hb.trans ha.le) hσ
  · intro p _ _
    refine mul_nonneg (hw p) ?_
    unfold term
    dsimp
    split <;> positivity

omit hw in
private lemma loss {σ : ℝ} (hσ : 0 < σ) (A : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ c : Code, c.length ≤ sizeCost (2^n) →
      (2:ℝ)^(9*(sizeCost (2^n)+2)*bitLength n) *
        2^(A*(c.length+2)*bitLength (c.length+2)) < ((2:ℝ)^(n-1))^σ := by
  obtain ⟨B,hB⟩ := exists_nat_gt (((9+4*A:ℕ):ℝ)/σ)
  have hmul := (div_lt_iff₀ hσ).mp hB
  filter_upwards [Filter.eventually_ge_atTop 1,negligible B] with n hn hg
  intro c hc
  let Z := (sizeCost (2^n)+2)*bitLength n
  have hz : 0 < Z := Nat.mul_pos (by omega) (bitLength_pos _)
  have hcost : 9*(sizeCost (2^n)+2)*bitLength n + A*(c.length+2)*bitLength (c.length+2)
      ≤ (9+4*A)*Z := by
    have hh := Nat.mul_le_mul_left A (graph_price hn hc)
    unfold Z
    nlinarith
  have ht : B*Z ≤ n-1 := by unfold Z; rw [←mul_assoc]; omega
  rw [← pow_add]
  apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hcost).trans_lt
  rw [← Real.rpow_natCast, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  calc
    _ = ((9+4*A:ℕ):ℝ)*Z := by rw [Nat.cast_mul]
    _ < (B*Z:ℕ)*σ := by
      rw [Nat.cast_mul B Z, mul_right_comm (B:ℝ)]
      exact mul_lt_mul_of_pos_right hmul (by exact_mod_cast hz)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hσ.le

omit hw in
/-- Every sufficiently large width defeats the proposed bound, even with a
different distribution at each width. The same constants also cover a fixed
multiplicative prefactor by increasing `A`. -/
theorem obstruction {σ : ℝ} (hσ : 0 < σ) (A : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ w : ℕ × ℕ → ℝ, (∀ p, 0 ≤ w p) →
      0 < ∑ p ∈ pairs n, w p → ∃ S : Scheme, 0 < S.length ∧ S.length ≤ sizeCost (2^n) ∧
        (2:ℝ)^(A*(S.length+2)*bitLength (S.length+2)) * (∑ p ∈ pairs n, w p) <
          ∑ p ∈ pairs n, w p * term S σ p := by
  filter_upwards [Filter.eventually_ge_atTop 4,loss hσ A] with n hn hgap
  intro w hw hp
  obtain ⟨c,hl,hu,hval⟩ := uniform_moments w hw hn hp
  refine ⟨translate c,by rwa [length_translate],by rwa [length_translate],?_⟩
  rw [length_translate]
  apply lt_of_mul_lt_mul_left _
    (by positivity : (0:ℝ) ≤ 2^(9*(sizeCost (2^n)+2)*bitLength n))
  rw [←mul_assoc]
  exact (mul_lt_mul_of_pos_right (hgap c hu) hp).trans_le (hval _ hσ.le)

end ShortGCD.Moments
