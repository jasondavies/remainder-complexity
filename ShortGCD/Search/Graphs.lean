module

public import ShortGCD.Search.Count

@[expose] public section

/-! # A factorial upper bound for the search space

Give each distinct subterm a different address. There are `(h+2)!`
numberings per term of size `h`. All the resulting graphs are
distinct, even without labeling the root. Each address holds one
input symbol or a pair of addresses.
-/

namespace ShortGCD.Search
open Finset

namespace Graph

variable {n : ℕ} {S : Finset ℕ}

abbrev Code (n : ℕ) := Fin n → Bool ⊕ (Fin n × Fin n)

def At (f : Fin n → ℕ) : Bool ⊕ (Fin n × Fin n) → ℕ
  | .inl false => 0
  | .inl true => 1
  | .inr p => node (f p.1) (f p.2)

def Represents (c : Code n) (f : Fin n → ℕ) : Prop :=
  ∀ i, f i = At f (c i)

lemma exists_code (hs : Closed S) (f : Fin n → ℕ) (hf : ∀ d, d ∈ S ↔ ∃ i, f i = d) :
    ∃ c, Represents c f := by
  have he (i : Fin n) : ∃ line, f i = At f line := by
    have e := (hf _).mpr ⟨i,rfl⟩
    by_cases h : 1 < f i
    · obtain ⟨x,hx,y,hy,_,eq⟩ := hs.parents e h
      obtain ⟨j,rfl⟩ := (hf x).mp hx
      obtain ⟨k,rfl⟩ := (hf y).mp hy
      exact ⟨.inr (j,k),eq⟩
    rcases (show f i = 0 ∨ f i = 1 by omega) with hz|hz
    · exact ⟨.inl false,hz⟩
    · exact ⟨.inl true,hz⟩
  choose c hc using he
  exact ⟨c,hc⟩

lemma unique {c : Code n} {f g : Fin n → ℕ}
    (hf : Represents c f) (hg : Represents c g) : f = g := by
  suffices ∀ m, ∀ i, f i = m → f i = g i from funext (fun i => this _ i rfl)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i hi
    have he := (hf i).symm.trans hi
    rw [hf i,hg i]
    cases hci : c i with
    | inl b => cases b <;> rfl
    | inr p =>
      rw [hci] at he
      change node (f p.1) (f p.2) = m at he
      exact node_eq.mpr ⟨ih _ ((node_gt_left ..).trans_eq he) p.1 rfl,
        ih _ ((node_gt_right ..).trans_eq he) p.2 rfl⟩

end Graph

theorem level_upper (h : ℕ) :
    (level h).card * (h+2).factorial ≤ (2+(h+2)*(h+2))^(h+2) := by
  classical
  let D := ↥(level h)
  let I := Fin (h+2)
  have ex (d : D) : ∃ S, Cone d.val S ∧ S.card = h+2 := mem_level.mp d.property
  choose S hs hc using ex
  let e (d : D) : I ≃ ↥(S d) :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥(S d) = h+2 by simp [hc])).symm
  let f (p : D × Equiv.Perm I) (i : I) : ℕ := (e p.1 (p.2 i)).val
  have range_f (p : D × Equiv.Perm I) (x : ℕ) :
      x ∈ S p.1 ↔ ∃ i, f p i = x := by
    refine ⟨fun hx => ?_,?_⟩
    · let y : ↥(S p.1) := ⟨x,hx⟩
      exact ⟨p.2.symm ((e p.1).symm y),by simp [f,y]⟩
    · rintro ⟨i,rfl⟩
      exact (e p.1 (p.2 i)).property
  have hg (p : D × Equiv.Perm I) := Graph.exists_code (hs p.1).toClosed (f p) (range_f p)
  choose code hcode using hg
  have hinj : Function.Injective code := by
    rintro ⟨d,σ⟩ ⟨d',τ⟩ he
    have hf := Graph.unique (hcode (d,σ)) (he.symm ▸ hcode (d',τ))
    have hset : S d = S d' := by
      ext x
      exact (range_f (d,σ) x).trans (by rw [hf,← range_f])
    have hd : d = d' := Subtype.ext (le_antisymm
      ((hs d').top d (hset ▸ (hs d).root)) ((hs d).top d' (hset.symm ▸ (hs d').root)))
    subst d'
    have hperm : σ = τ := by
      apply Equiv.ext
      intro i
      exact (e d).injective (Subtype.ext (congrFun hf i))
    rw [hperm]
  have hle := Fintype.card_le_of_injective code hinj
  simpa only [Graph.Code,D,I,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_sum,Fintype.card_bool,Fintype.card_coe] using hle

theorem W_upper (h : ℕ) : W h ≤ 2*(level h).card := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [W_succ]
    have hh := level_growth h
    rcases h.eq_zero_or_pos with rfl|hpos
    · rw [W_zero]
      omega
    have le := Nat.mul_le_mul_left (level h).card (show 2 ≤ h+1 by omega)
    omega

lemma pow_le_fact (n : ℕ) : n ^ n ≤ 3 ^ n * n.factorial := by
  have he : Real.exp (n : ℝ) ≤ (3 : ℝ)^n := by
    rw [show (n : ℝ) = n*1 by simp,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le n
  have hl := (Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n).trans he
  exact_mod_cast (div_le_iff₀ (by positivity)).mp hl

theorem level_rate (h : ℕ) : (level h).card ≤ 18^(h+2) * (h+2).factorial := by
  let n := h+2
  have hn : 2 ≤ n := Nat.le_add_left _ _
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos n)
  calc
    _ ≤ (2 + n*n)^n := level_upper _
    _ ≤ (2*(n*n))^n := Nat.pow_le_pow_left (by nlinarith) _
    _ = 2^n * (n^n * n^n) := by simp only [mul_pow]
    _ ≤ 2^n * ((3^n * n.factorial) * (3^n * n.factorial)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (pow_le_fact _) (pow_le_fact _))
    _ = 18^n * n.factorial * n.factorial := by
      rw [show 18 = 2 * (3 * 3) by decide,mul_pow,mul_pow]
      ring

theorem factorial_bounds {h : ℕ} (hh : 0 < h) :
    h.factorial ≤ W h ∧ W h ≤ 2*(18^(h+2) * (h+2).factorial) :=
  ⟨factorial_lower hh,(W_upper h).trans (Nat.mul_le_mul_left _ (level_rate h))⟩

theorem earlier (h : ℕ) : (h+1)*W h ≤ 2*(level (h+1)).card := by
  calc
    _ ≤ (h+1)*(2*(level h).card) := Nat.mul_le_mul_left _ (W_upper h)
    _ = 2*((level h).card*(h+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (level_growth _)

end ShortGCD.Search
