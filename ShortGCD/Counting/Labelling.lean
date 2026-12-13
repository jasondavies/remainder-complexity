module

public import ShortGCD.Counting.Supports
public import ShortGCD.Search.Graphs

@[expose] public section

/-! # A factorial upper bound for expression supports
-/

noncomputable section

namespace ShortGCD.Counting

open Finset Real
open scoped Classical

variable {n k : ℕ} {S : Finset Expr}

namespace Label

abbrev Line (n : ℕ) := Bool ⊕ (Fin n × Fin n)

def read (f : Fin n → Expr) : Line n → Expr
  | .inl false => .a
  | .inl true => .b
  | .inr p => .rem (f p.1) (f p.2)

def Fits (c : Fin n → Line n) (f : Fin n → Expr) :=
  ∀ i, f i = read f (c i)

theorem exists_table (hs : Corpus S) (f : Fin n → Expr)
    (hf : ∀ e, e ∈ S ↔ ∃ i, f i = e) : ∃ c, Fits c f := by
  have ht (e : Expr) (he : e ∈ S) : ∃ l : Line n, e = read f l := by
    cases e with
    | a => exact ⟨.inl false,rfl⟩
    | b => exact ⟨.inl true,rfl⟩
    | rem u v =>
      obtain ⟨hu,hv⟩ := hs.parents he
      obtain ⟨i,rfl⟩ := (hf _).mp hu
      obtain ⟨j,rfl⟩ := (hf _).mp hv
      exact ⟨.inr (i,j),rfl⟩
  exact Classical.axiomOfChoice (fun i => ht (f i) ((hf _).mpr ⟨i,rfl⟩))

theorem unique {c : Fin n → Line n} {f g : Fin n → Expr}
    (hf : Fits c f) (hg : Fits c g) : f = g := by
  suffices ∀ e, ∀ i, f i = e → f i = g i from funext (fun i => this _ i rfl)
  intro e
  induction e with
  | a | b =>
    intro i hi
    have he := (hf i).symm.trans hi
    rw [hf i,hg i]
    cases hc : c i with
    | inl b => cases b <;> rfl
    | inr p => rw [hc] at he; contradiction
  | rem u v ih iu =>
    intro i hi
    have he := (hf i).symm.trans hi
    rw [hf i,hg i]
    cases hc : c i with
    | inl b => cases b <;> rfl
    | inr p =>
      rw [hc] at he
      obtain ⟨h₁,h₂⟩ := Expr.rem.inj he
      exact congrArg₂ Expr.rem (ih p.1 h₁) (iu p.2 h₂)

end Label

/-- Every support has all (k+2)! distinct labellings, without
distinguishing a root or requiring a connected graph. -/
theorem ground_labels (k : ℕ) :
    #(ground k) * (k+2).factorial ≤ (2+(k+2)*(k+2))^(k+2) := by
  let D := ↥(ground k)
  let I := Fin (k+2)
  have ex (d : D) := mem_ground.mp d.property
  let e (d : D) : I ≃ ↥(d.val) :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥(d.val) = k+2 by
      rw [Fintype.card_coe,(ex d).1.size,(ex d).2])).symm
  let f (p : D × Equiv.Perm I) (i : I) : Expr := (e p.1 (p.2 i)).val
  have range_f (p : D × Equiv.Perm I) (u : Expr) :
      u ∈ p.1.val ↔ ∃ i, f p i = u := by
    refine ⟨fun hu => ?_,?_⟩
    · let y : ↥(p.1.val) := ⟨u,hu⟩
      exact ⟨p.2.symm ((e p.1).symm y),by simp [f,y]⟩
    · rintro ⟨i,rfl⟩
      exact (e p.1 (p.2 i)).property
  have hg (p : D × Equiv.Perm I) := Label.exists_table (ex p.1).1 (f p) (range_f p)
  choose code hcode using hg
  have hinj : Function.Injective code := by
    rintro ⟨d,σ⟩ ⟨d',τ⟩ he
    have hf := Label.unique (hcode (d,σ)) (he.symm ▸ hcode (d',τ))
    have hd : d = d' := by
      apply Subtype.ext
      ext u
      exact (range_f (d,σ) u).trans (by rw [hf,← range_f])
    subst d'
    have hperm : σ = τ := by
      apply Equiv.ext
      intro i
      exact (e d).injective (Subtype.ext (congrFun hf i))
    rw [hperm]
  have hle := Fintype.card_le_of_injective code hinj
  simpa only [Label.Line,D,I,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_sum,Fintype.card_bool,Fintype.card_coe] using hle

theorem ground_count (k : ℕ) : #(ground k) ≤ 18^(k+2) * (k+2).factorial := by
  let n := k+2
  have hn : 2 ≤ n := Nat.le_add_left _ _
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos n)
  calc
    _ ≤ (2 + n*n)^n := ground_labels _
    _ ≤ (2*(n*n))^n := Nat.pow_le_pow_left (by nlinarith) _
    _ = 2^n * (n^n * n^n) := by simp only [mul_pow]
    _ ≤ 2^n * ((3^n * n.factorial) * (3^n * n.factorial)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Search.pow_le_fact _) (Search.pow_le_fact _))
    _ = 18^n * n.factorial * n.factorial := by
      rw [show 18 = 2 * (3 * 3) by decide,mul_pow,mul_pow]
      ring

end ShortGCD.Counting
