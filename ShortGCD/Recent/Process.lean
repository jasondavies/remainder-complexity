module

public import ShortGCD.Recent.Adaptive
public import ShortGCD.Recent.Words

@[expose] public section

/-! # Fixed rule sequences and their exceptional sets
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical


/-- Two rows are chosen based on the current information. The
observed quotient determines the subsequent state. -/
structure Machine (α τ : Type) where
  lhs : α → τ → Row
  rhs : α → τ → Row
  next : α → τ → ℤ → τ

namespace Machine

variable {α τ : Type} (M : Machine α τ)

def result (i : α) (u : τ) (q : ℤ) := residual (M.lhs i u) (M.rhs i u) q

/-- No instruction is charged after the first crossing. -/
inductive Pass (a : ℕ) (t : ℝ) : τ → ℝ → List α → τ → ℝ → ℝ → Prop
  | empty {u : τ} {P : ℝ} : Pass a t u P [] u P 0
  | cons {u v : τ} {P Q H F : ℝ} {i : α} {l : List α} (q : ℤ)
      (hp : P < a) (h : Trial t P (M.rhs i u) (M.result i u q))
      (he : Q = min (a:ℝ) (peak t P (M.result i u q)))
      (later : Pass a t (M.next i u q) Q l v H F) :
      Pass a t u P (i :: l) v H (gain Q (baseScale t P (M.rhs i u) (M.result i u q)) + F)

variable {M} {a : ℕ} {t P Q F E R H : ℝ} {u v w : τ} {i : α} {l r : List α}

lemma Pass.done (h : M.Pass a t u P l v H E) (he : P = a) : E ≤ 0 := by
  cases h with
  | empty => exact le_rfl
  | cons _ hp => exact (hp.ne he).elim

lemma Pass.append (h : M.Pass a t u P l v Q E) (h' : M.Pass a t v Q r w R F) :
    M.Pass a t u P (l++r) w R (E+F) := by
  induction h with
  | empty => simpa using h'
  | cons q hp hc he _ ih =>
    rw [List.cons_append,add_assoc]
    exact .cons q hp hc he (ih h')

lemma Pass.uncons (h : M.Pass a t u P (i::l) v H E) :
    ∃ (q : ℤ) (Q F : ℝ), Move a t P E (M.rhs i u) (M.result i u q) Q F ∧
      M.Pass a t (M.next i u q) Q l v H F := by
  cases h with
  | cons q hp hc he later => exact ⟨_,_,_,⟨hc,hp,he,le_rfl,later.done⟩,later⟩

theorem adaptive {S : Finset ℕ} {P E : ℕ → ℝ}
    (h : ∀ b ∈ S, ∃ v H, M.Pass a (atGrid a b) u (P b) l v H (E b)) :
    Adaptive a l.length S P E := by
  induction l generalizing S u P E with
  | nil =>
    apply Adaptive.stop
    intro b hb
    obtain ⟨v,H,hv⟩ := h b hb
    exact (show ∀ E, M.Pass a (atGrid a b) u (P b) [] v H E → E ≤ 0 from
      fun _ hh => by cases hh; exact le_rfl) _ hv
  | cons i l ih =>
    have hv (b : ℕ) (hb : b ∈ S) :
        ∃ (q : ℤ) (Q F : ℝ), Move a (atGrid a b) (P b) (E b) (M.rhs i u)
          (M.result i u q) Q F ∧
          ∃ v H, M.Pass a (atGrid a b) (M.next i u q) Q l v H F := by
      obtain ⟨v,H,hh⟩ := h b hb
      obtain ⟨q,Q,F,hm,he⟩ := hh.uncons
      exact ⟨q,Q,F,hm,v,H,he⟩
    choose! q Q F hm hf using hv
    apply Adaptive.step (x:=M.lhs i u) (y:=M.rhs i u) (q:=q) (Q:=Q) (F:=F)
      (Subset.refl S) (fun _ hs hn => (hn hs).elim) hm
    intro p U hu hp
    apply ih (u := M.next i u p)
    intro b hb
    rw [←hp b hb]
    exact hf b (hu hb)

variable {Z σ B : ℝ} {cost : α → ℝ} {S : Finset ℕ}

def penalty (σ Z : ℝ) (n : ℕ) : ℝ :=
  ((n+1:ℕ):ℝ)*log (growth σ) + n*log (2*Z)

lemma penalty_exp (hs : σ < 1) (hz : 1 ≤ Z) (n : ℕ) :
    exp (penalty σ Z n) = growth σ^(n+1) * (2*Z)^n := by
  rw [penalty,exp_add,exp_nat_mul,exp_nat_mul,
    exp_log (zero_lt_one.trans_le (growth_ge hs)), exp_log (by linarith : 0 < 2*Z)]

lemma fixed (hs : 0 ≤ σ) (hs' : σ < 1) (hz : 1 ≤ Z)
    (E : ℕ → ℝ) (hS : S ⊆ grid a)
    (h : ∀ b ∈ S, ∃ v H, M.Pass a (atGrid a b) u (first a b) l v H (E b))
    (hf : ∀ b ∈ S, B + penalty σ Z l.length + total cost l ≤ σ * energy a E b) :
    (#S:ℝ) * exp B ≤ a * (((2*Z)^l.length)⁻¹ * exp (-total cost l)) := by
  have hm := moment (adaptive h) hS hs hs'
  have hh := zero_lt_one.trans_le (growth_ge hs')
  calc
    _ = ∑ _ ∈ S, exp B := by simp
    _ ≤ ∑ i ∈ S, terms σ (energy a E) i *
        (exp (penalty σ Z l.length))⁻¹ * exp (-total cost l) := by
      apply sum_le_sum
      intro i hi
      rw [terms,←exp_neg,←exp_add,←exp_add,exp_le_exp]
      linarith [hf i hi]
    _ ≤ (a*growth σ^(l.length+1)) * (exp (penalty σ Z l.length))⁻¹ * exp (-total cost l) := by
      rw [←sum_mul,←sum_mul]; gcongr
    _ = _ := by
      rw [penalty_exp hs' hz]
      field_simp

/-- All sequences and lengths are compared on the same good set. -/
def Good (M : Machine α τ) (u : τ) (cost : α → ℝ) (a b : ℕ) (σ Z B : ℝ) :=
  ∀ {l v H F}, M.Pass a (atGrid a b) u (first a b) l v H F →
    σ * (log (first a b) + F) ≤ B + penalty σ Z l.length + total cost l

def failures (M : Machine α τ) (u : τ) (cost : α → ℝ) (a : ℕ) (σ Z B : ℝ) :=
  (grid a).filter fun b => ¬ M.Good u cost a b σ Z B

theorem simultaneous (M : Machine α τ) (u : τ) (a : ℕ) (hs : 0 ≤ σ) (hs' : σ < 1)
    (hc : Bounded cost Z) (B : ℝ) :
    (#(M.failures u cost a σ Z B) : ℝ) * exp B ≤ 2*a := by
  let T := M.failures u cost a σ Z B
  have hT : T ⊆ grid a := filter_subset ..
  have hB (b : ℕ) (hb : b ∈ T) :
      ∃ (l : List α) (F : ℝ), (∃ v H, M.Pass a (atGrid a b) u (first a b) l v H F) ∧
        B + penalty σ Z l.length + total cost l ≤ σ*(log (first a b) + F) := by
    have hh := (mem_filter.mp hb).2
    unfold Good at hh
    push Not at hh
    obtain ⟨l,v,H,F,h,hg⟩ := hh
    exact ⟨l,F,⟨v,H,h⟩,hg.le⟩
  choose! code E ht hl using hB
  change (#T:ℝ)*exp B ≤ _
  rw [← nsmul_eq_mul,← sum_const, fibers T code]
  calc
    _ ≤ ∑ l ∈ T.image code, a * (((2*Z)^l.length)⁻¹ * exp (-total cost l)) := by
      apply sum_le_sum
      intro l _
      rw [sum_const,nsmul_eq_mul]
      apply fixed (M:=M) (u:=u) hs hs' hc.1 E ((filter_subset ..).trans hT)
      · intro b hb
        obtain ⟨hb',he⟩ := mem_filter.mp hb
        rw [← he]
        exact ht b hb'
      intro b hb
      obtain ⟨hb',he⟩ := mem_filter.mp hb
      rw [← he]
      exact hl b hb'
    _ ≤ _ := by
      rw [←mul_sum,mul_comm 2 (a:ℝ)]
      exact mul_le_mul_of_nonneg_left (hc.all_lengths _) (Nat.cast_nonneg _)

end Machine

end ShortGCD.Recent
