module

public import ShortGCD.Acceleration.Quiet
public import ShortGCD.Acceleration.Cover
public import ShortGCD.Acceleration.Threshold

@[expose] public section

/-! # Charging the mass of a quiet interval

An interval beginning at a productive position is paid for by its
neighborhood or by the large edges in it. Otherwise the carry itself
pays for the small edges, with an excess of at most one part in l.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset GreedyProbe Deterministic.Initialization
open scoped Classical

variable {S : ℕ → Prop} {e F : ℕ → ℕ} {N h k l a H i j w g b t u B : ℕ}


theorem Between.light (ht : Between e h i j) (s : Segment e N) (hi : i < j)
    (hj : j ≤ h) (hn : h ≤ N) (hc : e h ≤ 2^a * remAt e h j) :
    low k e j ≤ low k e i + (a+1+2*k) := by
  cases j with
  | zero => omega
  | succ j =>
    have hb : low k e (j+1) ≤ low k e j+k := by
      rw [low,mass_succ]
      exact Nat.add_le_add_left below_bound _
    by_cases he : i = j
    · subst i; omega
    cases j with
    | zero => omega
    | succ j =>
      change low k e (j+1+1) ≤ low k e (j+1)+k at hb
      change low k e (j+1+1) ≤ _
      have : low k e (j+1) ≤ low k e j+k := by
        rw [low,mass_succ]
        exact Nat.add_le_add_left below_bound _
      have := Between.length (i:=i) (j:=j) ht s (by omega) (by omega) hn hc
      have := mass_gap s k (show i ≤ j by omega) (by omega)
      omega

theorem payment (hl : high k e i ≤ high k e j) (hu : F (lg (e j)) ≤ F (lg (e i)))
    (h : low k e j ≤ low k e i + (high k e j - high k e i)) :
    l*(low k e j + F (lg (e j))) + (l+1)*high k e i ≤
      l*(low k e i + F (lg (e i))) + (l+1)*high k e j := by
  have := Nat.mul_le_mul_left l (show
    low k e j + F (lg (e j)) + high k e i ≤ low k e i + F (lg (e i)) + high k e j by omega)
  rw [Nat.mul_add,Nat.mul_add l (_+_) (high k e j)] at this
  rw [Nat.succ_mul,Nat.succ_mul]
  omega

theorem Between.productive (ht : Between e h i j) (s : Segment e N) (hi : i < j)
    (hj : Rich e h a j) (hn : h ≤ N) (hk : k ≤ a) (ha : 0 < a) (hf : Cover e h a B F)
    (l : ℕ) :
    l*(low k e j + F (lg (e j))) + (l+1)*high k e i ≤
      l*(low k e i + F (lg (e i))) + (l+1)*high k e j := by
  have h₁ : high k e i ≤ high k e j := mass_mono _ hi.le
  have h₂ := shrink_lg s hi.le (hj.1.le.trans hn)
  have h₃ := hf.mono h₂
  by_cases hh : low k e j ≤ low k e i + (high k e j - high k e i)
  · exact payment h₁ h₃ hh
  have hl : low k e j ≤ low k e i + (a+1+2*k) := ht.light s hi hj.1.le hn hj.2
  have hu : lg (e i) ≤ lg (e j) + 20*a := by
    have h₄ := edge_total s (show i ≤ N by have := hj.1; omega)
    have h₅ := edge_total s (hj.1.le.trans hn)
    rw [← total_edge k] at h₄ h₅
    omega
  have h₄ := hf.near j hj _ h₂ hu
  have h₅ := mass_gap s k hi.le (hj.1.le.trans hn)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ h₁)


theorem Between.expensive (ht : Between e h i j) (s : Segment e N) (hi : i < j)
    (hj : j < h) (hn : h ≤ N) (hl : 0 < l) (hf : Monotone F)
    (ha : l*(b+2+2*k)+b+1 ≤ a)
    (hm : e h ≤ 2^b*(e h-remAt e h (j+1)))
    (hno : ¬Rich e h a j) (hc : Carry e h j) :
    l*(low k e j + F (lg (e j))) + (l+1)*high k e i ≤
      l*(low k e i + F (lg (e i))) + (l+1)*high k e j := by
  have he := carry_recovery s (by omega) hj hn hc hm
  have hh : l*(b+2+2*k) ≤ edge e (j-1) := by
    by_contra! h
    exact hno ⟨hj,he.trans (Nat.mul_le_mul_right _ (exp_le (by omega)))⟩
  have hk : k < edge e (j-1) := by
    have := Nat.le_mul_of_pos_left (b+2+2*k) hl
    omega
  have hu : high k e i + edge e (j-1) ≤ high k e j := by
    have hv : high k e i ≤ high k e (j-1) := mass_mono _ (by omega)
    have hh' := mass_succ (above k e) (j-1)
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega),above,ite_eq_left hk] at hh'
    unfold high at *
    omega
  have hr : low k e j ≤ low k e i + (b+(edge e (j-1)+1)+1+2*k) :=
    ht.light s hi hj.le hn he
  have hs := hf (shrink_lg s hi.le (hj.le.trans hn))
  have h₁ := Nat.mul_le_mul_left l (show low k e j + F (lg (e j)) + high k e i ≤
    low k e i + F (lg (e i)) + high k e j + (b+2+2*k) by omega)
  rw [Nat.mul_add,Nat.mul_add l (_+_) (b+2+2*k),Nat.mul_add l (_+_) (high k e j)] at h₁
  rw [Nat.succ_mul,Nat.succ_mul]
  omega

theorem cover_budget (s : Segment e N) (hn : h ≤ N) (hl : 0 < l)
    (hk : k ≤ a) (ha : l*(b+2+2*k)+b+1 ≤ a)
    (hm : ∀ j < h, e h ≤ 2^b*(e h-remAt e h (j+1)))
    (hf : Cover e h a B F)
    (hj : j < h) (hc : Rich e h a j ∨ Carry e h j) :
    l*(low k e j + F (lg (e j))) ≤ l*B + (l+1)*high k e j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases he : j = 0
    · rw [he,low,mass_zero,zero_add]
      exact (Nat.mul_le_mul_left _ (hf.bound _)).trans (Nat.le_add_right ..)
    obtain ⟨i,hi,ht,hi'⟩ := before_carry e h (show 0 < j by omega)
    have h₀ : l*(low k e i + F (lg (e i))) ≤ l*B + (l+1)*high k e i := by
      rcases hi' with h₁|h₁
      · rw [h₁,low,mass_zero,zero_add]
        exact (Nat.mul_le_mul_left _ (hf.bound _)).trans (Nat.le_add_right ..)
      exact ih i hi (by omega) (.inr h₁)
    by_cases hh : Rich e h a j
    · have := ht.productive s hi hh hn hk (by omega) hf l
      omega
    have := ht.expensive s hi hj hn hl hf.mono ha (hm j hj) hh (hc.resolve_left hh)
    omega


theorem covered (p : Pivot e N h k l) (hh : 0 < h) (hn : h < N)
    (hb : k ≤ b) (hm : ∀ j < h, e h ≤ 2^b*(e h-remAt e h (j+1)))
    (hf : Cover e h (b*l^2) B F) :
    l*low k e h ≤ l*B + (l+1)*high k e N + l*k := by
  have hl := p.large
  have hk := p.kpos
  have ha : l*(b+2+2*k)+b+1 ≤ b*l^2 := by
    have h₁ := Nat.mul_le_mul_left l (show b+2+2*k ≤ 5*b by omega)
    have h₂ := Nat.mul_le_mul_left b hl
    have h₃ := Nat.mul_le_mul_left (b*l) hl
    rw [mul_left_comm l 5,mul_comm l b] at h₁
    rw [sq,← mul_assoc]
    omega
  have ht := Nat.mul_le_mul_right (l^2) hb
  have hr : Rich e h (b*l^2) (h-1) :=
    ⟨by omega,prev_bound p hh hn ht⟩
  have hu := cover_budget p.seg p.loc p.lpos
    (hb.trans (budget_le p.lpos b 2)) ha hm hf hr.1 (.inl hr)
  have hl' := mass_succ (below k e) (h-1)
  rw [Nat.sub_add_cancel hh] at hl'
  have hs : low k e h ≤ low k e (h-1)+k :=
    hl'.le.trans (Nat.add_le_add_left below_bound _)
  have hx := Nat.mul_le_mul_left l hs
  have hy := Nat.mul_le_mul_left (l+1)
    (show high k e (h-1) ≤ high k e N from mass_mono _ (by omega))
  rw [Nat.mul_add] at hx hu
  omega

end ShortGCD.Acceleration
