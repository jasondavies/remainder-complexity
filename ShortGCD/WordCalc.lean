module

public import ShortGCD.WordFlow

@[expose] public section

/-! # Small remainder expressions at a single clock position -/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset

/-- An expression in the live register values, charging one call per
internal vertex. Subexpressions may always be recomputed. -/
inductive Calc (S : Finset ℝ) : ℕ → ℝ → Prop
  | get {x : ℝ} (h : x ∈ S) : Calc S 0 x
  | rem {x y z : ℝ} {n m : ℕ} (hx : Calc S n x) (hy : Calc S m y) (q : ℕ)
      (he : z = x - q*y) (hn : 0 ≤ z) (hl : z < y) :
      Calc S (n+m+1) z
  | cost {x : ℝ} {n m : ℕ} (h : Calc S n x) (hle : n ≤ m) : Calc S m x

variable {S T U : Finset ℝ} {n m w : ℕ} {x y z : ℝ}

namespace Calc

theorem mono (h : Calc S n z) (hs : S ⊆ T) : Calc T n z := by
  induction h with
  | get hx => exact .get (hs hx)
  | rem _ _ q he hn hl ih ik => exact ih.rem ik q he hn hl
  | cost _ h ih => exact ih.cost h

theorem diff (hx : Calc S n x) (hy : Calc S m y) (he : z = x-y) (hn : 0 ≤ z) (hl : z < y) :
    Calc S (n+m+1) z := hx.rem hy 1 (by simpa) hn hl

theorem emit_in (h : Calc S n z) (hs : S ⊆ T) (hw : #T+n+2 ≤ w) :
    Path w T n (insert z T) := by
  induction h generalizing T with
  | get hx => exact .drop (by rw [insert_eq_of_mem (hs hx)])
  | @rem x y z n m hx hy q he hn hl ih ik =>
    have h₁ := ih hs (by omega)
    have hw' := card_insert_le x T
    have h₂ := ik (hs.trans (subset_insert x T)) (by omega)
    have hw'' := card_insert_le y (insert x T)
    have h₃ : Path w (insert y (insert x T)) 1 (insert z T) := by
      refine .one (a:=x) (b:=y) (z:=z) (by omega) (by simp) (by simp) q he hn hl ?_
      intro u hu
      simp only [mem_insert] at hu ⊢
      tauto
    exact (h₁.trans h₂).trans h₃
  | cost _ h ih => exact (ih hs (by omega)).cost h

theorem emit (h : Calc S n z) (hw : #S+n+2 ≤ w) : Path w S n (insert z S) :=
  h.emit_in (Subset.refl _) hw

theorem gather (h : ∀ z ∈ T, Calc S n z) (hw : #S+#T+n+2 ≤ w) :
    Path w S (#T*n) (T ∪ S) := by
  induction T using Finset.induction_on with
  | empty => exact (by simp; exact Path.drop (Subset.refl _))
  | @insert z T hz ih =>
    rw [card_insert_of_notMem hz] at hw ⊢
    have h₁ := ih (fun u hu => h u (mem_insert_of_mem hu)) (by omega)
    have hu := card_union_le T S
    have h₂ := (h z (mem_insert_self ..)).emit_in (w:=w) (subset_union_right (s₁:=T) (s₂:=S))
      (by omega)
    rw [Nat.add_mul,one_mul,insert_union]
    exact h₁.trans h₂

theorem collect (h : ∀ z ∈ T, Calc S n z) (hw : #S+#T+n+2 ≤ w) :
    Path w S (#T*n) T := (gather h hw).finish subset_union_left

end Calc


/-- E is the grid spacing for the current clock position. Clean registers
are the undisplaced numerical values. The multipliers form a finite list. -/
def mark (E : ℝ) (a : ℕ) : ℝ := a*E

abbrev base (E : ℝ) := mark E 16777216

def unit (B : ℕ) (E : ℝ) : ℝ := mark E 65536 / (B:ℝ)^24

structure Clean (S : Finset ℝ) (E : ℝ) (F : Finset ℕ) : Prop where
  pos : 0 < E
  zero : 0 ∈ F
  mem : ∀ m ∈ F, ∀ a b : ℕ, a ≤ 67108864 → 0 < b → b ≤ 67108864 →
    mark E (m*a+b) ∈ S

namespace Clean

variable {E : ℝ} {F : Finset ℕ} {c k a b : ℕ} (H : Clean S E F)

include H

theorem scale (hm : m ∈ F) (a b : ℕ) (ha : a ≤ 67108864) (hb : 0 < b)
    (hb' : b ≤ 67108864) : Calc S 0 (((m:ℝ)*a+b)*E) := by
  have h := H.mem m hm a b ha hb hb'
  simp only [mark,Nat.cast_add,Nat.cast_mul] at h
  exact .get h

theorem plain (a : ℕ) (ha : 0 < a) (ha' : a ≤ 67108864) : Calc S 0 (mark E a) := by
  exact .get (by simpa using H.mem 0 H.zero 0 a (by decide) ha ha')

theorem move (hx : Calc S n (mark E a + x)) (hs : |x| ≤ E)
    (ha : a ≤ 16777216) (hb : 2 ≤ b) (h : 3*b ≤ a) :
    Calc S (n+1) (mark E b + x) := by
  have hc := H.plain (a-b) (by omega) (by omega)
  have he := H.pos
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  have h1 := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ b by exact_mod_cast hb) he.le
  have h2 := mul_le_mul_of_nonneg_right (show (3:ℝ)*b ≤ a by exact_mod_cast h) he.le
  refine hx.diff hc ?_ ?_ ?_
  · unfold mark
    rw [Nat.cast_sub (by omega)]
    ring
  · unfold mark; linarith
  · unfold mark
    rw [Nat.cast_sub (by omega)]
    linarith

theorem flip (hx : Calc S n (mark E a + x)) (hs : |x| ≤ E)
    (ha : a ≤ 16777216) (hb : 2 ≤ b) (h : 3*b ≤ a) :
    Calc S (n+1) (mark E b + -x) := by
  have hc := H.plain (a+b) (by omega) (by omega)
  have he := H.pos
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  have h1 := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ b by exact_mod_cast hb) he.le
  have h2 := mul_le_mul_of_nonneg_right (show (3:ℝ)*b ≤ a by exact_mod_cast h) he.le
  rw [← Nat.zero_add n]
  refine hc.diff hx ?_ ?_ ?_
  · unfold mark
    rw [Nat.cast_add]
    ring
  · unfold mark; linarith
  · unfold mark; linarith


theorem amplify (hm : m ∈ F) (hb : 3 ≤ b) (hb' : b ≤ 1048576)
    (hx : Calc S n (mark E (2*b)+x)) (hs : |x| ≤ E) (ht : |(m:ℝ)*x| ≤ E) :
    Calc S (n+1) (mark E b + -((m:ℝ)*x)) := by
  have hc := H.scale hm (2*b) b (by omega) (by omega) (by omega)
  have he := H.pos
  have h1 := mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ b by exact_mod_cast hb) he.le
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hs
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  rw [← Nat.zero_add n]
  refine hc.rem hx m ?_ ?_ ?_
  · unfold mark
    push_cast
    ring
  · unfold mark; linarith
  · unfold mark; push_cast; linarith


theorem add (hx : base E+x ∈ S) (hy : base E+y ∈ S)
    (hs : |x| ≤ E) (ht : |y| ≤ E) : Calc S 3 (mark E 32 + (x+y)) := by
  have h₁ := H.move (b:=96) (.get hx) hs le_rfl (by decide) (by decide)
  have h₂ := H.flip (b:=64) (.get hy) ht le_rfl (by decide) (by decide)
  have he := H.pos
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hs
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp ht
  refine h₁.diff h₂ ?_ ?_ ?_ <;> norm_num [mark] <;> linarith

theorem sub (hx : base E+x ∈ S) (hy : base E+y ∈ S)
    (hs : |x| ≤ E) (ht : |y| ≤ E) : Calc S 3 (mark E 32 + (x-y)) := by
  have h₁ := H.move (b:=96) (.get hx) hs le_rfl (by decide) (by decide)
  have h₂ := H.move (b:=64) (.get hy) ht le_rfl (by decide) (by decide)
  have he := H.pos
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hs
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp ht
  refine h₁.diff h₂ ?_ ?_ ?_ <;> norm_num [mark] <;> linarith

theorem times (hm : m ∈ F) (hx : base E+x ∈ S) (hs : |x| ≤ E) (ht : |(m:ℝ)*x| ≤ E) :
    Calc S 2 (mark E 32 + m*x) := by
  have h := H.flip (b:=64) (.get hx) hs le_rfl (by decide) (by decide)
  simpa using H.amplify (b:=32) hm (by decide) (by decide) h
    (by rwa [abs_neg]) (by rwa [mul_neg,abs_neg])

theorem take (hx : base E+x ∈ S) (hs : |x| ≤ E) (hp : 0 ≤ x) :
    Calc S 1 x := by
  have h := H.plain 16777216 (by decide) (by decide)
  have he := H.pos
  exact (Calc.get hx).diff h (by simp [base]) hp
    (by norm_num [mark]; linarith [le_abs_self x])

end Clean

/-- Subtract two displaced multiples, retaining their difference as a
displacement. This also works for fixed Fibonacci coefficients. -/
theorem compare_amps {E : ℝ} {F : Finset ℕ} {a b i j : ℕ}
    (H : Clean S E F) (hi : i ∈ F) (hj : j ∈ F)
    (hx : Calc S a (mark E 32+x)) (hy : Calc S b (mark E 32+y))
    (hs : |x| ≤ E) (ht : |y| ≤ E) (hi' : 8*|(i:ℝ)*x| ≤ E) (hj' : 8*|(j:ℝ)*y| ≤ E) :
    Calc S (a+b+5) (mark E 2 + (j*y-i*x)) := by
  have he := H.pos
  have h₁ := H.amplify (b:=5) hi (by decide) (by decide)
    (H.move hx hs (by decide) (by decide) (by decide)) hs (by linarith)
  have h₂ := H.amplify (b:=3) hj (by decide) (by decide)
    (H.move hy ht (by decide) (by decide) (by decide)) ht (by linarith)
  have ht₁ := abs_le.mp (show |(i:ℝ)*x| ≤ E/8 by linarith)
  have ht₂ := abs_le.mp (show |(j:ℝ)*y| ≤ E/8 by linarith)
  rw [show a+b+5 = a+1+1+(b+1+1)+1 by omega]
  refine h₁.diff h₂ ?_ ?_ ?_ <;> norm_num [mark] <;> linarith


/-- The crucial probe. The two dividends and the divisor and its
displaced version are already available. The center U of the first
remainder is unknown. Subtracting the two remainders cancels U exactly. -/
theorem probe {E A D U z : ℝ} {F : Finset ℕ} {c p q : ℕ}
    (H : Clean S E F) (hc : c ∈ F) (hq : q = c+p)
    (hA : A ∈ S) (hA' : A+mark E 64 ∈ S)
    (hD : Calc S n D) (hD' : Calc S m (D+z))
    (he : U = A - q*D) (hlo : 512*E ≤ U) (hhi : U+256*E ≤ D)
    (hz : base E + z ∈ S) (hs : |z| ≤ E) (ht : |(q:ℝ)*z| ≤ E) :
    Calc S (n+m+6) (mark E 32 + p*z) := by
  have hpos := H.pos
  have ht' : |(c:ℝ)*z| ≤ E := by
    rw [abs_mul,Nat.abs_cast] at ht ⊢
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (show c ≤ q by omega)) (abs_nonneg z)).trans ht
  have h₁ := H.amplify (b:=96) hc (by decide) (by decide)
    (H.move (.get hz) hs le_rfl (by decide) (by decide)) hs ht'
  have h₂ := (Calc.get hA).rem hD q he (by linarith) (by linarith)
  have he' : U + mark E 64 - q*z = A+mark E 64 - q*(D+z) := by
    rw [he]
    ring
  have hzt := abs_le.mp ht
  have hzt' := abs_le.mp ht'
  have hzs := abs_le.mp hs
  have h₃ := (Calc.get hA').rem hD' q he'
    (by norm_num [mark]; linarith) (by norm_num [mark]; linarith)
  have h₄ := h₃.diff h₂ (z:=mark E 64 - q*z) (by ring)
    (by norm_num [mark]; linarith) (by norm_num [mark]; linarith)
  rw [show n+m+6 = (0+1+1)+((0+m+1)+(0+n+1)+1)+1 by omega]
  have hv : mark E 32 + p*z = (mark E 96 + -((c:ℝ)*z)) - (mark E 64 - q*z) := by
    rw [hq]
    norm_num [mark]
    ring
  refine h₁.diff h₄ hv ?_ ?_ <;> rw [hv] <;> norm_num [mark] <;> linarith


/-- With the appropriate phase the quotient offset is the desired
integer. The inequalities hold even at exact rounding boundaries. -/
private theorem phase (x : ℝ) (hx : 0 ≤ x) :
    ∃ c : ℕ, c ≤ 1 ∧
      1/4 ≤ x-⌊x⌋₊+(2*(c:ℝ)+1)/4-c ∧ x-⌊x⌋₊+(2*(c:ℝ)+1)/4-c ≤ 3/4 := by
  have h₁ := Nat.floor_le hx
  have h₂ := Nat.lt_floor_add_one x
  by_cases h : x-⌊x⌋₊ ≤ (1:ℝ)/2
  · refine ⟨0,by decide,?_⟩
    push_cast
    constructor <;> linarith
  · refine ⟨1,by decide,?_⟩
    push_cast
    constructor <;> linarith

theorem measured {E x z δ : ℝ} {F : Finset ℕ} {j L s : ℕ}
    (H : Clean S E F) (hj : 1024 ≤ j) (hj' : j ≤ 16384)
    (hL : L ∈ F) (hL' : L+1 ∈ F) (hs : 0 < s)
    (hx : 0 ≤ x) (hsmall : 16*(x+2)^2 ≤ (L:ℝ)*s)
    (hd : (L:ℝ)*s*δ = x*mark E (4*j))
    (hD : Calc S n (mark E (4*j)-δ)) (hD' : Calc S m (mark E (4*j)-δ+z))
    (hz : base E + z ∈ S) (hz' : |z| ≤ E) (ht : ((L:ℝ)+x+2)*|z| ≤ E) :
    Calc S (n+m+6) (mark E 32 + ↑⌊x/s⌋₊*z) := by
  have he := H.pos
  let Ω := mark E (4*j)
  have hΩ : 4096*E ≤ Ω := by
    unfold Ω mark
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4096 ≤ 4*j by omega)) he.le
  have hpos : 0 < Ω := by linarith
  have hprod : 0 < (L:ℝ)*s := by nlinarith
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_right (by rw [hd]; exact mul_nonneg hx hpos.le) hprod
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  let y := x/s
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ x := div_le_self hx hs1
  obtain ⟨c,hc,hl,hu⟩ := phase y hy
  let p := ⌊y⌋₊
  let q := L+c+p
  let A := mark E (L*(4*j)+(2*c+1)*j)
  let f := y - p + (2*(c:ℝ)+1)/4-c
  let U := f*Ω + (c+(p:ℝ))*δ
  have hc' : (c:ℝ) ≤ 1 := by exact_mod_cast hc
  have hp : (p:ℝ) ≤ x := (Nat.floor_le hy).trans hy'
  have hΔ : (L:ℝ)*δ = y*Ω := by
    unfold y
    have : (s:ℝ) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div,eq_div_iff this]
    unfold Ω
    rw [← hd]
    ring
  have hU : U = A - q*(Ω-δ) := by
    have hA : A = ((L:ℝ)+(2*(c:ℝ)+1)/4)*Ω := by
      unfold A Ω mark
      push_cast
      ring
    rw [hA]
    unfold U f q
    push_cast
    linarith
  have hlow : 512*E ≤ U := by
    have h := mul_le_mul_of_nonneg_right (show 1/4 ≤ f from hl) hpos.le
    unfold U
    linarith [mul_nonneg (show 0 ≤ (c:ℝ)+p by positivity) hδ]
  have hhi : U+256*E ≤ Ω-δ := by
    have h := mul_le_mul_of_nonneg_right (show f ≤ 3/4 from hu) hpos.le
    have h₁ : 16*((c:ℝ)+p+1)*x ≤ (L:ℝ)*s := by nlinarith
    have h₂ : 16*((c:ℝ)+p+1)*δ ≤ Ω := by
      apply le_of_mul_le_mul_left _ hprod
      have hv := mul_le_mul_of_nonneg_right h₁ hpos.le
      change (L:ℝ)*s*δ = x*Ω at hd
      linear_combination hv + 16*((c:ℝ)+p+1)*hd
    unfold U
    linarith
  have hcL : L+c ∈ F := by
    rcases (show c = 0 ∨ c = 1 by omega) with h|h <;> simp [h,hL,hL']
  have hA : A ∈ S := H.mem L hL _ _ (by omega) (by positivity) (by
    interval_cases c <;> omega)
  have hA' : A+mark E 64 ∈ S := by
    have hm := H.mem L hL (4*j) ((2*c+1)*j+64) (by omega) (by omega) (by
      interval_cases c <;> omega)
    unfold A mark
    unfold mark at hm
    rw [← Nat.add_assoc,Nat.cast_add,add_mul] at hm
    exact hm
  have ht' : |(q:ℝ)*z| ≤ E := by
    rw [abs_mul,Nat.abs_cast]
    apply le_trans _ ht
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    unfold q
    push_cast
    linarith
  exact probe H hcL (p:=p) rfl hA hA' hD hD' hU hlow hhi hz hz' ht'

end ShortGCD.FixedRegister.Pulses
