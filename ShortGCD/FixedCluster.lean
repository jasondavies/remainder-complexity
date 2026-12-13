module

public import ShortGCD.FixedAverages

@[expose] public section

/-! # A positive cluster with two independent differences

A carry in the recurrence modulo one has to occur fairly near every
sufficiently late well-controlled site. Therefore the fractional parts
cannot tend to zero. Their coefficient vectors cannot all lie on a line
in any neighborhood of a positive cluster point.
-/

noncomputable section

namespace ShortGCD.FixedRegister

open Finset Filter
open scoped Topology

variable {t : ℝ} {s : ℕ → ℝ} {e p : ℕ → ℕ} {i j k : ℕ}

namespace Cluster


private theorem growth (hs : ∀ i, 0 < s i)
    (hn : ∀ j, i ≤ j → j < k → s j + s (j+1) ≤ s (j+2))
    (n : ℕ) (hl : i+2*n+2 ≤ k+1) :
    2^n*s i ≤ s (i+2*n+2) := by
  induction n with
  | zero =>
    simp only [pow_zero,one_mul,Nat.mul_zero,Nat.add_zero]
    linarith [hn i (by omega) (by omega),hs (i+1)]
  | succ n ih =>
    have h₁ := hn (i+2*n+1) (by omega) (by omega)
    have h₂ := hn (i+2*n+2) (by omega) (by omega)
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ',mul_assoc]
    have hh := ih (by omega)
    linarith [hs (i+2*n+1)]

/-- A carry means that the sum did not stay strictly below one. -/
private def Carry (s : ℕ → ℝ) (p : ℕ → ℕ) (j : ℕ) : Prop :=
  1 ≤ (p j:ℝ)*s (j+1) + s j

private theorem exists_carry (hs : ∀ j, 0 < s j) (hb : ∀ j, s j < 1)
    (hp : ∀ j, 0 < p j)
    (hr : ∀ j, ¬Carry s p j → s (j+2) = p j*s (j+1) + s j)
    (i : ℕ) : ∃ j ≥ i, Carry s p j := by
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/s i) (by norm_num : (1:ℝ) < 2)
  have hg := growth (k:=i+2*n+2) (i:=i) hs (fun j hij _ => by
    rw [hr j (h j hij)]
    have h1 : (1:ℝ) ≤ p j := by exact_mod_cast hp j
    linarith [le_mul_of_one_le_left (hs (j+1)).le h1]) n (by omega)
  exact ((div_lt_iff₀ (hs i)).mp hn).not_ge (hg.trans (hb _).le)


private theorem substantial (hs : ∀ j, 0 < s j) (hb : ∀ j, s j < 1)
    (hp : ∀ j, 0 < p j) (he : ∀ j, p j ≤ 2^(e j))
    (hr : ∀ j, ¬Carry s p j → s (j+2) = p j*s (j+1) + s j)
    (hc : Averages.Controlled e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∃ j ≥ n, δ ≤ s j := by
  classical
  obtain ⟨K,hK⟩ := hc
  let δ : ℝ := 1/(2:ℝ)^(2*K+4)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro n
  by_contra! hn
  obtain ⟨l,hl,hcarry⟩ := exists_carry hs hb hp hr n
  obtain ⟨g,hg,hsite⟩ := hK l
  let j := Nat.findGreatest (Carry s p) g
  have hj : Carry s p j := Nat.findGreatest_spec (P:=Carry s p) hg hcarry
  have hjl : l ≤ j := Nat.le_findGreatest (P:=Carry s p) hg hcarry
  have hjg : j ≤ g := Nat.findGreatest_le _
  have hδ : δ ≤ 1/2 := by
    have h : (2:ℝ)^1 ≤ 2^(2*K+4) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_one] at h
    exact one_div_le_one_div_of_le (by norm_num) h
  have hpow : 1 ≤ 2^(e j + 1)*s (j+1) := by
    have he' : (p j : ℝ) ≤ 2^(e j) := by exact_mod_cast he j
    unfold Carry at hj
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_right he' (hs (j+1)).le,hn j (by omega)]
  have hgap : g < j+2*(e j)+4 := by
    by_contra! h
    have hg' := growth (i:=j+1) (k:=g+1) hs (fun i hi hi' => by
      have hnoc : ¬Carry s p i :=
        Nat.findGreatest_is_greatest (P:=Carry s p) (show j < i by omega) (by omega)
      rw [hr i hnoc]
      have h1 : (1:ℝ) ≤ p i := by exact_mod_cast hp i
      linarith [le_mul_of_one_le_left (hs (i+1)).le h1]) (e j+1) (by omega)
    exact (hpow.trans hg').not_gt (hb _)
  have hle : e j + 1 ≤ 2*K+4 := by
    have := hsite j
    omega
  have hpow' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hle
  have hlt := (lt_div_iff₀' (by positivity : (0:ℝ) < 2^(2*K+4))).mp (hn (j+1) (by omega))
  exact hlt.not_ge (hpow.trans (mul_le_mul_of_nonneg_right hpow' (hs _).le))


/-- Slope b means that u agrees with b t modulo the integers.
The intercept can be negative. -/
def Slope (t u : ℝ) (b : ℤ) : Prop := ∃ a : ℤ, u = a+b*t

variable {x y z : ℝ} {a b c : ℤ}

theorem Slope.sub (h : Slope t x a) (g : Slope t y b) : Slope t (x-y) (a-b) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := g
  exact ⟨u-v,by push_cast; ring⟩

theorem Slope.add_mul (h : Slope t x a) (g : Slope t y b) (q : ℕ) :
    Slope t (q*x+y) (q*a+b) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := g
  exact ⟨q*u+v,by push_cast; ring⟩

theorem Slope.fract (h : Slope t x a) : Slope t (Int.fract x) a := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u-⌊x⌋,?_⟩
  rw [Int.fract]
  push_cast
  linarith

theorem Slope.zero (ht : Irrational t) (h : Slope t 0 a) : a = 0 := by
  obtain ⟨u,hu⟩ := h
  by_contra ha
  apply ht.ne_rational (-u) a
  rw [eq_div_iff (by exact_mod_cast ha),Int.cast_neg]
  linarith

theorem Slope.distinct (ht : Irrational t)
    (h : Slope t x a) (g : Slope t y b) (hab : a ≠ b) : x ≠ y := by
  rintro rfl
  have hz := h.sub g
  rw [sub_self] at hz
  exact hab (sub_eq_zero.mp (hz.zero ht))

theorem Slope.ratio (ht : Irrational t) (h : Slope t x a) (g : Slope t y b)
    (hx : 0 < x) (hne : x*b ≠ y*a) : Irrational (y/x) := by
  rw [irrational_iff_ne_rational]
  intro u v hv he
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  have he' := (div_eq_div_iff hx.ne' hv').mp he
  have hz : Slope t 0 (v*b-u*a) := by
    obtain ⟨k,hk⟩ := h
    obtain ⟨l,hl⟩ := g
    refine ⟨v*l-u*k,?_⟩
    push_cast
    linear_combination -he' + (v:ℝ)*hl - (u:ℝ)*hk
  have hba : (v:ℝ)*b-u*a = 0 := by exact_mod_cast hz.zero ht
  apply hne
  apply mul_left_cancel₀ hv'
  linear_combination (x:ℝ)*hba - (a:ℝ)*he'

/-- The signed area, with the real value and the slope as coordinates. -/
def Area (s b : ℕ → ℝ) (i j k : ℕ) : ℝ :=
  (s j - s i)*(b k - b i) - (s k - s i)*(b j - b i)

private theorem swap12 {b : ℕ → ℝ} (h : Area s b i j k ≠ 0) : Area s b j i k ≠ 0 := by
  unfold Area at *
  intro he
  apply h
  linear_combination -he

private theorem swap23 {b : ℕ → ℝ} (h : Area s b i j k ≠ 0) : Area s b i k j ≠ 0 := by
  unfold Area at *
  intro he
  apply h
  linear_combination -he


private theorem order {b : ℕ → ℝ} {P : ℕ → Prop}
    (hi : P i) (hj : P j) (hk : P k)
    (hij : s i ≠ s j) (hjk : s j ≠ s k) (hik : s i ≠ s k)
    (ha : Area s b i j k ≠ 0) :
    ∃ i j k, P i ∧ P j ∧ P k ∧ s i < s j ∧ s j < s k ∧ Area s b i j k ≠ 0 := by
  rcases hij.lt_or_gt with hij|hij
  · rcases hjk.lt_or_gt with hjk|hjk
    · exact ⟨i,j,k,hi,hj,hk,hij,hjk,ha⟩
    rcases hik.lt_or_gt with hik|hik
    · exact ⟨i,k,j,hi,hk,hj,hik,hjk,swap23 ha⟩
    · exact ⟨k,i,j,hk,hi,hj,hik,hij,swap12 (swap23 ha)⟩
  · rcases hik.lt_or_gt with hik|hik
    · exact ⟨j,i,k,hj,hi,hk,hij,hik,swap12 ha⟩
    rcases hjk.lt_or_gt with hjk|hjk
    · exact ⟨j,k,i,hj,hk,hi,hjk,hik,swap23 (swap12 ha)⟩
    · exact ⟨k,j,i,hk,hj,hi,hjk,hij,swap12 (swap23 (swap12 ha))⟩

/-- A line meeting an arbitrarily high slope cannot contain a bounded
infinite family of distinct values. -/
private theorem area_large {b : ℕ → ℝ} (hs : ∀ i, 0 < s i) (hb : ∀ i, s i < 1)
    (hij : s i ≠ s j) (ht : Tendsto b atTop atTop) :
    ∀ᶠ k in atTop, Area s b i j k ≠ 0 := by
  have hp := abs_pos.mpr (sub_ne_zero.mpr hij.symm)
  filter_upwards [ht.eventually (eventually_gt_atTop (|b j-b i|/|s j-s i| + b i))] with k hk
  intro h
  have hgt : |b j-b i|/|s j-s i| < |b k - b i| :=
    (lt_sub_iff_add_lt.mpr hk).trans_le (le_abs_self _)
  have ha : |s k - s i| ≤ 1 := abs_le.mpr ⟨by linarith [hs k,hb i],by linarith [hs i,hb k]⟩
  have he := congrArg abs (sub_eq_zero.mp h)
  rw [abs_mul,abs_mul] at he
  exact ((div_lt_iff₀' hp).mp hgt).not_ge (he.le.trans
    (mul_le_of_le_one_left (abs_nonneg _) ha))

/-- A positive cluster point with noncollinear triples in every neighborhood. -/
theorem triples {b : ℕ → ℤ} (ht : Irrational t)
    (hs : ∀ j, 0 < s j) (hb : ∀ j, s j < 1) (hp : ∀ j, 0 < p j)
    (he : ∀ j, p j ≤ 2^(e j)) (hc : Averages.Controlled e)
    (hr : ∀ j, (p j:ℝ)*s (j+1)+s j < 1 → s (j+2) = p j*s (j+1)+s j)
    (hsl : ∀ j, Slope t (s j) (b j)) (hunbounded : Tendsto (fun n => (b n:ℝ)) atTop atTop) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ i j k, |s i-α| < ε ∧ |s j-α| < ε ∧ |s k-α| < ε ∧
        s i < s j ∧ s j < s k ∧ Area s (fun n => (b n:ℝ)) i j k ≠ 0 := by
  obtain ⟨δ,hδ,hl⟩ := substantial hs hb hp he (fun j h => hr j (lt_of_not_ge h)) hc
  have hf : ∃ᶠ n in atTop, s n ∈ Set.Icc δ 1 := by
    rw [frequently_atTop]
    intro n
    obtain ⟨j,hj,hj'⟩ := hl n
    exact ⟨j,hj,hj',(hb _).le⟩
  obtain ⟨α,⟨hα,hα'⟩,f,hf,hlim⟩ := isCompact_Icc.tendsto_subseq' hf
  refine ⟨α,hδ.trans_le hα,hα',?_⟩
  intro ε hε
  let P := fun i => |s i-α| < ε
  have near : ∀ᶠ n in atTop, P (f n) := by
    simpa [P,Real.dist_eq,Function.comp_def] using Metric.tendsto_nhds.mp hlim ε hε
  have hinf := hunbounded.comp hf.tendsto_atTop
  obtain ⟨m,hi⟩ := near.exists
  let i := f m
  obtain ⟨n,hj,hji⟩ := (near.and (hinf.eventually (eventually_gt_atTop (b i:ℝ)))).exists
  let j := f n
  have hij : b i < b j := by exact_mod_cast (show (b i:ℝ) < b j from hji)
  have hij' : s i ≠ s j := (hsl _).distinct ht (hsl _) hij.ne
  have ha := hf.tendsto_atTop.eventually (area_large hs hb hij' hunbounded)
  obtain ⟨l,⟨hk,hkj⟩,harea⟩ :=
    ((near.and (hinf.eventually (eventually_gt_atTop (b j:ℝ)))).and ha).exists
  have hjk : b j < b (f l) := by exact_mod_cast (show (b j:ℝ) < b (f l) from hkj)
  exact order (P:=P) hi hj hk hij' ((hsl _).distinct ht (hsl _) hjk.ne)
    ((hsl _).distinct ht (hsl _) (hij.trans hjk).ne) harea


/-- A family of actual scaled computations converging coordinatewise to the
two lists, together with integer slopes for the second list. -/
structure Replay (t : ℝ) (V s : ℕ → ℝ) (b : ℕ → ℤ) where
  r : ℕ → ℝ
  hr : ∀ n, 0 < r n
  old : ℕ → ℕ → ℝ
  oldLim : ∀ j, Tendsto (old j) atTop (𝓝 (V j))
  fetch : ∀ j, ∀ᶠ n in atTop, Supply (source t (r n)) (old j n)
  u : ℕ → ℕ → ℝ
  v : ℕ → ℝ
  irr : ∀ n, Irrational (v n)
  lim : ∀ j, Tendsto (u j) atTop (𝓝 (s j))
  get : ∀ j, ∀ᶠ n in atTop, Supply (source t (r n)) (u j n) ∧ Slope (v n) (u j n) (b j)

namespace Replay

variable {V : ℕ → ℝ} {b : ℕ → ℤ} (r : Replay t V s b)
variable {α ε : ℝ}

private theorem realize (hi : |s i-α| < ε) (hj : |s j-α| < ε) (hk : |s k-α| < ε)
    (hij : s i < s j) (hjk : s j < s k)
    (ha : Area s (fun n => (b n:ℝ)) i j k ≠ 0) :
    ∀ᶠ n in atTop, ∃ c x y : ℝ, |c-α| < ε ∧ |c+x-α| < ε ∧ |c+y-α| < ε ∧
      Units y x ∧ y < x ∧ Supply (source t (r.r n)) c ∧
        Supply (source t (r.r n)) (c+x) ∧ Supply (source t (r.r n)) (c+y) := by
  have hl (l : ℕ) (h : |s l-α| < ε) : ∀ᶠ n in atTop, |r.u l n-α| < ε :=
    ((r.lim l).sub tendsto_const_nhds).abs.eventually (gt_mem_nhds h)
  have hA : Tendsto (fun n => Area (fun a => r.u a n) (fun a => (b a:ℝ)) i j k)
      atTop (𝓝 (Area s (fun a => (b a:ℝ)) i j k)) := by
    exact (((r.lim j).sub (r.lim i)).mul tendsto_const_nhds).sub
      (((r.lim k).sub (r.lim i)).mul tendsto_const_nhds)
  filter_upwards [r.get i,r.get j,r.get k,hl i hi,hl j hj,hl k hk,
    (r.lim i).eventually_lt (r.lim j) hij,(r.lim j).eventually_lt (r.lim k) hjk,
    hA.eventually (eventually_ne_nhds ha)] with n h₁ h₂ h₃ hi hj hk hij hjk ha
  refine ⟨r.u i n,r.u k n - r.u i n,r.u j n - r.u i n,hi,
    by simpa,by simpa,⟨sub_pos.mpr (hij.trans hjk),sub_pos.mpr hij,?_⟩,
    sub_lt_sub_right hjk _,h₁.1,by simpa using h₃.1,by simpa using h₂.1⟩
  refine (h₃.2.sub h₁.2).ratio (r.irr n) (h₂.2.sub h₁.2) (sub_pos.mpr (hij.trans hjk)) ?_
  rw [Int.cast_sub,Int.cast_sub]
  exact (sub_ne_zero.mp ha).symm

private theorem approx {f : ℕ → ℝ} (h : ∀ n : ℕ, |f n-α| < 1/(n+1:ℝ)) :
    Tendsto f atTop (𝓝 α) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact (h n).trans hn

include r in
theorem seed (h : ∀ ε : ℝ, 0 < ε →
      ∃ i j k, |s i-α| < ε ∧ |s j-α| < ε ∧ |s k-α| < ε ∧
        s i < s j ∧ s j < s k ∧ Area s (fun n => (b n:ℝ)) i j k ≠ 0) :
    Nonempty (Seed t V α) := by
  let d := fun n : ℕ => 1/(n+1:ℝ)
  have aux (n : ℕ) : ∃ m ≥ n, ∃ c x y : ℝ, |c-α| < d n ∧ |c+x-α| < d n ∧
      |c+y-α| < d n ∧ Units y x ∧ y < x ∧ Supply (source t (r.r m)) c ∧
      Supply (source t (r.r m)) (c+x) ∧ Supply (source t (r.r m)) (c+y) := by
    obtain ⟨i,j,k,hi,hj,hk,hij,hjk,ha⟩ := h (d n) (by unfold d; positivity)
    exact ((eventually_ge_atTop n).and (r.realize hi hj hk hij hjk ha)).exists
  choose m hm c x y hc hx hy hind hlt h1 h2 h3 using aux
  have ht : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hc' := approx hc
  refine ⟨⟨r.r ∘ m,fun n => r.hr _,fun j => r.old j ∘ m,
    fun j => (r.oldLim j).comp ht,fun j => ht.eventually (r.fetch j),
    c,x,y,hc',?_,?_,.of_forall (fun n => ⟨hind n,hlt n⟩),
    .of_forall (fun n => ⟨h1 n,h2 n,h3 n⟩)⟩⟩
  · simpa using (approx (f:=fun n => c n+x n) hx).sub hc'
  · simpa using (approx (f:=fun n => c n+y n) hy).sub hc'

end Replay

end Cluster

end ShortGCD.FixedRegister
