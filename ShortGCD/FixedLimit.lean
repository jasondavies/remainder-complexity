module

public import ShortGCD.FixedEuclid
public import ShortGCD.FixedCluster

@[expose] public section

/-! # Two-sided Euclidean limits

Take longer and longer windows from the original descent, normalizing
the third forward value to one. The two quotient sequences stabilize
on every finite set. We take one more real limit and use the recurrences
to obtain all the other real limits.
-/

noncomputable section

namespace ShortGCD.FixedRegister

open Finset Filter
open scoped Topology
open Averages

variable {t : ℝ} {K : ℕ} {p q f g h : ℕ → ℕ}

private theorem digit_subseq {u : ℕ → ℕ → ℕ}
    (hl : ∀ n, Light K (fun j => bits (u n j)) n) :
    ∃ (a f : ℕ → ℕ), StrictMono f ∧
      (∀ j, ∀ᶠ n in atTop, u (f n) j = a j) ∧ Controlled (fun j => bits (a j)) := by
  let B := fun j => 2^(K+j+1)
  let v := fun n j => min (u n j) (B j)
  have hb : ∀ n, v n ∈ Set.Icc (0:ℕ → ℕ) B :=
    fun _ => ⟨fun _ => Nat.zero_le _,fun _ => min_le_right ..⟩
  obtain ⟨a,_,f,hf,hlim⟩ := isCompact_Icc.tendsto_subseq hb
  have he (j : ℕ) : ∀ᶠ n in atTop, u (f n) j = a j := by
    have ht : Tendsto (fun n => v (f n) j) atTop (𝓝 (a j)) :=
      tendsto_pi_nhds.mp hlim j
    have ht' : ∀ᶠ n in atTop, v (f n) j = a j :=
      ht.eventually (show ∀ᶠ x in 𝓝 (a j), x = a j by simp [nhds_discrete])
    filter_upwards [ht',hf.tendsto_atTop.eventually (eventually_gt_atTop j)] with n hn hlj
    have h₁ := small_of_penalty ((hl (f n)).bound hlj)
    have h₂ : u (f n) j ≤ B j :=
      (pow_bits _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [← hn]
    exact (min_eq_left h₂).symm
  refine ⟨a,f,hf,he,controlled (K:=K) ?_⟩
  intro n m hm
  have he' : ∀ᶠ l in atTop, ∀ j ∈ range m, u (f l) j = a j :=
    (eventually_all_finset _).mpr (fun j _ => he j)
  obtain ⟨l,h₁,h₂⟩ := (he'.and (hf.tendsto_atTop.eventually (eventually_ge_atTop m))).exists
  apply le_trans _ (hl (f l) m h₂)
  apply sum_le_sum
  intro j hj
  dsimp
  rw [h₁ j hj]

/-- V i is the limit of the value at offset i from h, divided by the value at offset 2. -/
def front (t : ℝ) (h : ℕ → ℕ) (j n : ℕ) : ℝ :=
  (euclid t (h n + 2))⁻¹ * euclid t (h n + j)

/-- W 0 and W 1 agree with V 1 and V 0. The subsequent values are older. -/
def back (t : ℝ) (h : ℕ → ℕ) (j n : ℕ) : ℝ :=
  (euclid t (h n + 2))⁻¹ * euclid t (h n + 1 - j)

structure WindowLimit (t : ℝ) where
  h : ℕ → ℕ
  high : Tendsto h atTop atTop
  p : ℕ → ℕ
  q : ℕ → ℕ
  forward : ∀ j, ∀ᶠ n in atTop, digit t (h n + j) = p j
  backward : ∀ j, ∀ᶠ n in atTop, digit t (h n - 1 - j) = q j
  goodP : Controlled (fun j => bits (p j))
  goodQ : Controlled (fun j => bits (q j))
  a : ℝ
  lim : Tendsto (front t h 3) atTop (𝓝 a)


namespace WindowLimit

theorem exists_of_bound (ht : t ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational t) {C : ℕ}
    (hC : ∀ n, psum (fun i => bits (digit t i)) n ≤ C*n) : Nonempty (WindowLimit t) := by
  obtain ⟨K,hK⟩ := windows hC
  choose H hH h₁ h₂ using hK
  obtain ⟨P,f,hf,hf',hp⟩ := digit_subseq (u:=fun n j => digit t (H n+j)) h₁
  have h₂' (n : ℕ) : Light K (fun j => bits (digit t (H (f n)-1-j))) n :=
    fun m hm => h₂ (f n) m (hm.trans (hf.id_le _))
  obtain ⟨Q,g,hg,hg',hq⟩ := digit_subseq (u:=fun n j => digit t (H (f n)-1-j)) h₂'
  let J := H ∘ f ∘ g
  have hb (n : ℕ) : front t J 3 n ∈ Set.Icc (0:ℝ) 1 := by
    have hw := euclid.pos ht hi (J n+2)
    have hz := euclid.pos ht hi (J n+3)
    unfold front
    exact ⟨by positivity,(inv_mul_le_iff₀ hw).mpr
      (by simpa using ((euclid.descent ht hi).lt (J n+2)).le)⟩
  obtain ⟨a,_,l,hl,hl'⟩ := isCompact_Icc.tendsto_subseq hb
  have hH' : Tendsto H atTop atTop := tendsto_atTop_mono hH tendsto_id
  exact ⟨⟨J ∘ l,hH'.comp (hf.tendsto_atTop.comp (hg.tendsto_atTop.comp hl.tendsto_atTop)),
    P,Q,fun j => (hg.tendsto_atTop.comp hl.tendsto_atTop).eventually (hf' j),
    fun j => hl.tendsto_atTop.eventually (hg' j),hp,hq,a,hl'⟩⟩

theorem exists_of_slow (ht : t ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational t)
    (hs : ¬UnboundedRate 22 t) : Nonempty (WindowLimit t) := by
  obtain ⟨C,hC⟩ := euclid.prefix_bound ht hi hs
  exact exists_of_bound ht hi hC

variable (L : WindowLimit t) (ht : t ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational t)

include ht hi in
theorem posP (j : ℕ) : 0 < L.p j := by
  obtain ⟨n,hn⟩ := (L.forward j).exists
  rw [← hn]
  exact euclid.digit_pos ht hi _

include ht hi in
theorem posQ (j : ℕ) : 0 < L.q j := by
  obtain ⟨n,hn⟩ := (L.backward j).exists
  rw [← hn]
  exact euclid.digit_pos ht hi _

theorem front_eq (j : ℕ) : ∀ᶠ n in atTop,
    front t L.h j n = L.p j*front t L.h (j+1) n + front t L.h (j+2) n := by
  filter_upwards [L.forward j] with n hn
  unfold front
  rw [← hn,← Nat.add_assoc,← Nat.add_assoc]
  linear_combination (euclid t (L.h n+2))⁻¹ * euclid.equation t (L.h n+j)

theorem back_eq (j : ℕ) : ∀ᶠ n in atTop,
    back t L.h (j+2) n = L.q j*back t L.h (j+1) n + back t L.h j n := by
  filter_upwards [L.backward j,L.high.eventually (eventually_gt_atTop j)] with n hn hnj
  unfold back
  rw [← hn,show L.h n+1-(j+2) = L.h n-1-j by omega,
    show L.h n+1-(j+1) = L.h n-1-j+1 by omega,show L.h n+1-j = L.h n-1-j+2 by omega]
  linear_combination (euclid t (L.h n+2))⁻¹ * euclid.equation t (L.h n-1-j)


include ht hi in
theorem unit (n : ℕ) : front t L.h 2 n = 1 := inv_mul_cancel₀ (euclid.pos ht hi _).ne'

include ht hi in
private theorem front_converges (j : ℕ) : ∃ x, Tendsto (front t L.h j) atTop (𝓝 x) := by
  have h₂ : Tendsto (front t L.h 2) atTop (𝓝 1) :=
    tendsto_nhds_of_eventually_eq (.of_forall (L.unit ht hi))
  have h₁ : Tendsto (front t L.h 1) atTop (𝓝 (L.p 1 * (1:ℝ)+L.a)) :=
    ((h₂.const_mul (L.p 1:ℝ)).add L.lim).congr' ((L.front_eq 1).mono fun _ e => e.symm)
  induction j using Nat.twoStepInduction with
  | zero =>
    exact ⟨_,((h₁.const_mul (L.p 0:ℝ)).add h₂).congr' ((L.front_eq 0).mono fun _ e => e.symm)⟩
  | one => exact ⟨_,h₁⟩
  | more i ih ih' =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := ih'
    refine ⟨_,(hx.sub (hy.const_mul (L.p i:ℝ))).congr' ?_⟩
    filter_upwards [L.front_eq i] with n hn
    linarith


include ht hi in
theorem back_converges (j : ℕ) : ∃ x, Tendsto (back t L.h j) atTop (𝓝 x) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [show back t L.h 0 = front t L.h 1 by funext n; simp [front,back]]
    exact L.front_converges ht hi 1
  | one =>
    rw [show back t L.h 1 = front t L.h 0 by funext n; simp [front,back]]
    exact L.front_converges ht hi 0
  | more i ih ih' =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := ih'
    exact ⟨_,((hy.const_mul (L.q i:ℝ)).add hx).congr' ((L.back_eq i).mono fun _ e => e.symm)⟩

include ht hi in
/-- The limiting forward sequence stays strictly positive and strictly decreasing,
even though these are open conditions. -/
theorem forward_limit :
    ∃ V, Descent V ∧ V 2 = 1 ∧ Descent.Sites V ∧
      ∀ j, Tendsto (front t L.h j) atTop (𝓝 (V j)) := by
  choose V hV using L.front_converges ht hi
  have he : V 2 = 1 := tendsto_nhds_unique (hV 2)
    (tendsto_nhds_of_eventually_eq (.of_forall (L.unit ht hi)))
  have hrec (j : ℕ) : V j = L.p j * V (j+1) + V (j+2) :=
    tendsto_nhds_unique_of_eventuallyEq (hV j)
      (((hV (j+1)).const_mul (L.p j:ℝ)).add (hV (j+2))) (L.front_eq j)
  have hn (j : ℕ) : 0 ≤ V j := ge_of_tendsto (hV j) (.of_forall fun n =>
    (mul_pos (inv_pos.mpr (euclid.pos ht hi _)) (euclid.pos ht hi _)).le)
  have hle (j : ℕ) : V (j+1) ≤ V j := by
    have hp : (1:ℝ) ≤ L.p j := by exact_mod_cast L.posP ht hi j
    linarith [hrec j,hn (j+2),le_mul_of_one_le_left (hn (j+1)) hp]
  have hp (j : ℕ) : 0 < V j := by
    induction j with
    | zero => linarith [hle 0,hle 1]
    | succ j ih =>
      by_contra! h
      have hz := le_antisymm h (hn (j+1))
      have he' := hrec j
      rw [hz,mul_zero,zero_add] at he'
      linarith [hle (j+1)]
  have hd : Descent V := by
    refine ⟨hp,?_,fun i => ⟨_,L.posP ht hi i,hrec i⟩⟩
    intro j
    have h1 : (1:ℝ) ≤ L.p j := by exact_mod_cast L.posP ht hi j
    linarith [hrec j,hp (j+2),le_mul_of_one_le_left (hn (j+1)) h1]
  refine ⟨V,hd,he,sites L.goodP hp ?_,hV⟩
  intro j
  have hb : (L.p j:ℝ)+1 ≤ 2^(bits (L.p j)) := by
    exact_mod_cast (show L.p j + 1 ≤ _ from pow_bits (L.p j))
  linarith [hrec j,hle (j+1),mul_le_mul_of_nonneg_right hb (hn (j+1))]

open Cluster

variable {V W : ℕ → ℝ}


private def slope (j : ℕ) : ℤ :=
  Nat.twoStepInduction (motive:=fun _ => ℤ) 1 ↑(L.p 0) (fun i a b => L.q i*b+a) j

private theorem slope_eq (j : ℕ) :
    L.slope (j+2) = L.q j * L.slope (j+1) + L.slope j := by
  simp [slope,Nat.twoStepInduction]

include ht hi in
private theorem slope_bound (j : ℕ) : 1 ≤ L.slope j ∧ (j:ℤ) ≤ L.slope j := by
  induction j using Nat.twoStepInduction with
  | zero => exact ⟨by simp [slope,Nat.twoStepInduction],by simp [slope,Nat.twoStepInduction]⟩
  | one =>
    have h := L.posP ht hi 0
    simp [slope,Nat.twoStepInduction]
    omega
  | more i ih ih' =>
    rw [L.slope_eq]
    have hp : (1:ℤ) ≤ L.q i := by exact_mod_cast L.posQ ht hi i
    have hh := le_mul_of_one_le_left (show (0:ℤ) ≤ L.slope (i+1) by omega) hp
    omega

private theorem back_zero : back t L.h 0 = front t L.h 1 := by
  funext n
  simp [front,back]

private theorem back_one : back t L.h 1 = front t L.h 0 := by
  funext n
  simp [front,back]

variable (hV : ∀ j, Tendsto (front t L.h j) atTop (𝓝 (V j)))
variable (hW : ∀ j, Tendsto (back t L.h j) atTop (𝓝 (W j)))

include hW in
private theorem W_step (j : ℕ) : W (j+2) = L.q j*W (j+1) + W j :=
  tendsto_nhds_unique_of_eventuallyEq (hW (j+2))
    (((hW (j+1)).const_mul (L.q j:ℝ)).add (hW j)) (L.back_eq j)

include hV hW in
private theorem limit_slope (hu : V 2 = 1) (j : ℕ) : Slope (V 1) (W j) (L.slope j) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    have h := hW 0
    rw [L.back_zero] at h
    exact ⟨0,by simp [slope,Nat.twoStepInduction,tendsto_nhds_unique h (hV 1)]⟩
  | one =>
    have h := hW 1
    rw [L.back_one] at h
    have h1 : W 1 = L.p 0 * V 1 + V 2 :=
      tendsto_nhds_unique_of_eventuallyEq h (((hV 1).const_mul (L.p 0:ℝ)).add (hV 2)) (L.front_eq 0)
    exact ⟨1,by simp [h1,hu,slope,Nat.twoStepInduction,add_comm]⟩
  | more j ih ih' =>
    rw [L.slope_eq,L.W_step hW]
    exact ih'.add_mul ih _

include ht hi in
private theorem actual_slope (j : ℕ) :
    ∀ᶠ n in atTop, Slope (front t L.h 1 n) (back t L.h j n) (L.slope j) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    exact .of_forall fun n => ⟨0,by simp [L.back_zero,slope,Nat.twoStepInduction]⟩
  | one =>
    filter_upwards [L.front_eq 0] with n hn
    rw [L.back_one,hn]
    exact ⟨1,by simp [L.unit ht hi,slope,Nat.twoStepInduction,add_comm]⟩
  | more j ih ih' =>
    filter_upwards [ih,ih',L.back_eq j] with n hn hn' h
    rw [L.slope_eq,h]
    exact hn'.add_mul hn _

private theorem frac_step {x y : ℝ} {q : ℕ}
    (h : (q:ℝ)*Int.fract x + Int.fract y < 1) :
    Int.fract ((q:ℝ)*x+y) = q*Int.fract x + Int.fract y := by
  have hx := Int.fract_nonneg x
  have hy := Int.fract_nonneg y
  calc
    _ = Int.fract ((q:ℝ)*Int.fract x+Int.fract y) := by
      apply Int.fract_eq_fract.mpr
      exact ⟨q*⌊x⌋+⌊y⌋,by simp only [Int.fract]; push_cast; ring⟩
    _ = _ := Int.fract_eq_self.mpr ⟨by positivity,h⟩


include hV hW ht hi in
private theorem replay (hpos : ∀ i, 0 < Int.fract (W i)) :
    Nonempty (Replay t V (fun i => Int.fract (W i)) L.slope) := by
  let r := fun n => (euclid t (L.h n+2))⁻¹
  have hr : ∀ n, 0 < r n := fun n => inv_pos.mpr (euclid.pos ht hi _)
  refine ⟨⟨r,hr,front t L.h,hV,?_,fun j n => Int.fract (back t L.h j n),
    front t L.h 1,?_,?_,?_⟩⟩
  · exact fun j => .of_forall fun n => euclid.supply ht hi _ (hr n) (L.h n+j)
  · intro n
    rw [front,inv_mul_eq_div]
    exact (euclid.descent ht hi).ratio (L.h n+1)
  · intro j
    exact (continuousAt_fract (Int.fract_pos.mp (hpos j))).tendsto.comp (hW j)
  · intro j
    filter_upwards [L.actual_slope ht hi j] with n hn
    exact ⟨euclid.supply_fract ht hi (L.h n+1-j) (L.h n+2) (by omega),hn.fract⟩

include ht hi L in
/-- All parts of the initialization combined, from a single limit window. -/
theorem setup : Setup 22 t := by
  obtain ⟨V,D,hu,hsite,hf⟩ := L.forward_limit ht hi
  choose W hw using L.back_converges ht hi
  have hir : Irrational (V 1) := by simpa [hu] using D.ratio 1
  have hs (i : ℕ) := (L.limit_slope hf hw hu i).fract
  have hp (i : ℕ) : 0 < Int.fract (W i) := by
    apply lt_of_le_of_ne (Int.fract_nonneg _)
    intro he
    have h := hs i
    rw [← he] at h
    have := h.zero hir
    have := (L.slope_bound ht hi i).1
    omega
  have hsl : Tendsto (fun j => (L.slope j:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro j
    exact_mod_cast (L.slope_bound ht hi j).2
  have hrec (i : ℕ) (h : (L.q i:ℝ)*Int.fract (W (i+1)) + Int.fract (W i) < 1) :
      Int.fract (W (i+2)) = L.q i*Int.fract (W (i+1)) + Int.fract (W i) := by
    rw [L.W_step hw]
    exact frac_step h
  obtain ⟨α,hα,hα',htr⟩ := Cluster.triples hir hp (fun _ => Int.fract_lt_one _)
    (L.posQ ht hi) (fun j => (pow_bits (L.q j)).le) L.goodQ hrec hs hsl
  obtain ⟨r⟩ := L.replay ht hi hf hw hp
  obtain ⟨s⟩ := r.seed htr
  exact s.setup hα (D.returns hsite hα (hu.symm ▸ hα'))

end WindowLimit

/-- The initialization alternative holds for every irrational ratio. -/
theorem initialization (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational t) :
    UnboundedRate 22 t ∨ Setup 22 t := by
  by_cases hs : UnboundedRate 22 t
  · exact Or.inl hs
  obtain ⟨L⟩ := WindowLimit.exists_of_slow ht hi hs
  exact Or.inr (L.setup ht hi)

/-- The remaining hypothesis involves only the reusable block. -/
theorem one_source_of_block {w : ℕ} (hb : ∀ p : ℕ, Block w p) :
    ∃ W : ℕ, (∀ a b c z, TailSource.Executes W a b c z → z = Nat.gcd a b) ∧
      (∀ a b, ∃ c, TailSource.Executes W a b c (Nat.gcd a b)) ∧
      Sublogarithmic W :=
  one_source_of_blocks initialization hb

end ShortGCD.FixedRegister
