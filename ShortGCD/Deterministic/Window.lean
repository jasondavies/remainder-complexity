module

public import ShortGCD.Deterministic.Lift

@[expose] public section

/-! # Uniform initialization on the selected intervals

An offset in the first half gives a bound at every prefix of the
remaining segment. After passage to a subsequence, every fixed
normalized Euclidean value has a nonzero limit. The quotient
identities and the prefix bounds pass to the limit as well.
-/

noncomputable section

namespace ShortGCD.Deterministic

open FixedRegister GreedyProbe Filter Finset
open scoped Topology

namespace Window

variable {C N r i t p : ℕ} {e : ℕ → ℕ}

def shift (e : ℕ → ℕ) (t i : ℕ) := e (t+i)

lemma shift_segment (s : Segment e N) {m : ℕ} (h : t+m ≤ N) : Segment (shift e t) m where
  pos := fun i hi => s.pos _ (by omega)
  desc := fun i hi => by simpa [shift,Nat.add_assoc] using s.desc (t+i) (by omega)
  step := fun i hi => by simpa [shift,Nat.add_assoc] using s.step (t+i) (by omega)

structure Bounded (C : ℕ) (e : ℕ → ℕ) (N : ℕ) : Prop extends Segment e N where
  bound : ∀ i, i ≤ N → e 0 ≤ 2^(C*i) * e i

lemma offset (s : Segment e (span r)) (hr : 4 ≤ r)
    (hsize : e 0 ≤ 4*factor p r*e (span r)) :
    ∃ t, 2*t ≤ span r ∧ Bounded (10*(p+1)) (shift e t) (span r-t) := by
  let C := 10*(p+1)
  obtain ⟨t,ht,hm⟩ := exists_min_image (range (span r+1))
    (fun i => 2^(C*i)*e i) (by simp)
  have ht' : t ≤ span r := Nat.le_of_lt_succ (mem_range.mp ht)
  have hsmall : 2*t ≤ span r := by
    have h₀ := hm 0 (mem_range.mpr (by omega))
    simp only [Nat.mul_zero,pow_zero,one_mul] at h₀
    have h₁ := (Nat.mul_le_mul_left (2^(C*t)) (s.mono ht' le_rfl)).trans (h₀.trans hsize)
    have h₂ := Nat.le_of_mul_le_mul_right h₁ (s.pos _ le_rfl)
    rw [show 4 * factor p r = 2^(2+p*2^r) by rw [factor,pow_add]; rfl] at h₂
    have h₃ := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h₂
    have h₄ := span_add hr
    have h₅ : 16 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
    by_contra! h
    unfold C at h₃
    nlinarith [Nat.mul_le_mul_left p (show 2^r ≤ 4*t by omega)]
  refine ⟨t,hsmall,shift_segment s (by omega),?_⟩
  intro i hi
  have h := hm (t+i) (mem_range.mpr (by omega))
  rw [Nat.mul_add C t i,pow_add,mul_assoc (2^(C*t)) (2^(C*i))] at h
  unfold shift
  rw [Nat.add_zero]
  exact Nat.le_of_mul_le_mul_left h (by positivity)


def norm (e : ℕ → ℕ) (N i : ℕ) : ℝ := (e (min i N):ℝ) / e 0

lemma norm_eq (hi : i ≤ N) : norm e N i = (e i:ℝ) / e 0 := by
  rw [norm,min_eq_left hi]

lemma norm_step (s : Segment e N) (hi : i+2 ≤ N) :
    ∃ q : ℕ, 1 ≤ q ∧ norm e N i = q * norm e N (i+1) + norm e N (i+2) := by
  refine ⟨e i / e (i+1),Nat.div_pos (s.desc i (by omega)).le (s.pos _ (by omega)),?_⟩
  rw [norm_eq (by omega),norm_eq (by omega),norm_eq hi,← mul_div_assoc,← add_div,s.step i hi]
  congr 1
  exact_mod_cast (show e i = e i / e (i+1) * e (i+1) + e i % e (i+1) by
    rw [mul_comm,Nat.div_add_mod])

lemma norm_bound (s : Bounded C e N) (hi : i ≤ N) :
    1 ≤ (2:ℝ)^(C*i)* norm e N i := by
  have h : (0:ℝ) < e 0 := by exact_mod_cast s.pos _ (by omega)
  rw [norm_eq hi,← mul_div_assoc,le_div_iff₀ h,one_mul]
  exact_mod_cast s.bound _ hi

lemma decay (s : Segment e N) (h : i+2*t ≤ N) : 2^t * e N ≤ e i := by
  induction t generalizing i with
  | zero => simpa using s.mono (i:=i) (j:=N) (by omega) le_rfl
  | succ t ih =>
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ (ih (i:=i+2) (by omega))).trans (s.half i (by omega))


variable {E : ℕ → ℕ → ℕ} {L : ℕ → ℕ} {U : ℕ → ℝ}

lemma compact (s : ∀ n, Bounded C (E n) (L n)) :
    ∃ (U : ℕ → ℝ) (f : ℕ → ℕ), StrictMono f ∧
      ∀ i, Tendsto (fun n => norm (E (f n)) (L (f n)) i) atTop (𝓝 (U i)) := by
  have hb (n : ℕ) :
      norm (E n) (L n) ∈ Set.Icc (0:ℕ → ℝ) (fun _ => 1) := by
    refine ⟨fun i => ?_,fun i => ?_⟩
    · change 0 ≤ norm _ _ i
      unfold norm
      positivity
    · have ha : (0:ℝ) < E n 0 := by exact_mod_cast (s n).pos 0 (by omega)
      change norm _ _ i ≤ 1
      rw [norm,div_le_iff₀ ha,one_mul]
      exact_mod_cast (s n).toSegment.mono (Nat.zero_le _) (min_le_right i (L n))
  obtain ⟨U,_,f,hf,hlim⟩ := isCompact_Icc.tendsto_subseq hb
  exact ⟨U,f,hf,tendsto_pi_nhds.mp hlim⟩

lemma end_small (s : ∀ n, Bounded C (E n) (L n)) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => (E n (L n):ℝ) / E n 0) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun x hx => .of_forall fun n => hx.trans_le (by positivity),?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/x) (by norm_num : (1:ℝ) < 2)
  filter_upwards [hL.eventually (eventually_ge_atTop (2*j))] with n hn
  have ha : (0:ℝ) < E n 0 := by exact_mod_cast (s n).pos _ (by omega)
  have h : (2:ℝ)^j * E n (L n) ≤ E n 0 := by
    exact_mod_cast decay (s n).toSegment (i:=0) (t:=j) (by omega)
  refine lt_of_le_of_lt (b:=1/2^j) ?_ ((div_lt_iff₀ (by positivity)).mpr ?_)
  · rw [div_le_div_iff₀ ha (by positivity),one_mul,mul_comm]
    exact h
  · rw [mul_comm]
    exact (div_lt_iff₀ hx).mp hj

lemma normalized (s : ∀ n, Bounded C (E n) (L n)) (hL : Tendsto L atTop atTop)
    (h : ∀ i, Tendsto (fun n => norm (E n) (L n) i) atTop (𝓝 (U i))) :
    U 0 = 1 ∧ Descent U ∧ ∀ i, 1 ≤ (2:ℝ)^(C*i)*U i := by
  have hb (i : ℕ) : 1 ≤ (2:ℝ)^(C*i)*U i := by
    apply ge_of_tendsto ((h i).const_mul _)
    filter_upwards [hL.eventually (eventually_ge_atTop i)] with n hn
    exact norm_bound (s n) hn
  have hp (i : ℕ) : 0 < U i :=
    pos_of_mul_pos_right ((zero_lt_one' ℝ).trans_le (hb i)) (by positivity)
  have hstep (i : ℕ) : ∃ q : ℕ, 0 < q ∧ U i = q*U (i+1)+U (i+2) := by
    let D := Set.range ((↑) : ℕ → ℝ) ∩ Set.Ici 1
    have hc : IsClosed D := Nat.isClosedEmbedding_coe_real.isClosed_range.inter isClosed_Ici
    have hq : (U i-U (i+2))/U (i+1) ∈ D := by
      apply hc.mem_of_tendsto (((h i).sub (h (i+2))).div (h (i+1)) (hp _).ne')
      filter_upwards [hL.eventually (eventually_ge_atTop (i+2))] with n hn
      obtain ⟨q,hq,he⟩ := norm_step (s n).toSegment hn
      have hh : 0 < norm (E n) (L n) (i+1) := by
        rw [norm_eq (by omega)]
        exact div_pos (by exact_mod_cast (s n).pos (i+1) (by omega))
          (by exact_mod_cast (s n).pos 0 (by omega))
      change (norm (E n) (L n) i - norm (E n) (L n) (i+2)) / norm (E n) (L n) (i+1) ∈ D
      rw [he,add_sub_cancel_right,mul_div_cancel_right₀ _ hh.ne']
      exact ⟨⟨q,rfl⟩,by simpa using hq⟩
    obtain ⟨⟨q,he⟩,hq⟩ := hq
    rw [← he] at hq
    refine ⟨q,by have : 1 ≤ q := by simpa using hq
                 omega,?_⟩
    linarith [(eq_div_iff (hp _).ne').mp he]
  refine ⟨?_,⟨hp,?_,hstep⟩,hb⟩
  · apply tendsto_nhds_unique (h 0)
    refine tendsto_nhds_of_eventually_eq (.of_forall fun n => ?_)
    rw [norm_eq (by omega),div_self (by exact_mod_cast (s n).pos 0 (by omega) |>.ne')]
  · intro i
    obtain ⟨q,hq,he⟩ := hstep i
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith [hp (i+2),le_mul_of_one_le_left (hp (i+1)).le hq']


lemma is_euclid (h₀ : U 0 = 1) (D : Descent U) (i : ℕ) : euclid (U 1) i = U i := by
  induction i using Nat.twoStepInduction with
  | zero => exact h₀.symm
  | one => rfl
  | more i ih ih' =>
    obtain ⟨q,hq,he⟩ := D.step i
    have hq' : ⌊U i / U (i+1)⌋₊ = q := by
      apply (Nat.floor_eq_iff (div_pos (D.pos i) (D.pos _)).le).mpr
      rw [le_div_iff₀ (D.pos _),div_lt_iff₀ (D.pos _)]
      constructor
      · linarith [D.pos (i+2)]
      · linarith [D.lt (i+1)]
    rw [euclid,ih,ih',hq']
    linarith

lemma regular (h₀ : U 0 = 1) (D : Descent U) (hb : ∀ i, 1 ≤ (2:ℝ)^(C*i)*U i) :
    Irrational (U 1) ∧ Setup 22 (U 1) := by
  have hir : Irrational (U 1) := by simpa [h₀] using (D.ratio 0).inv
  have ht : U 1 ∈ Set.Ioo (0:ℝ) 1 := ⟨D.pos _,(D.lt 0).trans_eq h₀⟩
  suffices h : ∀ i, Averages.psum (fun j => bits (digit (U 1) j)) i ≤ (C+1)*i by
    obtain ⟨L⟩ := WindowLimit.exists_of_bound ht hir h
    exact ⟨hir,L.setup ht hir⟩
  intro i
  have hv := euclid.product ht hir i
  rw [is_euclid h₀ D] at hv
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
  rw [add_mul,one_mul,pow_add]
  apply le_of_mul_le_mul_right _ (D.pos i)
  apply hv.trans
  rw [mul_right_comm]
  exact le_mul_of_one_le_left (by positivity) (hb i)

theorem uniform (C K : ℕ) : ∃ R, ∀ e L r, R ≤ L → R ≤ r →
    Bounded C e L → Seeds (e 0) (e 1) (e L) r K := by
  by_contra! h
  choose E L r hL hr s hbad using h
  have hL' : Tendsto L atTop atTop := tendsto_atTop_mono hL tendsto_id
  have hr' : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_id
  obtain ⟨U,f,hf,hlim⟩ := compact s
  have high := hL'.comp hf.tendsto_atTop
  obtain ⟨h₀,D,hb⟩ := normalized (E:=E ∘ f) (fun n => s (f n)) high hlim
  obtain ⟨hir,H⟩ := regular h₀ D hb
  have A : Approach (U 1) (fun n => E (f n) 0) (fun n => E (f n) 1)
      (fun n => E (f n) (L (f n))) (r ∘ f) := by
    refine ⟨hir,fun n => (s _).pos 0 (by omega),?_,(end_small s hL').comp hf.tendsto_atTop,
      hr'.comp hf.tendsto_atTop⟩
    apply (hlim 1).congr'
    filter_upwards [high.eventually (eventually_ge_atTop 1)] with n hn
    exact norm_eq hn
  obtain ⟨n,hn⟩ := (A.seeds H K).exists
  exact hbad (f n) hn

lemma span_large (r : ℕ) : r < span r+8 := by
  unfold span
  have h : r < 2^r := Nat.lt_two_pow_self
  omega

end Window


open Window

/-- A fixed level suffices uniformly in the size of the operands.
The program tests every offset in the first half and every short word. -/
theorem seeds_at_level (p K : ℕ) :
    ∃ R, ∀ r ≥ R, ∀ (e : ℕ → ℕ) (N t : ℕ), Segment e N →
      t+span r ≤ N → e t ≤ 4*factor p r*e (t+span r) →
        ∃ i, 2*i ≤ span r ∧ Seeds (e (t+i)) (e (t+i+1)) (e (t+span r)) r K := by
  obtain ⟨R,hR⟩ := uniform (10*(p+1)) K
  refine ⟨2*R+8,?_⟩
  intro r hr e N t s ht hs
  obtain ⟨i,hi,hb⟩ := offset (p:=p) (shift_segment s ht) (by omega)
    (by simpa [shift] using hs)
  have hx := span_large r
  have h := hR _ (span r-i) r (by omega) (by omega) hb
  unfold shift at h
  refine ⟨i,hi,?_⟩
  simpa only [Nat.add_zero,Nat.add_sub_of_le (show i ≤ span r by omega),
    Nat.add_assoc] using h

theorem ratio_at_level {p r N t i : ℕ} {e : ℕ → ℕ} (s : Segment e N)
    (ht : t+span r ≤ N) (hs : e t ≤ 4*factor p r*e (t+span r))
    (hr : p ≤ r) (hi : i ≤ span r) :
    e (t+i) ≤ ratio r * e (t+span r) := by
  refine (s.mono (Nat.le_add_right t i) (by omega)).trans (hs.trans ?_)
  apply Nat.mul_le_mul_right
  rw [ratio,pow_add,mul_comm _ (2^2)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_succ_of_le hr)))

end ShortGCD.Deterministic
