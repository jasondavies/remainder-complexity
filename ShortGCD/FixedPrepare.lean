module

public import ShortGCD.FixedIteration

@[expose] public section

/-! # Writing registers using a repeated pair of quotients

`Seed` describes a cluster at a positive value C, with two independent
differences tending to zero. `Returns` supplies a sequence of strict
divisions at the limiting centers with some multiplier occurring infinitely
often. Together they give the entire finite initialization at constant width.
-/

noncomputable section

namespace ShortGCD.FixedRegister

open Finset Filter
open scoped Topology

variable {V : ℕ → ℝ} {t C C' x y : ℝ} {m d : ℕ} {S : Finset ℝ}

/-- Scale the original pair so it can be compared with the limiting sequence. -/
def source (t r : ℝ) : Finset ℝ := {r,r*t}

lemma card_source (t r : ℝ) : #(source t r) ≤ 2 := by
  simpa [source] using card_insert_le r ({r*t} : Finset ℝ)

/-- No bound on the time to obtain a single auxiliary input. -/
def Supply (S : Finset ℝ) (x : ℝ) : Prop := ∃ k, Path 4 S k {x}

structure Seed (t : ℝ) (V : ℕ → ℝ) (α : ℝ) where
  r : ℕ → ℝ
  hr : ∀ n, 0 < r n
  old : ℕ → ℕ → ℝ
  oldLim : ∀ j, Tendsto (old j) atTop (𝓝 (V j))
  fetch : ∀ j, ∀ᶠ n in atTop, Supply (source t (r n)) (old j n)
  c : ℕ → ℝ
  x : ℕ → ℝ
  y : ℕ → ℝ
  limitC : Tendsto c atTop (𝓝 α)
  limitX : Tendsto x atTop (𝓝 0)
  limitY : Tendsto y atTop (𝓝 0)
  indep : ∀ᶠ n in atTop, Units (y n) (x n) ∧ y n < x n
  first : ∀ᶠ n in atTop, Supply (source t (r n)) (c n) ∧
    Supply (source t (r n)) (c n + x n) ∧ Supply (source t (r n)) (c n + y n)

/-- One limiting move with a strict remainder at each division. -/
def Hop (V : ℕ → ℝ) (C C' : ℝ) (m : ℕ) : Prop :=
  ∃ (j q h : ℕ) (H : ℝ), m = q*h ∧ H = V j - q*C ∧ 0 < H ∧ H < C ∧
    C' = C - h*H ∧ 0 < C' ∧ C' < H

def Returns (V : ℕ → ℝ) (α : ℝ) : Prop :=
  ∃ (c : ℕ → ℝ) (d : ℕ → ℕ) (m : ℕ), c 0 = α ∧ 0 < m ∧
    (∀ i, Hop V (c i) (c (i+1)) (d i)) ∧ ∀ i, ∃ j ≥ i, d j = m

private def pack (S : Finset ℝ) (C x y z : ℝ) : Finset ℝ :=
  insert (C+z) (insert (C+y) (insert (C+x) (insert C S)))

private lemma pack_card (hs : #S ≤ 2) (C x y z : ℝ) : #(pack S C x y z) ≤ 6 := by
  have h1 := card_insert_le C S
  have h2 := card_insert_le (C+x) (insert C S)
  have h3 := card_insert_le (C+y) (insert (C+x) (insert C S))
  have h4 := card_insert_le (C+z) (insert (C+y) (insert (C+x) (insert C S)))
  unfold pack
  omega


/-- The computation `(C+u) rem (A rem (C+v))`, with u,v tending to zero.
The displacements combine with the two prescribed large quotients. -/
private theorem displaced {S : ℕ → Finset ℝ} {A c u v : ℕ → ℝ} {a H : ℝ} {q h : ℕ}
    (hA : Tendsto A atTop (𝓝 a)) (hc : Tendsto c atTop (𝓝 C))
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (he : H = a - q*C) (hh : 0 < H) (hl : H < C)
    (he' : C' = C - h*H) (hh' : 0 < C') (hl' : C' < H)
    (hs : ∀ᶠ n in atTop, #(S n) ≤ 7 ∧ A n ∈ S n ∧ c n + u n ∈ S n ∧ c n + v n ∈ S n) :
    ∀ᶠ n in atTop,
      Path 9 (S n) 2 {c n - h*(A n - q*c n) + (u n + ↑(q*h)*v n)} := by
  let f := fun n => A n - q*(c n + v n)
  let g := fun n => c n + u n - h*f n
  have hv' : Tendsto (fun n => c n + v n) atTop (𝓝 C) := by simpa using hc.add hv
  have hu' : Tendsto (fun n => c n + u n) atTop (𝓝 C) := by simpa using hc.add hu
  have hf : Tendsto f atTop (𝓝 H) := by
    rw [he]
    exact hA.sub (tendsto_const_nhds.mul hv')
  have hg : Tendsto g atTop (𝓝 C') := by
    rw [he']
    exact hu'.sub (tendsto_const_nhds.mul hf)
  filter_upwards [hs,hf.eventually (lt_mem_nhds hh),hg.eventually (lt_mem_nhds hh'),
    hf.eventually_lt hv' hl,
    hg.eventually_lt hf hl'] with n hs hf₁ hg₁ hf₂ hg₂
  obtain ⟨hw,ha,hu,hv⟩ := hs
  have h1 : Path 9 (S n) 1 (insert (f n) (S n)) :=
    .rem (by omega) ha hv q rfl hf₁.le hf₂
  have hw' : #(insert (f n) (S n)) < 9 := by
    have := card_insert_le (f n) (S n)
    omega
  have h2 : Path 9 (insert (f n) (S n)) 1 {g n} :=
    .one (z:=g n) hw' (mem_insert_of_mem hu) (mem_insert_self ..) h rfl hg₁.le hg₂ (by simp)
  rw [show c n - h*(A n - q*c n) + (u n + ↑(q*h)*v n) = g n by
    dsimp [g,f]; push_cast; ring]
  exact h1.trans h2


/-- Update the last displacement or retain it while moving the center.
The two independent differences themselves are always retained. -/
private theorem transport {S : ℕ → Finset ℝ} {A c x y u v : ℕ → ℝ}
    {a H : ℝ} {q h : ℕ}
    (hS : ∀ n, #(S n) ≤ 2)
    (hA : Tendsto A atTop (𝓝 a)) (hc : Tendsto c atTop (𝓝 C))
    (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 0)) (hv : v = 0 ∨ v = x ∨ v = y)
    (he : H = a - q*C) (hh : 0 < H) (hl : H < C)
    (he' : C' = C - h*H) (hh' : 0 < C') (hl' : C' < H)
    (hs : ∀ᶠ n in atTop, Supply (S n) (A n) ∧
      ∃ k, Path 22 (S n) k (pack (S n) (c n) (x n) (y n) (u n))) :
    ∀ᶠ n in atTop, ∃ k, Path 22 (S n) k
      (pack (S n) (c n - h*(A n - q*c n)) (x n) (y n) (u n + ↑(q*h)*v n)) := by
  let P n := pack (S n) (c n) (x n) (y n) (u n)
  let R n := insert (A n) (P n)
  have hcR (n) : #(R n) ≤ 7 :=
    (card_insert_le ..).trans (Nat.add_le_add_right (pack_card (hS n) ..) _)
  have hv' : Tendsto v atTop (𝓝 0) := by
    rcases hv with rfl | rfl | rfl
    · exact tendsto_const_nhds
    · exact hx
    · exact hy
  have h0 : Tendsto (0 : ℕ → ℝ) atTop (𝓝 0) := tendsto_const_nhds
  have dc := displaced (S:=R) hA hc h0 h0 he hh hl he' hh' hl'
    (.of_forall fun n => ⟨hcR n, mem_insert_self .., by simp [R,P,pack], by simp [R,P,pack]⟩)
  have dx := displaced (S:=R) hA hc hx h0 he hh hl he' hh' hl'
    (.of_forall fun n => ⟨hcR n, mem_insert_self .., by simp [R,P,pack], by simp [R,P,pack]⟩)
  have dy := displaced (S:=R) hA hc hy h0 he hh hl he' hh' hl'
    (.of_forall fun n => ⟨hcR n, mem_insert_self .., by simp [R,P,pack], by simp [R,P,pack]⟩)
  have du := displaced (S:=R) hA hc hu hv' he hh hl he' hh' hl'
    (.of_forall fun n => ⟨hcR n, mem_insert_self .., by simp [R,P,pack], by
      rcases hv with rfl | rfl | rfl <;> simp [R,P,pack]⟩)
  filter_upwards [hs,dc,dx,dy,du] with n hn dc dx dy du
  obtain ⟨⟨l,hl⟩,k,hk⟩ := hn
  have hsP : S n ⊆ P n := by
    intro b hb
    simp [P,pack,hb]
  have hp : Path 22 (P n) l (R n) := by
    have hp' := pack_card (hS n) (c n) (x n) (y n) (u n)
    have hw : 4 + #(P n) ≤ 22 := by unfold P; omega
    simpa [union_eq_right.mpr hsP,R] using (hl.retain (P n)).width hw
  let b := c n - h*(A n - q*c n)
  let f := u n + ↑(q*h)*v n
  simp only [Pi.zero_apply,mul_zero,add_zero] at dc dx dy
  have hp' : ∀ z ∈ pack (S n) b (x n) (y n) f, Path 9 (R n) 2 {z} := by
    intro z hz
    simp only [pack,mem_insert] at hz
    rcases hz with rfl | rfl | rfl | rfl | hz
    · exact du
    · exact dy
    · exact dx
    · exact dc
    · exact (Path.drop (singleton_subset_iff.mpr
        (mem_insert_of_mem (hsP hz)))).cost (by decide)
  exact ⟨_,(hk.trans hp).trans (Path.collect (hcR n) (pack_card (hS n) ..) hp')⟩


namespace Seed

variable {α : ℝ} (s : Seed t V α)

private def sum (m a b : ℕ) (n : ℕ) : ℝ :=
  (m:ℝ)*(a*s.x n + b*s.y n)

private lemma sum_lim (m a b : ℕ) : Tendsto (s.sum m a b) atTop (𝓝 0) := by
  unfold sum
  simpa using ((s.limitX.const_mul (a:ℝ)).add
    (s.limitY.const_mul (b:ℝ))).const_mul (m:ℝ)

private def Has (m a b : ℕ) (C : ℝ) : Prop :=
  ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 C) ∧
    ∀ᶠ n in atTop, ∃ k, Path 22 (source t (s.r n)) k
      (pack (source t (s.r n)) (c n) (s.x n) (s.y n) (s.sum m a b n))

private theorem initial (m : ℕ) : s.Has m 0 0 α := by
  refine ⟨s.c,s.limitC,?_⟩
  filter_upwards [s.first] with n hn
  obtain ⟨hc,hx,hy⟩ := hn
  let S := source t (s.r n)
  have hcS : #S ≤ 2 := card_source _ _
  let T := pack S (s.c n) (s.x n) (s.y n) (s.sum m 0 0 n)
  have ht : #T ≤ 6 := pack_card hcS ..
  have h : ∀ z ∈ T, Supply S z := by
    intro z hz
    simp only [T,pack,mem_insert,sum,Nat.cast_zero,zero_mul,add_zero,mul_zero] at hz
    rcases hz with rfl | rfl | rfl | rfl | hz
    · exact hc
    · exact hy
    · exact hx
    · exact hc
    · exact ⟨0,.drop (singleton_subset_iff.mpr hz)⟩
  obtain ⟨k,hk⟩ := Path.collect_finite (w:=4) hcS ht h
  exact ⟨k,hk.width (by decide)⟩

private theorem advance {a b a' b' : ℕ} (hp : Hop V C C' d)
    (hr : s.Has m a b C) {v : ℕ → ℝ} (hv : v = 0 ∨ v = s.x ∨ v = s.y)
    (heq : ∀ n, s.sum m a' b' n = s.sum m a b n + d*v n) :
    s.Has m a' b' C' := by
  obtain ⟨j,q,h,H,rfl,he,hh,hl,he',hh',hl'⟩ := hp
  obtain ⟨c,hc,hr⟩ := hr
  refine ⟨fun n => c n - h*(s.old j n - q*c n),?_,?_⟩
  · rw [he',he]
    exact hc.sub (tendsto_const_nhds.mul ((s.oldLim j).sub (tendsto_const_nhds.mul hc)))
  · have htr := transport (fun n => card_source t (s.r n)) (s.oldLim j) hc
      s.limitX s.limitY (s.sum_lim m a b) hv he hh hl he' hh' hl' ((s.fetch j).and hr)
    filter_upwards [htr] with n hn
    rw [heq]
    exact hn

private theorem by_count {c : ℕ → ℝ} {D : ℕ → ℕ}
    (h0 : c 0 = α) (hd : ∀ i, Hop V (c i) (c (i+1)) (D i)) (i a b : ℕ)
    (hk : a+b ≤ #((range i).filter (fun j => D j = m))) : s.Has m a b (c i) := by
  classical
  induction i generalizing a b with
  | zero =>
    simp at hk
    rw [h0,hk.1,hk.2]
    exact s.initial m
  | succ i ih =>
    by_cases h : a+b ≤ #((range i).filter (fun j => D j = m))
    · exact s.advance (hd i) (ih a b h) (v:=0) (.inl rfl) (by simp)
    rw [range_add_one,filter_insert] at hk
    split at hk
    · rename_i hD
      have hn : i ∉ (range i).filter (fun j => D j = m) := by simp
      rw [card_insert_of_notMem hn] at hk
      cases a with
      | succ a =>
        refine s.advance (hd i) (ih a b (by omega)) (v:=s.x) (by simp) ?_
        intro n
        rw [hD]
        simp only [sum,Nat.cast_add,Nat.cast_one]
        ring
      | zero =>
        cases b with
        | zero => omega
        | succ b =>
          refine s.advance (hd i) (ih 0 b (by omega)) (v:=s.y) (by simp) ?_
          intro n
          rw [hD]
          simp only [sum,Nat.cast_add,Nat.cast_one]
          ring
    · contradiction


private lemma count_large {D : ℕ → ℕ} (hd : ∀ i, ∃ j ≥ i, D j = m) (k : ℕ) :
    ∃ i, k ≤ #((range i).filter (fun j => D j = m)) := by
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj,he⟩ := hd i
    refine ⟨j+1,?_⟩
    rw [range_add_one,filter_insert,ite_eq_left he,card_insert_of_notMem (by simp)]
    exact Nat.add_le_add_right (hi.trans (card_le_card
      (filter_subset_filter _ (range_mono hj)))) _

private theorem extract {a b : ℕ} (hp : 0 < C) (h : s.Has m a b C) :
    ∀ᶠ n in atTop, ∃ k, Path 22 {1,t} k
      {(a:ℝ)*((s.r n)⁻¹ * m * s.x n) + b*((s.r n)⁻¹ * m * s.y n)} := by
  obtain ⟨c,hc,hr⟩ := h
  filter_upwards [hr,s.indep,(s.sum_lim m a b).eventually_lt hc hp] with n hn hx hl
  obtain ⟨k,hk⟩ := hn
  obtain ⟨⟨hx,hy,_⟩,_⟩ := hx
  have hP : Path 22 (pack (source t (s.r n)) (c n) (s.x n) (s.y n) (s.sum m a b n)) 1
      {s.sum m a b n} := by
    have hw := pack_card (card_source t (s.r n)) (c n) (s.x n) (s.y n) (s.sum m a b n)
    refine .one (a := c n + s.sum m a b n) (b := c n) (z := s.sum m a b n)
      (by omega) (by simp [pack]) (by simp [pack]) 1 (by simp) ?_ hl (by simp)
    unfold sum
    positivity
  have hz := (hk.trans hP).scale (inv_pos.mpr (s.hr n))
  simp only [source,image_insert,image_singleton,inv_mul_cancel₀ (s.hr n).ne',
    inv_mul_cancel_left₀ (s.hr n).ne'] at hz
  refine ⟨k+1,?_⟩
  rw [show (a:ℝ)*((s.r n)⁻¹ * m * s.x n) + b*((s.r n)⁻¹ * m * s.y n) =
      (s.r n)⁻¹ * s.sum m a b n by unfold sum; ring]
  exact hz

include s in
/-- A single bounded-width path generator supplies the initial positive forms,
irrespective of coefficient size. -/
theorem setup (hα : 0 < α) (h : Returns V α) : Setup 22 t := by
  obtain ⟨c,D,m,hc,hm,hd,hr⟩ := h
  intro B
  obtain ⟨i,hi⟩ := count_large hr (B+B)
  have hp : 0 < c i := by
    cases i with
    | zero => rwa [hc]
    | succ i =>
      obtain ⟨_,_,_,_,_,_,_,_,_,hp,_⟩ := hd i
      exact hp
  have hall : ∀ᶠ n in atTop, ∀ a ∈ range (B+1), ∀ b ∈ range (B+1),
      ∃ k, Path 22 {1,t} k {(a:ℝ)*((s.r n)⁻¹ * m * s.x n) + b*((s.r n)⁻¹ * m * s.y n)} := by
    apply (eventually_all_finset _).mpr
    intro a ha
    apply (eventually_all_finset _).mpr
    intro b hb
    rw [mem_range] at ha hb
    exact s.extract hp (s.by_count hc hd i a b (by omega))
  obtain ⟨n,⟨⟨hx,hy,hir⟩,hlt⟩,hn⟩ := (s.indep.and hall).exists
  have hp' : 0 < (s.r n)⁻¹ * (m:ℝ) := mul_pos (inv_pos.mpr (s.hr n)) (by positivity)
  refine ⟨_,_,⟨mul_pos hp' hx,mul_pos hp' hy,?_⟩,mul_lt_mul_of_pos_left hlt hp',?_⟩
  · rwa [mul_div_mul_left _ _ hp'.ne']
  · intro a b ha hb _
    exact hn a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega))

end Seed

end ShortGCD.FixedRegister
