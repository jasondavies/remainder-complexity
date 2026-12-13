module

public import ShortGCD.FixedMoves

@[expose] public section

/-! # Selecting windows in a sequence of unbounded digits

A bound on the prefix-average bit length allows very large digits.
There is nevertheless a single threshold K such that arbitrarily long
two-sided windows have small averages of the tail above K. This is a
finite selection argument and requires no ergodic theorems.
-/

noncomputable section

namespace ShortGCD.FixedRegister

open Finset Filter

namespace Averages

variable {w e : ℕ → ℕ} {m K N C : ℕ}

/-- Cumulative penalty. -/
def psum (w : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, w i

@[simp] lemma psum_zero (w : ℕ → ℕ) : psum w 0 = 0 := by simp [psum]
@[simp] lemma psum_succ (w : ℕ → ℕ) (n : ℕ) :
    psum w (n+1) = psum w n + w n := sum_range_succ w n

lemma mono (w : ℕ → ℕ) : Monotone (psum w) :=
  monotone_nat_of_le_succ (fun n => by simp)

lemma psum_mono {u : ℕ → ℕ} (h : ∀ j, u j ≤ w j) (N : ℕ) :
    psum u N ≤ psum w N :=
  sum_le_sum (fun i _ => h i)

private theorem first (w : ℕ → ℕ) (k N : ℕ) (hk : k + psum w N ≤ N) :
    ∃ i ≤ N, i = k + psum w i ∧ ∀ j ≤ i, j + psum w i ≤ i + psum w j := by
  have hex : ∃ i, k+psum w i ≤ i := ⟨N,hk⟩
  let i := Nat.find hex
  have hi : k + psum w i ≤ i := Nat.find_spec hex
  have he : i = k + psum w i := by
    by_cases hp : i = 0
    · omega
    have h1 := Nat.find_min hex (m:=i-1) (by change i-1 < i; omega)
    have h2 := mono w (Nat.sub_le i 1)
    omega
  refine ⟨i,Nat.find_min' hex hk,he,?_⟩
  intro j hj
  rcases hj.eq_or_lt with rfl|hj
  · omega
  · have h := Nat.find_min hex hj
    omega

private theorem last (w : ℕ → ℕ) (k N : ℕ) (hk : k + psum w N ≤ N) :
    ∃ i ≤ N, i = k + psum w i ∧ ∀ j, i ≤ j → j ≤ N → i + psum w j ≤ j + psum w i := by
  let P := fun i => i ≤ k + psum w i
  let i := Nat.findGreatest P N
  have hn : i ≤ N := Nat.findGreatest_le _
  have hi : i ≤ k + psum w i := Nat.findGreatest_spec (P:=P) (Nat.zero_le N) (Nat.zero_le _ : P 0)
  have he : i = k + psum w i := by
    rcases hn.eq_or_lt with h|h
    · rw [h] at hi ⊢; omega
    have h1 : ¬ P (i+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self i) h
    unfold P at h1
    have h2 := mono w (show i ≤ i+1 by omega)
    omega
  refine ⟨i,hn,he,?_⟩
  intro j hj hj'
  rcases hj.eq_or_lt with rfl|hj
  · omega
  · have h : ¬ P j := Nat.findGreatest_is_greatest hj hj'
    unfold P at h
    omega


/-- At least one level between m and N-m minus the penalty is attained
only once, since even counting all the first and last visits separately
would require more positions than we have. -/
private theorem center (hw : 10 * psum w N ≤ N) (hm : 10*m + 10 ≤ N) :
    ∃ h, m ≤ h ∧ h+m ≤ N ∧
      (∀ j ≤ h, j + psum w h ≤ h + psum w j) ∧
      ∀ j, h ≤ j → j ≤ N → h + psum w j ≤ j + psum w h := by
  classical
  let S := Ico m (N-m-psum w N)
  have hS (k : ℕ) (hk : k ∈ S) : m ≤ k ∧ k + psum w N + m ≤ N := by
    simp only [S,mem_Ico] at hk
    omega
  choose! f hf he hprev using (fun k (hk : k ∈ S) =>
    first w k N (by have := hS k hk; omega))
  choose! g hg he' hnext using (fun k (hk : k ∈ S) =>
    last w k N (by have := hS k hk; omega))
  have hcf : #(S.image f) = #S := by
    apply card_image_of_injOn
    intro k hk l hl e
    have h1 := he k hk
    have h2 := he l hl
    rw [e] at h1
    omega
  have hcg : #(S.image g) = #S := by
    apply card_image_of_injOn
    intro k hk l hl e
    have h1 := he' k hk
    have h2 := he' l hl
    rw [e] at h1
    omega
  have hdis : ¬Disjoint (S.image f) (S.image g) := by
    intro hd
    have hs : S.image f ∪ S.image g ⊆ range (N+1) := by
      intro v hv
      rw [mem_range]
      rcases mem_union.mp hv with hv|hv
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
        exact Nat.lt_succ_of_le (hf k hk)
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
        exact Nat.lt_succ_of_le (hg k hk)
    have h := card_le_card hs
    rw [card_union_of_disjoint hd,hcf,hcg,card_range] at h
    have hs' : #S = N-m-psum w N-m := Nat.card_Ico ..
    omega
  obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hdis
  obtain ⟨k,hk,hkv⟩ := mem_image.mp hv
  obtain ⟨l,hl,hlv⟩ := mem_image.mp hv'
  have h1 := hprev k hk
  have h2 := hnext l hl
  rw [hkv] at h1
  rw [hlv] at h2
  have h3 := he k hk
  have h4 := mono w (hf k hk)
  have h5 := hS k hk
  exact ⟨v,by omega,by omega,h1,h2⟩


private def band (e : ℕ → ℕ) (K M i : ℕ) : ℕ :=
  if K ≤ e i ∧ e i < M then e i else 0

private lemma band_add (e : ℕ → ℕ) (K M N : ℕ) :
    psum (band e 0 K) N + psum (band e K M) N ≤ psum (band e 0 (max K M)) N := by
  unfold psum
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold band
  split_ifs <;> omega

/-- Some lower cutoff works for every fixed upper truncation.
Otherwise disjoint bands of large total mass would violate the prefix bound. -/
private theorem cutoff (he : ∀ n, psum e n ≤ C*n) (S : ℕ) :
    ∃ K, ∀ M L, ∃ N ≥ L, S * psum (band e K M) N ≤ N := by
  by_contra! h
  have aux (n : ℕ) : ∃ K L, ∀ N ≥ L, n*N ≤ S * psum (band e 0 K) N := by
    induction n with
    | zero => exact ⟨0,0,fun _ _ => by simp⟩
    | succ n ih =>
      obtain ⟨K,L,h₁⟩ := ih
      obtain ⟨M,R,h₂⟩ := h K
      refine ⟨max K M,max L R,?_⟩
      intro N hN
      have h' := Nat.mul_le_mul_left S (band_add e K M N)
      rw [Nat.mul_add] at h'
      rw [Nat.succ_mul]
      exact (Nat.add_le_add (h₁ N (by omega)) (h₂ N (by omega)).le).trans h'
  obtain ⟨K,L,h₁⟩ := aux (S*C+1)
  have h₂ := psum_mono (u:=band e 0 K) (w:=e) (by
    intro j; unfold band; split <;> omega) (L+1)
  have h₃ := (h₁ (L+1) (by omega)).trans (Nat.mul_le_mul_left S (h₂.trans (he _)))
  rw [Nat.succ_mul,Nat.mul_assoc] at h₃
  omega

/-- Charge the full weight of large digits, with a fixed safety factor. -/
def penalty (K x : ℕ) : ℕ := if K ≤ x then 100000*x else 0

def Light (K : ℕ) (e : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ n ≤ m, psum (fun j => penalty K (e j)) n ≤ n

private lemma segment {w : ℕ → ℕ} {h m : ℕ} (hm : m ≤ h) :
    psum w h = psum w (h-m) + psum (fun j => w (h-1-j)) m := by
  unfold psum
  have he := sum_range_add w (h-m) m
  rw [Nat.sub_add_cancel hm] at he
  rw [he,← sum_range_reflect (fun j => w (h-m+j)) m]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  exact congrArg w (by omega)

private theorem light_of_weight {E v : ℕ → ℕ}
    (hw : ∀ n ≤ m, psum v n ≤ n)
    (h : ∀ j < m, penalty K (E j) ≤ v j ∨ m < v j) : Light K E m := by
  intro n hn
  apply le_trans _ (hw _ hn)
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  rcases h j (by omega) with h|h
  · exact h
  · have ht := hw (j+1) (by omega)
    rw [psum_succ] at ht
    omega


/-- Uniformly light windows, of every radius, on both sides of one index.
Digits beyond the upper truncation M receive a penalty larger than the
radius, so none of them occur in the selected window. -/
theorem windows (he : ∀ n, psum e n ≤ C*n) :
    ∃ K, ∀ m : ℕ, ∃ h ≥ m,
      Light K (fun j => e (h+j)) m ∧ Light K (fun j => e (h-1-j)) m := by
  obtain ⟨K,hK⟩ := cutoff he 2000000
  refine ⟨K,?_⟩
  intro m
  let M := 20*(m+1)*(C+1)
  obtain ⟨N,hN,hb⟩ := hK M (10*m+10)
  let u := fun j => if M ≤ e j then m+1 else 0
  let w := fun j => 100000 * band e K M j + u j
  have hu : 20 * psum u N ≤ N := by
    have h2 : (20*(C+1))*psum u N ≤ psum e N := by
      unfold psum
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      unfold u
      split
      · rename_i h
        unfold M at h
        nlinarith
      · simp
    apply le_of_mul_le_mul_left _ (Nat.succ_pos C)
    rw [← Nat.mul_assoc,Nat.mul_comm (C+1)]
    exact (h2.trans (he N)).trans (Nat.mul_le_mul_right N (Nat.le_succ C))
  have hw : 10 * psum w N ≤ N := by
    have hw' : psum w N = 100000 * psum (band e K M) N + psum u N := by
      simp [w,psum,sum_add_distrib,mul_sum]
    omega
  obtain ⟨h,hh,h',hl,hr⟩ := center hw hN
  have hchoice (i : ℕ) : penalty K (e i) ≤ w i ∨ m < w i := by
    unfold w penalty band u
    split_ifs <;> omega
  refine ⟨h,hh,light_of_weight (v:=fun j => w (h+j)) ?_ (fun j _ => hchoice _),
    light_of_weight (v:=fun j => w (h-1-j)) ?_ (fun j _ => hchoice _)⟩
  · intro n hn
    have h1 := hr (h+n) (by omega) (by omega)
    have h2 : psum w (h+n) = psum w h + psum (fun j => w (h+j)) n := sum_range_add w h n
    omega
  · intro n hn
    have h1 := hl (h-n) (by omega)
    have h2 := segment (w:=w) (h:=h) (m:=n) (by omega)
    omega


/-- A single large digit has to fit in the prefix containing it. -/
lemma Light.bound {j : ℕ} (h : Light K e m) (hj : j < m) :
    penalty K (e j) ≤ j+1 := by
  have h' := h (j+1) (by omega)
  rw [psum_succ] at h'
  omega

lemma small_of_penalty {x n : ℕ} (h : penalty K x ≤ n) :
    x ≤ K + n/100000 := by
  unfold penalty at h
  split at h <;> omega

def Controlled (e : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, ∀ n, ∃ g ≥ n, ∀ j, e j ≤ K + ((g-j)+(j-g))/1000

/-- The same level argument supplies infinitely many sites with a small
linear envelope in a one-sided limiting sequence. -/
theorem controlled (he : ∀ m, Light K e m) : Controlled e := by
  refine ⟨K+1,?_⟩
  intro n
  let N := 10*n+10
  let w := fun i => penalty K (e i) / 10
  have hw : 10*psum w N ≤ N := by
    apply le_trans _ (he N N le_rfl)
    unfold psum
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    exact Nat.mul_div_le _ _
  obtain ⟨g,hg,hg',hl,hr⟩ := center hw (by unfold N; omega : 10*n+10 ≤ N)
  refine ⟨g,hg,?_⟩
  intro j
  have h : penalty K (e j) ≤ 100*((g-j)+(j-g)+1) := by
    by_cases hj : j < N
    · have hw' : w j ≤ (g-j)+(j-g)+1 := by
        rcases lt_or_ge j g with h | h
        · have h1 := hl j h.le
          have h2 := mono w (show j+1 ≤ g by omega)
          rw [psum_succ] at h2
          omega
        · have h1 := hr (j+1) (by omega) (by omega)
          have h2 := mono w h
          rw [psum_succ] at h1
          omega
      unfold w at hw'
      omega
    · have h1 := (he (j+1)).bound (by omega : j < j+1)
      unfold N at *
      omega
  have := small_of_penalty h
  omega

theorem sites {V : ℕ → ℝ} (hc : Controlled e)
    (hp : ∀ j, 0 < V j) (hr : ∀ j, V j ≤ 2^(e j)*V (j+1)) :
    Descent.Sites V := by
  obtain ⟨K,hK⟩ := hc
  refine ⟨K,?_⟩
  intro n
  obtain ⟨g,hg,h⟩ := hK n
  refine ⟨g,hg,?_⟩
  intro j
  exact (hr j).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (h j)) (hp _).le)

end Averages

end ShortGCD.FixedRegister
