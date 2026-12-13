module

public import ShortGCD.TwoSlots.Path
public import ShortGCD.TwoSlots.Size
public import ShortGCD.TwoSlots.Sum

@[expose] public section

/-! # The count on one integer grid

For each history the weight charged per successful second input is the
absolute slope of the current smaller value. The next partner can be any
of four values. Their combined charge at a fixed quotient q is bounded by
eight times the new scale divided by q.
-/

namespace ShortGCD.TwoSlots

open Finset

open Real
open scoped Classical

variable {a k b m q : ℕ} {S : Finset ℕ} {B R H : ℝ} {X Y : Form} {f g : ℕ → ℕ}

/-- The bound is uniform in a finite subset. In particular, it can be
applied after any restriction based on the rest of the computation. -/
def Estimate (a : ℕ) (B R : ℝ) (k : ℕ) : Prop :=
  ∀ {S : Finset ℕ} {X Y : Form} {f g : ℕ → ℕ} {H : ℝ},
    (∀ b ∈ S, Fits a b (f b) (g b) X Y) →
    (∀ b ∈ S, (g b:ℝ) ≤ H) → R ≤ H →
    (3*B)^k * weight Y ≤ R →
    (∀ b ∈ S, Small a b R k (f b) (g b)) →
    (#S:ℝ)*weight Y ≤ 2*49^k*√R*√H

/-- All continuations within a single nonempty quotient class. -/
theorem Estimate.children (ih : Estimate a B R k) (hr : 0 < R)
    (ha : (a:ℝ) ≤ B*R) (hB : 1 ≤ B)
    (hp : (3*B)^(k+1)*weight Y ≤ R)
    (h : ∀ b ∈ S, Fits a b (f b) (g b) X Y)
    (hs : ∀ b ∈ S, Small a b R (k+1) (f b) (g b))
    (hq : ∀ b ∈ S, f b/g b = q)
    (hg : ∀ b ∈ S, R < (g b:ℝ) ∧ (g b:ℝ) ≤ H)
    (hne : S.Nonempty) :
    (#S:ℝ)*weight Y ≤ 8*(2*49^k*√R*√H)/q := by
  obtain ⟨i,hi⟩ := hne
  have hi' := h i hi
  have pq : 0 < (q:ℝ) := by exact_mod_cast (hi'.quot (hq i hi) : 0 < q)
  have hHR := (hg i hi).1.le.trans (hg i hi).2
  have hH := hr.trans_le hHR
  let r b := f b % g b
  let Z := next X Y q
  have hpay : (3*B)^k * weight Z ≤ R := by
    have hbpos : 0 < B := by linarith
    rw [pow_succ,mul_assoc] at hp
    exact (mul_le_mul_of_nonneg_left
      (hi'.budget (hq i hi) (hg i hi).1 ha hB) (by positivity)).trans hp
  have hx (b) (hb : b ∈ S) :
      0 < r b ∧ ∃ u ∈ ({a,b,f b,g b} : Finset ℕ), Small a b R k u (r b) := by
    cases hs b hb with
    | stop hle => exact False.elim ((hg b hb).1.not_ge hle)
    | step hpos hu he => exact ⟨hpos,_,hu,he⟩
  let partners : Finset ((ℕ → ℕ) × Form) := {(fun _ => a,left),(id,right),(f,X),(g,Y)}
  have hn : #partners ≤ 4 := by
    unfold partners
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply (card_insert_le ..).trans
    simp
  let good (w : (ℕ → ℕ) × Form) := S.filter fun b => Small a b R k (w.1 b) (r b)
  have hsub : S ⊆ partners.biUnion good := by
    intro b hb
    obtain ⟨u,hu,he⟩ := (hx b hb).2
    simp only [mem_insert,mem_singleton] at hu
    apply mem_biUnion.mpr
    rcases hu with hu|hu|hu|hu <;> subst u
    · exact ⟨(fun _ => a,left),by simp [partners],mem_filter.mpr ⟨hb,he⟩⟩
    · exact ⟨(id,right),by simp [partners],mem_filter.mpr ⟨hb,he⟩⟩
    · exact ⟨(f,X),by simp [partners],mem_filter.mpr ⟨hb,he⟩⟩
    · exact ⟨(g,Y),by simp [partners],mem_filter.mpr ⟨hb,he⟩⟩
  have hall (w) (hw : w ∈ partners) :
      (#(good w):ℝ)*weight Z ≤ 2*49^k*√R*√H := by
    apply ih (f:=w.1) (g:=r) (X:=w.2) _ _ hHR hpay
    · exact fun _ hb => (mem_filter.mp hb).2
    · intro b hgood
      have hb := (mem_filter.mp hgood).1
      have hpos := (hx b hb).1
      simp only [partners,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl
      · exact (h b hb).originalA (hq b hb) hpos
      · exact (h b hb).originalB (hq b hb) hpos
      · exact (h b hb).pierce (hq b hb) hpos
      · exact (h b hb).euclid (hq b hb) hpos
    · intro b hgood
      have hb := (mem_filter.mp hgood).1
      exact (Nat.cast_le.2 (Nat.mod_lt (f b) (h b hb).pos).le).trans (hg b hb).2
  have ht : (#S:ℝ)*weight Z ≤ 4*(2*49^k*√R*√H) := by
    have hcard := (card_le_card hsub).trans card_biUnion_le
    have hle : (#S:ℝ) ≤ ∑ w ∈ partners, (#(good w):ℝ) := by exact_mod_cast hcard
    apply (mul_le_mul_of_nonneg_right hle (weight_nonneg _)).trans
    rw [Finset.sum_mul]
    apply (sum_le_sum hall).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  rw [le_div_iff₀ pq]
  have hl : (q:ℝ)*weight Y ≤ 2*weight Z := hi'.growth (hq i hi)
  linarith only [ht,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) #S)]

theorem Estimate.continuing (ih : Estimate a B R k) (hr : 0 < R)
    (ha : (a:ℝ) ≤ B*R) (hB : 1 ≤ B)
    (hp : (3*B)^(k+1)*weight Y ≤ R)
    (h : ∀ b ∈ S, Fits a b (f b) (g b) X Y)
    (hs : ∀ b ∈ S, Small a b R (k+1) (f b) (g b))
    (hg : ∀ b ∈ S, R < (g b:ℝ) ∧ (g b:ℝ) ≤ H) :
    (#S:ℝ)*weight Y ≤ 48*(2*49^k*√R*√H) := by
  by_cases he : S.Nonempty
  case neg =>
    simp only [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  let quot (b : ℕ) := f b/g b
  obtain ⟨i,hi,hle⟩ := exists_min_image S quot he
  let m := quot i
  have hm : 0 < m := (h i hi).quot rfl
  have ha' (b) (hb : b ∈ S) : quot b ≤ a := (Nat.div_le_self ..).trans (h b hb).top
  have hm' : m ≤ a := ha' i hi
  have hH := hr.trans_le ((hg i hi).1.le.trans (hg i hi).2)
  have hcard : #S = ∑ q ∈ Icc m a, #(S.filter fun b => quot b = q) :=
    card_eq_sum_card_fiberwise (f:=quot) (by
      intro b hb
      exact mem_Icc.mpr ⟨hle b hb,ha' b hb⟩)
  rw [hcard,Nat.cast_sum,Finset.sum_mul]
  let C : ℝ := 8*(2*49^k*√R)
  calc
    _ ≤ ∑ q ∈ Icc m a, C * (√(4*m*H/q)/(q:ℝ)) := by
      apply sum_le_sum
      intro q _
      let T := S.filter fun b => quot b = q
      by_cases ht : T.Nonempty
      · have hT : T ⊆ S := filter_subset ..
        have hq (b) (hb : b ∈ T) : f b/g b = q := (mem_filter.mp hb).2
        have hv (b) (hb : b ∈ T) : R < (g b:ℝ) ∧ (g b:ℝ) ≤ 4*m*H/q :=
          ⟨(hg b (hT hb)).1,(h b (hT hb)).envelope (h i hi) (hq b hb) rfl
            (hg b (hT hb)).2 (hg i hi).2⟩
        apply (ih.children hr ha hB hp (fun b hb => h b (hT hb))
          (fun b hb => hs b (hT hb)) hq hv ht).trans
        unfold C
        exact le_of_eq (by ring)
      · change (#T:ℝ)*weight Y ≤ _
        rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero,zero_mul]
        unfold C
        positivity
    _ = C * ∑ q ∈ Icc m a, (√(4*m*H/q)/(q:ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ C * (6*√H) := mul_le_mul_of_nonneg_left (quotient_sum hm hm' hH.le)
      (by unfold C; positivity)
    _ = _ := by unfold C; ring

lemma terminal (hr : 0 < R) (hH : R ≤ H) :
    2*R ≤ 2*√R*√H := by
  have hs : √R ≤ √H := Real.sqrt_le_sqrt hH
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((Real.mul_self_sqrt hr.le).symm.le.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
    (by norm_num)

theorem estimate (hr : 0 < R) (ha : (a:ℝ) ≤ B*R) (hB : 1 ≤ B) (k : ℕ) :
    Estimate a B R k := by
  induction k with
  | zero =>
    intro S X Y f g H h _ hH hp hs
    rw [pow_zero,one_mul] at hp
    rw [pow_zero,mul_one]
    exact (spacing h (fun b hb => by cases hs b hb with | stop hh => exact hh) hp).trans
      (terminal hr hH)
  | succ k ih =>
    intro S X Y f g H h hg hH hp hs
    let T := S.filter fun b => (g b:ℝ) ≤ R
    let U := S.filter fun b => ¬(g b:ℝ) ≤ R
    have hT : T ⊆ S := filter_subset ..
    have hU : U ⊆ S := filter_subset ..
    have hpay : weight Y ≤ R :=
      (le_mul_of_one_le_left (weight_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ 3*B))).trans hp
    have ht : (#T:ℝ)*weight Y ≤ 2*√R*√H :=
      (spacing (S:=T) (fun b hb => h b (hT hb)) (fun b hb => (mem_filter.mp hb).2) hpay).trans
        (terminal hr hH)
    have hu := ih.continuing (S:=U) hr ha hB hp (fun b hb => h b (hU hb))
      (fun b hb => hs b (hU hb)) (fun b hb =>
        ⟨lt_of_not_ge (mem_filter.mp hb).2,hg b (hU hb)⟩)
    have he : #T + #U = #S := card_filter_add_card_filter_not ..
    have hh : (1:ℝ) ≤ 49^k := one_le_pow₀ (by norm_num)
    rw [← he,Nat.cast_add,add_mul,pow_succ]
    linarith only [ht,hu,mul_le_mul_of_nonneg_right hh (show 0 ≤ √R*√H by positivity)]

end ShortGCD.TwoSlots
