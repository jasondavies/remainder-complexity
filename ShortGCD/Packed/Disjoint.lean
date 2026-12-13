module

public import ShortGCD.Packed.Cluster
public import ShortGCD.Composition

@[expose] public section

/-! # Opening a packet on arbitrary well-separated positive residues

The step and the translation come from disjoint pairs of the original
residues. No hypothesis is made on their gcd or how they were indexed.
-/

namespace ShortGCD.Packed.Prefix

open Finset Acceleration

variable {S : ℕ → Prop} {U T : Finset ℕ} {b d t H X G m n : ℕ}

def Translates (S : ℕ → Prop) (d H X D : ℕ) : Prop :=
  (∀ i, 0 < i → i ≤ H+1 → Get S d (i*X)) ∧
  (∀ j ≤ H, Get S d (D+j*X))

lemma Translates.mono {D : ℕ} (h : Translates S d H X D) (ht : d ≤ t) :
    Translates S t H X D :=
  ⟨fun i hi hp => (h.1 i hi hp).mono ht,fun j hj => (h.2 j hj).mono ht⟩

private lemma finish (f : Family S d H X G b T) (hx : 0 < X)
    (h : H+1 ≤ b) (hc : 1 < #T) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ Translates S (d+1) H X (Nat.dist u v) := by
  obtain ⟨u,hu,v,hv,he⟩ : ∃ u ∈ T, ∃ v ∈ T, u < v := by
    obtain ⟨u,hu,v,hv,he⟩ := one_lt_card.mp hc
    rcases lt_or_gt_of_ne he with he|he
    · exact ⟨u,hu,v,hv,he⟩
    · exact ⟨v,hv,u,hu,he⟩
  refine ⟨u,hu,v,hv,he.ne,?_,?_⟩
  · intro i _ hi
    exact f.across hx hu hu (Nat.zero_le _) (hi.trans h) hi (by simp)
  · intro j hj
    apply f.across hx hu hv (Nat.zero_le _) (by omega : j ≤ b) (by omega)
    rw [Nat.dist_eq_sub_of_le he.le, zero_mul]
    omega

theorem family_translates (f : Family S d H X G b T) (hx : 0 < X)
    (h : H+1 ≤ b+t) (hb : 0 < b) (hc : 2*16^t ≤ #T) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ Translates S (d+t+1) H X (Nat.dist u v) := by
  induction t generalizing d b T with
  | zero => exact finish f hx h hc
  | succ t ih =>
    by_cases hh : H+1 ≤ b
    · have := Nat.one_le_pow (t+1) 16 (by decide)
      obtain ⟨u,hu,v,hv,he,ht⟩ := finish f hx hh (by omega)
      exact ⟨u,hu,v,hv,he,ht.mono (by omega)⟩
    obtain ⟨A,ha,fa,hs⟩ := f.double_dist hx (by omega) (t:=2*16^t) (by positivity)
      (by rw [pow_succ'] at hc; convert hc using 1; ring)
    obtain ⟨x,hx',y,hy',hne,ht⟩ := ih fa (by omega) (by omega) ha
    obtain ⟨u,hu,v,hv,he⟩ := hs x hx' y hy'
    rw [he] at ht
    have hp := Nat.dist_pos_of_ne hne
    rw [he] at hp
    exact ⟨u,hu,v,hv,by rintro rfl; simp at hp,ht.mono (by omega)⟩

/-- Two dyadic selections suffice. In the second, split once more
to ensure a ratio of at most 3/2. -/
private lemma comparable (h : ∀ x ∈ U, x < m ∧ m ≤ 2^d*x)
    (hn : 0 < n) (hs : (d+1)*(2*n) ≤ #U) :
    ∃ T ⊆ U, n ≤ #T ∧ ∀ x ∈ T, ∀ y ∈ T, 2*x ≤ 3*y := by
  obtain ⟨V,hv,hc,he⟩ := dyadic h hs
  let a := V.min' (card_pos.mp (by omega))
  have ha : a ∈ V := min'_mem ..
  rcases dichotomy (fun x => 2*x ≤ 3*a) hc with hh|hh
  · refine ⟨_,(filter_subset ..).trans hv,hh,?_⟩
    intro x hx y hy
    have hl : a ≤ y := min'_le V _ (mem_filter.mp hy).1
    have := (mem_filter.mp hx).2
    omega
  · refine ⟨_,(filter_subset ..).trans hv,hh,?_⟩
    intro x hx y hy
    have := he x (mem_filter.mp hx).1 _ ha
    have := (mem_filter.mp hy).2
    omega

def sideCount (H d : ℕ) := 200*(H+1)*((d+1)*(2*familySize H)+1)

private theorem ladder (hx : 0 < X)
    (h : ∀ x ∈ T, 0 < x → x < m ∧ m ≤ 2^d*x)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x < y → x+X ≤ y)
    (hs : sideCount H d ≤ #T)
    (hav : ∀ x ∈ T, Get S 1 x ∧ Get S 1 (x+X)) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ Translates S (1+H+1) H X (Nat.dist u v) := by
  obtain ⟨B,hb,hn,hl,hg⟩ := thin hx (by positivity : 0 < 200*(H+1)) hsep hs
  obtain ⟨A,ha,hc,hr⟩ := comparable (fun x hy => h x (hb hy)
    ((show 0 < 200*(H+1)*X by positivity).trans_le (hl x hy))) (familySize_pos H) hn
  have sub := ha.trans hb
  have hf : Family S 1 H X X 1 A := by
    refine ⟨hr,?_,?_,?_⟩
    · intro x h₁
      have := hl x (ha h₁)
      rw [mul_assoc] at this
      omega
    · intro x h₁ y h₂ hne
      constructor
      · rw [← mul_assoc,← mul_assoc]
        rcases lt_or_gt_of_ne hne with hlt|hlt
        · have := hg x (ha h₁) y (ha h₂) hlt
          rw [Nat.dist_eq_sub_of_le hlt.le,show 2*100 = 200 by decide]
          omega
        · have := hg y (ha h₂) x (ha h₁) hlt
          rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hlt.le,show 2*100 = 200 by decide]
          omega
      exact Nat.le_of_dvd hx (Nat.gcd_dvd_left ..)
    intro x h₁ j hj
    obtain ⟨hu,hv⟩ := hav x (sub h₁)
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp [hu,hv]
  obtain ⟨u,hu,v,hv,he,ht⟩ := family_translates hf hx (by omega : H+1 ≤ 1+H)
    (by decide) hc
  exact ⟨u,sub hu,v,sub hv,he,ht⟩

def clusterConstant (H : ℕ) := 8*(200*(H+1)*(2*familySize H+1)+1)

lemma cluster_size (H : ℕ) (hd : 1 ≤ d) :
    (d+1)*(2*sideCount H d + 2) ≤ clusterConstant H * d^2 := by
  have h : sideCount H d + 1 ≤ (200*(H+1)*(2*familySize H+1)+1)*(d+1) := by
    unfold sideCount
    ring_nf
    omega
  calc
    _ = 2*(sideCount H d+1)*(d+1) := by ring
    _ ≤ 2*((200*(H+1)*(2*familySize H+1)+1)*(d+1))*(d+1) := by gcongr
    _ = (200*(H+1)*(2*familySize H+1)+1)*(2*(d+1)^2) := by ring
    _ ≤ (200*(H+1)*(2*familySize H+1)+1)*(8*d^2) := by
      exact Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by unfold clusterConstant; ring

/-- The two pairs which supply the common step and the translation. -/
def DisjointPairs (U : Finset ℕ) (X D : ℕ) :=
  ∃ a ∈ U, ∃ b ∈ U, ∃ u ∈ U, ∃ v ∈ U, a < b ∧ u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧
    u ≠ v ∧ X = b-a ∧ D = Nat.dist u v

theorem disjoint_cluster (hs : clusterConstant H * d^2 ≤ #U) (hd : 1 ≤ d)
    (h : ∀ x ∈ U, x < m ∧ m ≤ 2^d*x)
    (hg : ∀ x ∈ U, ∀ y ∈ U, x < y → m ≤ 2^d*(y-x)) :
    ∃ X D, 0 < X ∧ 0 < D ∧ DisjointPairs U X D ∧
      Translates (· ∈ U) (1+H+1) H X D := by
  obtain ⟨T,ht,hc,he⟩ := dyadic h ((cluster_size H hd).trans hs)
  obtain ⟨a,ha,b,hb,hab,hgap⟩ := closest (T := T) (by omega)
  obtain ⟨A,hA,hn,c,hc',e,he',hout⟩ := outside hc ha hb hab hgap
  let f := fun z => Nat.dist z e
  have hf : ∀ u ∈ A, ∀ v ∈ A, Nat.dist (f u) (f v) = Nat.dist u v := by
    intro u hu v hv
    have hu' := (hout u hu).2.2.1
    have hv' := (hout v hv).2.2.1
    rw [← (hout v hv).2.2.2 u hu,←hu',←hv']
    unfold f Nat.dist
    omega
  have hcA : #(A.image f) = #A := by
    apply card_image_of_injOn
    intro u hu v hv huv
    have := hf u hu v hv
    rw [huv,Nat.dist_self] at this
    unfold Nat.dist at this
    omega
  have hf' : ∀ x ∈ A.image f, 0 < x → x < m ∧ m ≤ 2^d*x := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    intro hp
    have h₁ := ht (hA hz)
    have h₂ := ht he'
    have h₃ := (h _ h₁).1
    have h₄ := (h _ h₂).1
    constructor
    · unfold f Nat.dist; omega
    unfold f at hp ⊢
    rcases le_total z e with hle|hle
    · rw [Nat.dist_eq_sub_of_le hle] at hp ⊢
      exact hg _ h₁ _ h₂ (by omega)
    rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hle] at hp ⊢
    exact hg _ h₂ _ h₁ (by omega)
  have hsep : ∀ x ∈ A.image f, ∀ y ∈ A.image f, x < y → x+(b-a) ≤ y := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    intro hlt
    have hd' := hgap u (hA hu) v (hA hv) (ne_of_apply_ne _ hlt.ne)
    rw [←hf u hu v hv,Nat.dist_eq_sub_of_le hlt.le] at hd'
    omega
  have get : ∀ x ∈ T, ∀ y ∈ T, Get (· ∈ U) 1 (Nat.dist x y) := by
    intro x hx y hy
    have gx : Get (· ∈ U) 0 x := .leaf (ht hx)
    have gy : Get (· ∈ U) 0 y := .leaf (ht hy)
    rcases le_total x y with hxy|hxy
    · rw [Nat.dist_eq_sub_of_le hxy]
      exact gy.difference gx (by omega) (by have := he y hy x hx; omega)
    rw [Nat.dist_comm,Nat.dist_eq_sub_of_le hxy]
    exact gx.difference gy (by omega) (by have := he x hx y hy; omega)
  have hav : ∀ x ∈ A.image f, Get (· ∈ U) 1 x ∧ Get (· ∈ U) 1 (x+(b-a)) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    refine ⟨get _ (hA hz) _ he',?_⟩
    unfold f
    rw [(hout _ hz).2.2.1]
    exact get _ (hA hz) _ hc'
  obtain ⟨x,hx,y,hy,hxy,hr⟩ := ladder (by omega : 0 < b-a) hf' hsep (hn.trans_eq hcA.symm) hav
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact ⟨b-a,_,by omega,Nat.dist_pos_of_ne hxy,
    ⟨a,ht ha,b,ht hb,u,ht (hA hu),v,ht (hA hv),hab,(hout u hu).1,(hout u hu).2.1,
      (hout v hv).1,(hout v hv).2.1,ne_of_apply_ne _ hxy,rfl,hf u hu v hv⟩,hr⟩

variable {A : Finset ℕ}

/-- Replace the leaves by actual computations with a uniform budget. -/
theorem calls_of_get {x c : ℕ} (h : Get (· ∈ U) d x)
    (hc : ∀ u ∈ U, Generates A c u) :
    Generates A (2^d*(c+1)-1) x := by
  induction h with
  | @leaf d x hx =>
    apply (hc x hx).mono_cost
    have := Nat.le_mul_of_pos_left (c+1) (pow_pos (by decide : 0 < 2) d)
    omega
  | @reduce d x y _ _ hy hx' hy' =>
    obtain ⟨i,T,hi,hT,hx⟩ := hx'
    obtain ⟨j,V,hj,hV,hy'⟩ := hy'.enlarge hT.subset
    refine ⟨i+j+1,_,?_,(hT.trans hV).step (hV.subset hx) hy' hy,mem_insert_self ..⟩
    rw [pow_succ',mul_assoc]
    have := Nat.le_mul_of_pos_left (c+1) (pow_pos (by decide : 0 < 2) d)
    omega

theorem gather_calls {c : ℕ} (h : ∀ u ∈ U, Generates A c u) :
    ∃ k T, k ≤ #U*c ∧ Derives A k T ∧ U ⊆ T := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,A,Nat.zero_le _,.refl _,empty_subset _⟩
  | @insert u U hu ih =>
    obtain ⟨i,V,hi,hV,hs⟩ := ih fun x hx => h x (mem_insert_of_mem hx)
    obtain ⟨j,T,hj,hT,he⟩ := (h u (mem_insert_self ..)).enlarge hV.subset
    refine ⟨i+j,T,?_,hV.trans hT,insert_subset he (hs.trans hT.subset)⟩
    rw [card_insert_of_notMem hu,Nat.succ_mul]
    exact Nat.add_le_add hi hj

theorem collect_list {B x y : ℕ} (h₁ : ∀ i, 0 < i → i ≤ B → Get (· ∈ U) d (i*x))
    (h₂ : ∀ j ≤ H, Get (· ∈ U) d (y+j*x)) (ha : ∀ u ∈ U, Generates A 1 u) :
    ∃ k T, k ≤ (B+(H+1))*(2^d*2-1) ∧ Derives A k T ∧
      (∀ i, 0 < i → i ≤ B → i*x ∈ T) ∧ (∀ j ≤ H, y+j*x ∈ T) := by
  let V := ((Icc 1 B).image (fun i => i*x)) ∪ ((range (H+1)).image (fun j => y+j*x))
  have hc : #V ≤ B+(H+1) := by
    apply (card_union_le ..).trans
    apply (Nat.add_le_add card_image_le card_image_le).trans
    simp [Nat.card_Icc]
  have hv : ∀ a ∈ V, Get (· ∈ U) d a := by
    intro a h
    rcases mem_union.mp h with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact h₁ i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact h₂ j (Nat.le_of_lt_succ (mem_range.mp hj))
  obtain ⟨k,T,hk,hT,hsub⟩ := gather_calls (fun a h => calls_of_get (hv a h) ha)
  refine ⟨_,_,hk.trans (Nat.mul_le_mul_right _ hc),hT,?_,?_⟩
  · intro i hi hu
    exact hsub (mem_union_left _ (mem_image_of_mem _ (mem_Icc.mpr ⟨hi,hu⟩)))
  intro j hj
  exact hsub (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj))))

/-- A single derivation produces both progressions. Its cost depends only
on the requested length, not on the modulus or separation scale. -/
theorem cluster_calls (hs : clusterConstant H * d^2 ≤ #U) (hd : 1 ≤ d)
    (h : ∀ x ∈ U, x < m ∧ m ≤ 2^d*x)
    (hg : ∀ x ∈ U, ∀ y ∈ U, x < y → m ≤ 2^d*(y-x))
    (ha : ∀ x ∈ U, Generates A 1 x) :
    ∃ X D k T, 0 < X ∧ 0 < D ∧ DisjointPairs U X D ∧
      k ≤ 2*(H+1)*(2^(H+3)-1) ∧ Derives A k T ∧
      (∀ i, 0 < i → i ≤ H+1 → i*X ∈ T) ∧ (∀ j ≤ H, D+j*X ∈ T) := by
  obtain ⟨X,D,hx,hd',hp,ht⟩ := disjoint_cluster hs hd h hg
  obtain ⟨k,T,hk,hT,hv⟩ := collect_list ht.1 ht.2 ha
  rw [show H+1+(H+1) = 2*(H+1) by omega,show 2^(1+H+1)*2 = (2:ℕ)^(H+3) by
    rw [show H+3 = 1+H+1+1 by omega,pow_succ _ (1+H+1)]] at hk
  exact ⟨X,D,k,T,hx,hd',hp,hk,hT,hv⟩

end ShortGCD.Packed.Prefix
