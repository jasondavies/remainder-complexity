module

public import ShortGCD.ExactCertificates

@[expose] public section

/-! # Both additive gaps occur

A two-step derivation using the same dividend twice can require two
additional remainder facts to certify the gcd in the absence of one-tests.
-/

namespace ShortGCD
open Finset
namespace GapExample

variable {a b r : ℕ} {F : Finset RemFact}

/-- The possible answers to a single extra zero fact in the diagram
13 % 5 = 3, 13 % 3 = 1. The argument c is the dividend in that fact. -/
def witness (c x : ℕ) : ℕ :=
  if x = 13 then (if c = 5 then 11 else if c = 3 then 14 else 8)
  else if x = 5 then (if c = 5 then 4 else 5)
  else if x = 3 then (if c = 3 then 4 else 3)
  else if x = 1 then 2 else 0

def labels : Finset ℕ := {0,1,3,5,13}

lemma table : ∀ c ∈ labels,
    witness c 1 ≠ Nat.gcd (witness c 13) (witness c 5) ∧
    ∀ x ∈ labels, (witness c x = 0 ↔ x = 0) ∧
      ∀ y ∈ labels, y ≠ 0 → x%y ∈ labels → (x%y = 0 → x = c) →
        witness c (x%y) = witness c x % witness c y := by
  decide +kernel

structure Pattern (a b r : ℕ) : Prop where
  hg : 0 < Nat.gcd a b
  hgr : Nat.gcd a b < r
  hrb : r < b
  hba : b < a
  hab : a % b = r
  har : a % r = Nat.gcd a b
  hbr : Nat.gcd a b < b % r

def label (a b r x : ℕ) : ℕ :=
  if x = a then 13 else if x = b then 5 else if x = r then 3
  else if x = Nat.gcd a b then 1 else 0

def points (a b r : ℕ) : Finset ℕ := {0,Nat.gcd a b,r,b,a}

lemma label_mem (a b r x : ℕ) : label a b r x ∈ labels := by
  unfold label
  split_ifs <;> decide

lemma label_zero (h : Pattern a b r) {x} (hx : x ∈ points a b r) :
    label a b r x = 0 ↔ x = 0 := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h
  simp only [points,mem_insert,mem_singleton] at hx
  unfold label
  split_ifs <;> grind

lemma label_rem (h : Pattern a b r) {x y} (hx : x ∈ points a b r)
    (hy : y ∈ points a b r) (hp : y ≠ 0) (hz : x%y ∈ points a b r) :
    label a b r (x%y) = label a b r x % label a b r y := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  have h7 := Nat.mod_lt b (show 0 < r by omega)
  have h8 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b)
  have h9 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)
  have h10 : r % Nat.gcd a b = 0 := Nat.mod_eq_zero_of_dvd
    (h4 ▸ (Nat.dvd_mod_iff (Nat.gcd_dvd_right a b)).mpr (Nat.gcd_dvd_left a b))
  simp only [points,mem_insert,mem_singleton] at hx hy hz
  have hl0 : label a b r 0 = 0 := by unfold label; split_ifs <;> omega
  have hl1 : label a b r (Nat.gcd a b) = 1 := by unfold label; split_ifs <;> omega
  have hl3 : label a b r r = 3 := by unfold label; split_ifs <;> omega
  have hl5 : label a b r b = 5 := by unfold label; split_ifs <;> omega
  have hl13 : label a b r a = 13 := by simp [label]
  have hlo {x y : ℕ} (h : x < y) : x%y = x := Nat.mod_eq_of_lt h
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl|rfl <;>
    first | omega | (simp [h4,h5,h8,h9,h10,hl0,hl1,hl3,hl5,hl13,
      hlo h1,hlo h2,hlo h3,hlo (h1.trans h2),hlo (h2.trans h3),hlo (h1.trans (h2.trans h3))])

lemma first_output (h : Pattern a b r) (hs : SoundRems F) (hg : Reach F a b (Nat.gcd a b)) :
    {r,Nat.gcd a b} ⊆ Diagram.interior a b F := by
  obtain ⟨h0,h1,h2,h3,h4,_,_⟩ := h
  have hr : r ∈ F.image Diagram.result := by
    by_contra hn
    have aux {x} (hx : Reach F a b x) : x = 0 ∨ x = a ∨ x = b := by
      induction hx with
      | left => tauto
      | right => tauto
      | @step x y z hf _ _ ihx ihy =>
        obtain ⟨hp,he⟩ := hs _ hf
        have hz : z ≠ r := fun he => hn (he ▸ mem_image_of_mem Diagram.result hf)
        change z = x%y at he
        change y ≠ 0 at hp
        rw [he] at hz ⊢
        have hba := Nat.mod_eq_of_lt h3
        grind [Nat.zero_mod,Nat.mod_self]
    have := aux hg
    omega
  have hg' : Nat.gcd a b ∈ F.image Diagram.result := by
    generalize hh : Nat.gcd a b = g at hg
    cases hg with
    | left => omega
    | right => omega
    | step hf _ _ => exact mem_image_of_mem Diagram.result hf
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact mem_filter.mpr ⟨hr,by omega⟩
  · rw [mem_singleton.mp hz]
    exact mem_filter.mpr ⟨hg',by omega⟩


lemma cost (h : Pattern a b r) : G a b = 2 := by
  have h0 := h.hg
  have h1 := h.hgr
  have h2 := h.hrb
  have h3 := h.hba
  apply le_antisymm
  · have hd : Derives {a,b} 1 (insert r {a,b}) := by
      rw [← h.hab]
      exact .step (.refl _) (by simp) (by simp) (by omega)
    exact G_le ⟨2,_,le_rfl,hd.step (x := a) (y := r) (by simp) (by simp) (by omega),
      by simp [h.har]⟩
  obtain ⟨F,hs,hc,hg⟩ := (generates_G a b).to_facts
  have he := card_le_card (first_output h hs hg)
  rw [card_pair h1.ne'] at he
  exact he.trans ((Diagram.interior_card _ _ _).trans hc)

lemma large_gap (h : Pattern a b r) : callsGcd a b = G a b + 2 := by
  have h0 := h.hg
  have h1 := h.hgr
  have h2 := h.hrb
  have h3 := h.hba
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hu := callsGcd_le (b := b) ha
  by_contra hne
  obtain ⟨U,hU,he,hk⟩ := Nat.sInf_mem (callsGcd_set_nonempty a b)
  change U.rems.card = callsGcd a b at hk
  have hcost := cost h
  have hlt := Diagram.gcd_interior_lt ha hb h3.ne' hU he
  have hsub := first_output h hU.1.1 hU.2.2.1
  have hpair := card_pair h1.ne'
  have hi := eq_of_subset_of_card_le hsub (by omega)
  have hp {x} (hx : Reach U.rems a b x) : x ∈ points a b r := by
    by_cases ht : x = 0 ∨ x = a ∨ x = b
    · simp only [points,mem_insert,mem_singleton]; tauto
    have hx' : x ∈ U.rems.image Diagram.result := by
      cases hx with
      | left | right => tauto
      | step hf _ _ => exact mem_image_of_mem Diagram.result hf
    have hh : x ∈ Diagram.interior a b U.rems := mem_filter.mpr ⟨hx',by omega⟩
    rw [← hi] at hh
    simp only [points,mem_insert,mem_singleton] at hh ⊢
    tauto
  let Z := U.rems.filter fun f => f.2.2 = 0
  have hzc : Z.card ≤ 1 := by
    have hsub' : ({r,Nat.gcd a b} : Finset ℕ) ⊆
        (U.rems.filter fun f => ¬f.2.2 = 0).image Diagram.result := by
      intro x hx
      obtain ⟨hm,hpos,_⟩ := mem_filter.mp (hsub hx)
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hm
      exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,hpos.ne'⟩,rfl⟩
    have hle := (card_le_card hsub').trans card_image_le
    have hh := card_filter_add_card_filter_not (s := U.rems) (fun f => f.2.2 = 0)
    unfold Z
    omega
  obtain ⟨c,hc,hdiv⟩ : ∃ c ∈ labels, ∀ f ∈ Z, label a b r f.1 = c := by
    by_cases hn : Z.Nonempty
    · obtain ⟨f,hf⟩ := hn
      exact ⟨_,label_mem a b r f.1,fun v hv => by rw [card_le_one.mp hzc v hv f hf]⟩
    · exact ⟨0,by decide,fun f hf => (hn ⟨f,hf⟩).elim⟩
  let π := fun x => witness c (label a b r x)
  have hw := table c hc
  have hz {x} (hx : x ∈ points a b r) : π x = 0 ↔ x = 0 :=
    ((hw.2 _ (label_mem a b r x)).1).trans (label_zero h hx)
  have hπ : U.Respects π := by
    refine ⟨?_, fun p h => (hz (hp (hU.2.1.2.1 _ h))).trans (hU.1.2.1 p h),by simp [he]⟩
    intro f hf
    obtain ⟨hy,heq⟩ := hU.1.1 _ hf
    obtain ⟨hx',hy'⟩ := hU.2.1.1 _ hf
    have he' := label_rem h (hp hx') (hp hy') hy
      (heq ▸ hp (Reach.step hf hx' hy'))
    rw [← heq] at he'
    have hzero := label_zero h (hp (Reach.step hf hx' hy'))
    refine ⟨mt (hz (hp hy')).mp hy,?_⟩
    unfold π
    rw [he']
    exact (hw.2 _ (label_mem _ _ _ _)).2 _ (label_mem _ _ _ _)
      (mt (label_zero h (hp hy')).mp hy) (he' ▸ label_mem _ _ _ f.2.2)
      (fun he => hdiv f (mem_filter.mpr ⟨hf,hzero.mp (he'.trans he)⟩))
  have hl1 : label a b r (Nat.gcd a b) = 1 := by unfold label; split_ifs <;> omega
  have hl5 : label a b r b = 5 := by unfold label; split_ifs <;> omega
  have ht := hU.2.2.2 π hπ
  have hla : label a b r a = 13 := by simp [label]
  unfold π at ht
  rw [hl1,hl5,hla] at ht
  exact hw.1 ht

/-- The two-extra-fact gap persists on an infinite ray, including
negative instances of coprimeness. -/
theorem multiples {d : ℕ} (hd : 0 < d) :
    G (d*13) (d*5) = 2 ∧ callsGcd (d*13) (d*5) = 4 := by
  have h : Pattern (d*13) (d*5) (d*3) := by
    constructor <;> (try simp only [Nat.gcd_mul_left,Nat.mul_mod_mul_left,
      show Nat.gcd 13 5 = 1 by decide,show 13%5 = 3 by decide,
      show 13%3 = 1 by decide,show 5%3 = 2 by decide]) <;> omega
  exact ⟨cost h,by rw [large_gap h,cost h]⟩

end GapExample

theorem both_gaps :
    (G 6 3 = 0 ∧ callsGcd 6 3 = 1) ∧ (G 13 5 = 2 ∧ callsGcd 13 5 = 4) := by
  have h : GapExample.Pattern 13 5 3 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hu : callsGcd 6 3 ≤ 1 := callsGcd_le_one (by decide) (by decide)
  have hl : G 6 3 < callsGcd 6 3 := G_lt_callsGcd (by decide) (by decide) (by decide)
  have h1 := GapExample.cost h
  have h2 := GapExample.large_gap h
  omega

end ShortGCD
