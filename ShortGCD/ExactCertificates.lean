module

public import ShortGCD.Perturbation
public import ShortGCD.BookCertificates

@[expose] public section

/-! # The exact cost of the decision problem on positive inputs

The intrinsic complexities of coprimeness and gcd in the structure with
one-tests agree on all inputs. On distinct positive inputs, gcd
without one-tests costs either one or two facts more than generation.
-/

namespace ShortGCD
open Finset

namespace Diagram
variable {a b : ℕ} {F : Finset RemFact} {π : ℕ → ℕ}

/-- Retain only positive non-input outputs whose images are at least the
image of the gcd. Those outputs still suffice to generate the gcd. -/
theorem core_bound (ha : 0 < a) (hs : SoundRems F)
    (hr : ∀ f ∈ F, π f.2.1 ≠ 0 ∧ π f.2.2 = π f.1 % π f.2.1)
    (hg : Reach F a b (Nat.gcd a b)) :
    G a b ≤ ((interior a b F).filter fun x => π (Nat.gcd a b) ≤ π x).card := by
  let g := Nat.gcd a b
  let C := (interior a b F).filter fun x => π g ≤ π x
  let R := F.filter fun f => result f ∈ C
  have aux {x} (h : Reach F a b x) (hp : 0 < x) (ht : π g ≤ π x) : Reach R a b x := by
    induction h with
    | left => exact .left
    | right => exact .right
    | @step x y z hf _ _ ihx ihy =>
      by_cases hza : z = a
      · exact hza.symm ▸ Reach.left
      by_cases hzb : z = b
      · exact hzb.symm ▸ Reach.right
      obtain ⟨hy,he⟩ := hs (x,y,z) hf
      obtain ⟨hy',he'⟩ := hr (x,y,z) hf
      dsimp only at hy he hy' he'
      have hc : z ∈ C := mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_image_of_mem result hf,hp,hza,hzb⟩,ht⟩
      exact .step (mem_filter.mpr ⟨hf,hc⟩)
        (ihx (hp.trans_le (he.trans_le (Nat.mod_le _ _)))
          (ht.trans (he'.trans_le (Nat.mod_le _ _))))
        (ihy (Nat.pos_of_ne_zero hy)
          (ht.trans (he'.trans_le (Nat.mod_lt _ (Nat.pos_of_ne_zero hy')).le)))
  have hR : SoundRems R := fun f h => hs f (mem_filter.mp h).1
  obtain ⟨l,hl,hw,hnd,hfacts⟩ := exists_list_of_reach hR
    (aux hg (Nat.gcd_pos_of_pos_left b ha) le_rfl)
  refine G_le ⟨l.length,l.toFinset ∪ {a,b},?_,by simpa using validFrom_derives hl,?_⟩
  · rw [← List.toFinset_card_of_nodup hnd]
    apply card_le_card
    intro x hx
    obtain ⟨f,hf,rfl⟩ := hfacts x (List.mem_toFinset.mp hx)
    exact (mem_filter.mp hf).2
  · simp only [List.mem_cons] at hw
    simpa [or_assoc,or_comm,or_left_comm] using hw

theorem interior_bound (ha : 0 < a) (hs : SoundRems F) (hg : Reach F a b (Nat.gcd a b)) :
    G a b ≤ (interior a b F).card :=
  (core_bound (π := id) ha hs hs hg).trans (card_filter_le _ _)

/-- If one input image is smaller than the image of a positive result,
the other input must already be that result. -/
lemma uses_both (hs : SoundRems F)
    (hr : ∀ f ∈ F, π f.2.1 ≠ 0 ∧ π f.2.2 = π f.1 % π f.2.1)
    {x} (h : Reach F a b x) (hp : 0 < x) :
    x = a ∨ x = b ∨ π x ≤ π a ∧ π x ≤ π b := by
  induction h with
  | left => exact .inl rfl
  | right => exact .inr (.inl rfl)
  | @step x y z hf _ _ ihx ihy =>
    obtain ⟨hy,he⟩ := hs (x,y,z) hf
    obtain ⟨hy',he'⟩ := hr (x,y,z) hf
    dsimp only at hy he hy' he'
    have hx := hp.trans_le (he.trans_le (Nat.mod_le _ _))
    have hxy : x ≠ y := fun h => by rw [he,h,Nat.mod_self] at hp; omega
    right; right
    rw [he']
    have h1 := Nat.mod_le (π x) (π y)
    have h2 := Nat.mod_lt (π x) (Nat.pos_of_ne_zero hy')
    have h3 := ihx hx
    have h4 := ihy (Nat.pos_of_ne_zero hy)
    grind

end Diagram

open Diagram
variable {a b : ℕ}

theorem G_lt_callsGcd (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    G a b < callsGcd a b := by
  obtain ⟨U,hU,h1,hk⟩ := Nat.sInf_mem (callsGcd_set_nonempty a b)
  unfold callsGcd
  rw [← hk]
  exact (interior_bound ha hU.1.1 hU.2.2.1).trans_lt (gcd_interior_lt ha hb hab hU h1)

lemma callsGcd_le_one (ha : 0 < a) (hg : Nat.gcd a b = a ∨ Nat.gcd a b = b) :
    callsGcd a b ≤ 1 := by
  let g := Nat.gcd a b
  obtain ⟨x,hx⟩ : ∃ x, (x = b ∧ g = a) ∨ (x = a ∧ g = b) := by
    rcases hg with h|h
    · exact ⟨b,.inl ⟨rfl,h⟩⟩
    · exact ⟨a,.inr ⟨rfl,h⟩⟩
  let U : Cert := ⟨{(x,g,0)},{(0,true)},∅⟩
  have hx' : Reach U.rems a b x := by
    rcases hx with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact .right
    · exact .left
  have hg' : Reach U.rems a b g := by
    rcases hg with h|h
    · exact h.symm ▸ Reach.left
    · exact h.symm ▸ Reach.right
  have hd : g ∣ x := by
    rcases hx with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact Nat.gcd_dvd_right _ _
    · exact Nat.gcd_dvd_left _ _
  have hU : U.CertifiesGcd a b := by
    refine ⟨⟨?_,by simp [U],by simp [U]⟩,⟨?_,?_,by simp [U]⟩,hg',fun π hπ => ?_⟩
    · simpa [SoundRems,U,g] using
        And.intro (Nat.gcd_pos_of_pos_left b ha).ne' (Nat.mod_eq_zero_of_dvd hd).symm
    · simpa [U] using And.intro hx' hg'
    · have hz : Reach U.rems a b 0 := .step (by simp [U]) hx' hg'
      simpa [U] using hz
    · have hz : π 0 = 0 := by simpa using hπ.2.1 (0,true) (by simp [U])
      have hd' : π g ∣ π x := Nat.dvd_of_mod_eq_zero (by
        simpa [hz] using (hπ.1 (x,g,0) (by simp [U])).2.symm)
      apply Nat.dvd_antisymm _ (hg'.dvd hπ.1 (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
      rcases hx with ⟨rfl,h⟩|⟨rfl,h⟩
      · exact Nat.dvd_gcd (by rw [h]) hd'
      · exact Nat.dvd_gcd hd' (by rw [h])
  exact Nat.sInf_le ⟨U,hU,rfl,by simp [U]⟩


lemma callsGcd_self (a : ℕ) : callsGcd a a = 0 := by
  apply Nat.eq_zero_of_le_zero
  let U : Cert := ⟨∅,∅,∅⟩
  have hu : U.CertifiesGcd a a :=
    ⟨by simp [Cert.Sound,U,SoundRems],by simp [Cert.Generated,U],
      by rw [Nat.gcd_self]; exact .left, by simp⟩
  exact Nat.sInf_le ⟨U,hu,rfl,rfl⟩

/-- With only one fact beyond generation, every new positive output
must be necessary for the gcd, even after a homomorphism. -/
lemma gcd_le_negative (ha : 0 < a) (hb : 0 < b) (hc : ¬ Nat.Coprime a b) :
    callsGcd a b ≤ callsCoprimeness a b := by
  by_cases hab : a = b
  · subst b; simp [callsGcd_self]
  have hn : {k | ∃ U : Cert, CertifiesCoprimeness U a b ∧ U.rems.card = k}.Nonempty := by
    obtain ⟨U,hU⟩ := exists_certifiesCoprimeness ha hb
    exact ⟨_,U,hU,rfl⟩
  obtain ⟨U,hU,hk⟩ := Nat.sInf_mem hn
  unfold callsCoprimeness
  rw [← hk]
  have hh := negative_interior_lt ha hb hab hc hU
  have hreach : Reach U.rems a b (Nat.gcd a b) :=
    hU.2.1.2.2 _ (negative_test_gcd ha hb hc hU)
  by_cases hbig : G a b + 2 ≤ U.rems.card
  · exact (callsGcd_le (b := b) ha).trans hbig
  by_cases hg : Nat.gcd a b = a ∨ Nat.gcd a b = b
  · exact (callsGcd_le_one ha hg).trans (by omega)
  have hi : (interior a b U.rems).card ≤ G a b := by omega
  let S := insert a (insert b (U.rems.image result))
  have hs (x) : x ∈ S ↔ Reach U.rems a b x := by
    constructor
    · intro h
      rcases mem_insert.mp h with rfl|h
      · exact .left
      rcases mem_insert.mp h with rfl|h
      · exact .right
      obtain ⟨f,hf,rfl⟩ := mem_image.mp h
      exact .step hf (hU.2.1.1 f hf).1 (hU.2.1.1 f hf).2
    · intro h
      cases h with
      | left => simp [S]
      | right => simp [S]
      | @step x y z h _ _ =>
        exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem result h))
  let V : Cert := ⟨U.rems,S.image (fun x => (x,decide (x=0))),∅⟩
  have hv : V.CertifiesGcd a b := by
    refine ⟨⟨hU.1.1,?_,by simp [V]⟩,⟨hU.2.1.1,?_,by simp [V]⟩,hreach,fun π hπ => ?_⟩
    · intro p hp
      obtain ⟨x,_,rfl⟩ := mem_image.mp hp
      simp
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      exact (hs _).mp hx
    · have hz (x) (hx : Reach U.rems a b x) : π x = 0 ↔ x = 0 := by
        simpa using hπ.2.1 (x,decide (x=0))
          (mem_image_of_mem (fun x => (x,decide (x=0))) ((hs x).mpr hx))
      have hpa := Nat.pos_of_ne_zero (mt (hz a .left).mp ha.ne')
      have hpb := Nat.pos_of_ne_zero (mt (hz b .right).mp hb.ne')
      have hpg := Nat.pos_of_ne_zero (mt (hz _ hreach).mp (Nat.gcd_pos_of_pos_left b ha).ne')
      have hboth := (uses_both hU.1.1 hπ.1 hreach (Nat.gcd_pos_of_pos_left b ha))
      have hp : π (Nat.gcd a b) ≤ π a ∧ π (Nat.gcd a b) ≤ π b := by tauto
      have hcore := core_bound ha hU.1.1 hπ.1 hreach
      have heq := eq_of_subset_of_card_le (filter_subset _ _) (hi.trans hcore)
      have hmin (x) (hx : Reach U.rems a b x) (hpos : 0 < x) : π (Nat.gcd a b) ≤ π x := by
        by_cases hxa : x = a
        · exact hxa.symm ▸ hp.1
        by_cases hxb : x = b
        · exact hxb.symm ▸ hp.2
        have hxi := (hs x).mpr hx
        simp only [S,mem_insert,hxa,hxb,false_or] at hxi
        have hmem : x ∈ interior a b U.rems := mem_filter.mpr ⟨hxi,hpos,hxa,hxb⟩
        rw [← heq] at hmem
        exact (mem_filter.mp hmem).2
      have hd := hreach.dvd hπ.1 (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      by_contra hne
      have hlt := lt_of_le_of_ne (Nat.le_of_dvd hpg hd) (Ne.symm hne)
      obtain ⟨ρ,hr,hcop⟩ := divide_respects hU.2.1 hπ.1 hpa hpb hz hU.1 (by
        intro p hp
        have hx := hU.2.1.2.2 p hp
        refine ⟨ne_one_of_reach hU.1 hc hx,fun h => ?_⟩
        have hpos : 0 < p.1 := Nat.pos_of_ne_zero (fun he =>
          (Nat.gcd_pos_of_pos_left (π b) hpa).ne' (h.symm.trans ((hz _ hx).mpr he)))
        exact hlt.not_ge ((hmin _ hx hpos).trans_eq h))
      exact hc ((hU.2.2 _ hr).mp hcop).2.2
  exact Nat.sInf_le ⟨V,hv,rfl,rfl⟩

lemma callsCoprimeness_zero (h : a = 0 ∨ b = 0) : callsCoprimeness a b = 0 := by
  have hu : CertifiesCoprimeness zeroCert a b := by
    have hr : Reach zeroCert.rems a b 0 := by
      rcases h with rfl|rfl
      · exact .left
      · exact .right
    refine ⟨(zeroCert_certifiesGcd_left b).1,⟨by simp [zeroCert],?_,by simp [zeroCert]⟩,
      fun π hπ => ?_⟩
    · simpa [zeroCert] using hr
    · have hz : π 0 = 0 := by simpa using hπ.2.1 (0,true) (by simp [zeroCert])
      rcases h with rfl|rfl <;> simp [BookCoprime,hz]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨zeroCert,hu,rfl⟩)

/-- Deciding coprimeness has exactly the same intrinsic remainder cost as
computing gcd when both can test for one. This includes the zero inputs. -/
theorem callsCoprimeness_eq_callsRemGcd (a b : ℕ) :
    callsCoprimeness a b = callsRemGcd a b := by
  by_cases hz : a = 0 ∨ b = 0
  · rw [callsCoprimeness_zero hz]
    apply (Nat.eq_zero_of_le_zero ((callsRemGcd_le_callsGcd a b).trans _)).symm
    rcases hz with rfl|rfl <;> simp [callsGcd_zero_left,callsGcd_zero_right]
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  by_cases hc : Nat.Coprime a b
  · rw [callsCoprimeness_eq_G ha hb hc,callsRemGcd_eq_G hc]
  · rw [callsRemGcd_eq_callsGcd hc]
    exact le_antisymm (callsCoprimeness_le_callsGcd ha hb) (gcd_le_negative ha hb hc)

theorem Book.callsCoprimeness_eq_callsRemGcd (a b : ℕ) :
    Book.callsCoprimeness a b = Book.callsRemGcd a b := by
  rw [Book.callsCoprimeness_eq, Book.callsRemGcd_eq, ShortGCD.callsCoprimeness_eq_callsRemGcd]

theorem callsGcd_gap (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    callsGcd a b = G a b + 1 ∨ callsGcd a b = G a b + 2 := by
  have hl := G_lt_callsGcd ha hb hab
  have hu := callsGcd_le (b := b) ha
  omega

end ShortGCD
