module

public import ShortGCD.Decision

@[expose] public section

/-! # Perturbing diagrams whose results are all new

For distinct positive inputs and a diagram with distinct positive outputs
other than the inputs, vary the scaled second input by one. All originally
strict remainder inequalities persist, and the new inputs are coprime.
-/

namespace ShortGCD
open Filter Finset
namespace Diagram

variable {a b : ℕ} {F : Finset RemFact}

def result (f : RemFact) := f.2.2

def interior (a b : ℕ) (F : Finset RemFact) :=
  (F.image result).filter fun x => 0 < x ∧ x ≠ a ∧ x ≠ b

lemma interior_card (a b : ℕ) (F : Finset RemFact) : (interior a b F).card ≤ F.card :=
  (card_filter_le _ _).trans card_image_le

lemma fresh (he : (interior a b F).card = F.card) :
    (∀ f ∈ F, 0 < f.2.2 ∧ f.2.2 ≠ a ∧ f.2.2 ≠ b) ∧ Set.InjOn result F := by
  have h : (F.image result).card = F.card :=
    le_antisymm card_image_le (he.ge.trans (card_filter_le _ _))
  have h' : interior a b F = F.image result :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  exact ⟨fun f hf => (mem_filter.mp
    (show result f ∈ interior a b F by rw [h']; exact mem_image_of_mem _ hf)).2,
    card_image_iff.mp h⟩

lemma slopes (hab : a ≠ b) (hs : SoundRems F)
    (hf : ∀ f ∈ F, 0 < f.2.2 ∧ f.2.2 ≠ a ∧ f.2.2 ≠ b)
    (hi : Set.InjOn result F) :
    ∃ d : ℕ → ℤ, d a = 0 ∧ d b = 1 ∧
      ∀ f ∈ F, d f.2.2 = d f.1 - (↑(f.1/f.2.1 : ℕ) : ℤ) * d f.2.1 := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : F.Nonempty
    · obtain ⟨f,hfF,hmin⟩ := exists_min_image F result h
      obtain ⟨d,ha,hb,hd⟩ := ih (F.erase f) (erase_ssubset hfF)
        (fun z hz => hs z (mem_of_mem_erase hz)) (fun z hz => hf z (mem_of_mem_erase hz))
        (hi.mono (by exact_mod_cast erase_subset f F))
      obtain ⟨_,hfa,hfb⟩ := hf f hfF
      let e := Function.update d f.2.2 (d f.1 - (↑(f.1/f.2.1 : ℕ) : ℤ) * d f.2.1)
      refine ⟨e,by simpa [e,hfa.symm] using ha,by simpa [e,hfb.symm] using hb,?_⟩
      intro z hz
      obtain ⟨hy,hr⟩ := hs z hz
      have hm : f.2.2 ≤ z.2.2 := hmin z hz
      have hzy : z.2.1 ≠ f.2.2 := by
        have := Nat.mod_lt z.1 (Nat.pos_of_ne_zero hy)
        omega
      by_cases hlt : z.1 < z.2.1
      · simp [hr,Nat.mod_eq_of_lt hlt,Nat.div_eq_of_lt hlt]
      have hzx : z.1 ≠ f.2.2 := by
        have := Nat.mod_lt z.1 (Nat.pos_of_ne_zero hy)
        omega
      by_cases hzf : z = f
      · subst z; simp [e,hzy,hzx]
      have hn : z.2.2 ≠ f.2.2 := fun hh => hzf (hi hz hfF hh)
      simpa [e,hn,hzy,hzx] using hd z (mem_erase.mpr ⟨hzf,hz⟩)
    · exact ⟨fun x => if x = b then 1 else 0, by simp [hab], by simp,
        fun f hf => (h ⟨f,hf⟩).elim⟩

def shift (a : ℕ) (d : ℕ → ℤ) (n x : ℕ) : ℕ :=
  ((n:ℤ)*a*x + d x).toNat

lemma eventually_shift (ha : 0 < a) (d : ℕ → ℤ) {x : ℕ} (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, 1 < shift a d n x ∧ (shift a d n x : ℤ) = (n:ℤ)*a*x + d x := by
  filter_upwards [eventually_ge_atTop (2 - d x).toNat] with n hn
  have h : (n:ℤ) ≤ (n:ℤ)*a*x := by
    exact_mod_cast (show n ≤ n*a*x from
      (Nat.le_mul_of_pos_right n ha).trans (Nat.le_mul_of_pos_right _ hx))
  unfold shift
  omega

lemma eventually_rem (ha : 0 < a) {d : ℕ → ℤ} {x y z : ℕ}
    (hy : y ≠ 0) (hz : 0 < z) (hr : z = x%y)
    (hd : d z = d x - (↑(x/y : ℕ) : ℤ) * d y) :
    ∀ᶠ n : ℕ in atTop, shift a d n y ≠ 0 ∧
      shift a d n z = shift a d n x % shift a d n y := by
  have hzy : z < y := hr ▸ Nat.mod_lt x (by omega)
  have hx : 0 < x := hz.trans_le (hr.trans_le (Nat.mod_le _ _))
  filter_upwards [eventually_shift ha d hx, eventually_shift ha d (Nat.pos_of_ne_zero hy),
    eventually_shift ha d hz, eventually_ge_atTop (1+d z-d y).toNat] with n h1 h2 h3 hn
  have h : (n:ℤ) ≤ (n:ℤ)*a*y-(n:ℤ)*a*z := by
    have ht : n ≤ n*a*(y-z) :=
      (Nat.le_mul_of_pos_right n ha).trans (Nat.le_mul_of_pos_right _ (by omega))
    rw [Nat.mul_sub] at ht
    rw [le_sub_iff_add_le]
    exact_mod_cast (show n+n*a*z ≤ n*a*y by
      have hh : n*a*z ≤ n*a*y := Nat.mul_le_mul_left _ hzy.le
      omega)
  have hlt : shift a d n z < shift a d n y := by omega
  have he : shift a d n z + shift a d n y * (x/y) = shift a d n x := by
    have hdiv : (z:ℤ)+y*↑(x/y : ℕ) = x := by exact_mod_cast hr.symm ▸ Nat.mod_add_div x y
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add,Nat.cast_mul,h3.2,h2.2,h1.2,hd]
    linear_combination (n:ℤ)*a*hdiv
  exact ⟨by omega,by rw [← he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]⟩


/-- A diagram with only fresh outputs admits a coprime realization with
all its reachable values strictly above one. -/
theorem perturb (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hs : SoundRems F)
    (he : (interior a b F).card = F.card) :
    ∃ π : ℕ → ℕ, (∀ f ∈ F, π f.2.1 ≠ 0 ∧ π f.2.2 = π f.1 % π f.2.1) ∧
      Nat.Coprime (π a) (π b) ∧ ∀ x, Reach F a b x → 0 < x ∧ 1 < π x := by
  obtain ⟨hf,hi⟩ := fresh he
  obtain ⟨d,hda,hdb,hd⟩ := slopes hab hs hf hi
  have hr : ∀ᶠ n : ℕ in atTop, ∀ f ∈ F,
      (shift a d n f.2.1 ≠ 0 ∧ shift a d n f.2.2 = shift a d n f.1 % shift a d n f.2.1)
      ∧ 1 < shift a d n f.2.2 := by
    apply (eventually_all_finset F).mpr
    intro f h
    have hpos := (hf _ h).1
    exact (eventually_rem ha (hs _ h).1 hpos (hs _ h).2 (hd _ h)).and
      ((eventually_shift ha d hpos).mono (fun _ h => h.1))
  obtain ⟨n,h1,h2,h3⟩ := (hr.and ((eventually_shift ha d ha).and (eventually_shift ha d hb))).exists
  refine ⟨shift a d n,fun f h => (h1 f h).1,?_,?_⟩
  · have ea : shift a d n a = n*a*a := by
      apply Int.ofNat_inj.mp; simp [h2.2,hda]
    have eb : shift a d n b = n*a*b+1 := by
      apply Int.ofNat_inj.mp; simp [h3.2,hdb]
    rw [ea,eb]
    have hc : Nat.Coprime (n*a) (n*a*b+1) := by simp [Nat.coprime_mul_left_add_right]
    exact hc.mul_left (hc.of_dvd_left (dvd_mul_left _ _))
  · intro x hx
    cases hx with
    | left => exact ⟨ha,h2.1⟩
    | right => exact ⟨hb,h3.1⟩
    | step h _ _ => exact ⟨(hf _ h).1,(h1 _ h).2⟩

lemma negative_interior_lt {U : Cert} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hc : ¬ Nat.Coprime a b) (hu : CertifiesCoprimeness U a b) :
    (interior a b U.rems).card < U.rems.card := by
  refine lt_of_le_of_ne (interior_card _ _ _) ?_
  intro he
  obtain ⟨π,hr,hc',hp⟩ := perturb ha hb hab hu.1.1 he
  have hπ : U.Respects π := by
    refine ⟨hr,fun p h => ?_, fun p h => ?_⟩
    · rw [← hu.1.2.1 _ h]
      obtain ⟨_,_⟩ := hp _ (hu.2.1.2.1 _ h)
      omega
    · rw [← hu.1.2.2 _ h]
      have ht := hu.2.1.2.2 _ h
      have := (hp _ ht).2
      exact iff_of_false (by omega) (ne_one_of_reach hu.1 hc ht)
  exact hc ((hu.2.2 _ hπ).mp ⟨by have := hp a .left; omega, by have := hp b .right; omega,hc'⟩).2.2

lemma gcd_interior_lt {U : Cert} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hu : U.CertifiesGcd a b) (h1 : U.eq1s = ∅) :
    (interior a b U.rems).card < U.rems.card := by
  refine lt_of_le_of_ne (interior_card _ _ _) ?_
  intro he
  obtain ⟨π,hr,hc,hp⟩ := perturb ha hb hab hu.1.1 he
  have hπ : U.Respects π := by
    refine ⟨hr,fun p h => ?_, by simp [h1]⟩
    rw [← hu.1.2.1 _ h]
    obtain ⟨_,_⟩ := hp _ (hu.2.1.2.1 _ h)
    omega
  have ht := (hp _ hu.2.2.1).2
  rw [hu.2.2.2 π hπ,hc.gcd_eq_one] at ht
  omega

end Diagram
end ShortGCD
