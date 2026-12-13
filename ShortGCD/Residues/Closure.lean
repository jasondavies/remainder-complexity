module

public import ShortGCD.Residues.Realize
public import ShortGCD.ExactCertificates

@[expose] public section

/-! # The divisibility rule is complete with one exact divisor

Mark zero and the gcd. At a marked divisor, the dividend is marked
if and only if the remainder is. In any certificate with one strict
exact divisor this rule must force both inputs to be marked. Its
converse holds whenever the value zero is tested.
-/

namespace ShortGCD.Residues

variable {F : Finset RemFact} {a b x y N : ℕ} {c π : ℕ → ℕ} {U : Cert}

/-- Propagate divisibility at each marked divisor. -/
def Closed (F : Finset RemFact) (S : Set ℕ) : Prop :=
  ∀ x v z, (x,v,z) ∈ F → v ∈ S → (x ∈ S ↔ z ∈ S)

def Forces (F : Finset RemFact) (a b : ℕ) : Prop :=
  ∀ S : Set ℕ, 0 ∈ S → Nat.gcd a b ∈ S → Closed F S → a ∈ S ∧ b ∈ S

lemma bound (hs : SoundRems F) (hab : b ≤ a) (hr : Reach F a b x) : x ≤ a := by
  induction hr with
  | left => exact le_rfl
  | right => exact hab
  | step hf _ _ ih _ => exact ((hs _ hf).2.trans_le (Nat.mod_le _ _)).trans ih

/-- Give the verifier the entire order on all observed values and
zero, for free. It suffices to consider relabelings that are strictly
increasing on the whole interval through the larger input. -/
structure Checks (F : Finset RemFact) (a b : ℕ) : Prop where
  sound : SoundRems F
  gen : ∀ f ∈ F, Reach F a b f.1 ∧ Reach F a b f.2.1
  reach : Reach F a b (Nat.gcd a b)
  verify : ∀ π : ℕ → ℕ, π 0 = 0 → StrictMonoOn π (Set.Iic a) →
    (∀ f ∈ F, π f.2.1 ≠ 0 ∧ π f.2.2 = π f.1 % π f.2.1) →
    π (Nat.gcd a b) = Nat.gcd (π a) (π b)

lemma Checks.eq_of_realizes (h : Checks F a b) (hn : a ≤ N) (hr : Realizes F y N c π) :
    π (Nat.gcd a b) = Nat.gcd (π a) (π b) :=
  h.verify π hr.zero (fun _ _ _ hj d => hr.inc d (le_trans hj hn)) hr.rem

lemma respects (hs : U.Sound) (hg : U.Generated a b) (h1 : U.eq1s = ∅)
    (hab : b ≤ a) (hz : π 0 = 0) (hi : StrictMonoOn π (Set.Iic a))
    (hr : ∀ f ∈ U.rems, π f.2.1 ≠ 0 ∧ π f.2.2 = π f.1 % π f.2.1) : U.Respects π := by
  refine ⟨hr,?_,by simp [h1]⟩
  intro p hp
  rw [← hs.2.1 _ hp]
  exact ⟨fun he => hi.injOn (bound hs.1 hab (hg.2.1 p hp)) (Nat.zero_le _) (he.trans hz.symm),
    fun he => by rw [he,hz]⟩

lemma of_cert (hu : U.CertifiesGcd a b) (h1 : U.eq1s = ∅) (hab : b ≤ a) :
    Checks U.rems a b :=
  ⟨hu.1.1,hu.2.1.1,hu.2.2.1,fun π hz hi hr =>
    hu.2.2.2 π (respects hu.1 hu.2.1 h1 hab hz hi hr)⟩

lemma normal (hs : SoundRems F) (hy : 0 < y) :
    Coloring F y (fun x => x%y) := by
  refine ⟨fun x h => Nat.mod_eq_of_lt h,Nat.mod_self _,fun x => (Nat.mod_lt _ hy).le,?_⟩
  intro x v z hf _ hd
  have he : z = x%v := (hs _ hf).2
  rw [he,Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hd)]

/-- A single strict exact divisor in a certificate has to be the gcd.
In particular, at least one strict exact division is required. -/
theorem anchor_eq (hu : Checks F a b)
    (hab : b < a) (hb : 0 < b) (ha : Anchor F y) (hy : 0 < y) :
    Nat.gcd a b = y := by
  have hg := Nat.gcd_pos_of_pos_right a hb
  have hlt := (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)).trans_lt hab
  have hn := le_max_left a y
  obtain ⟨π,h⟩ := realize hu.sound ha hy (normal hu.sound hy) (le_max_right a y)
    (fun f hf => ⟨(bound hu.sound hab.le (hu.gen f hf).1).trans hn,
      (bound hu.sound hab.le (hu.gen f hf).2).trans hn⟩)
  by_contra hne
  apply h.isolated _ _ hg (hlt.le.trans hn) (hb.trans hab) hn hlt.ne hne
  rw [hu.eq_of_realizes hn h]
  exact Nat.gcd_dvd_left _ _

theorem has_exact (hu : Checks F a b)
    (hab : b < a) (hb : 0 < b) : ∃ x v, (x,v,0) ∈ F ∧ v < x := by
  by_contra! h
  have ha : Anchor F a := fun x v e d => (d.not_ge (h x v e)).elim
  have := anchor_eq hu hab hb ha (hb.trans hab)
  have := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
  omega

/-- For a single strict exact divisor, the elementary propagation
rule is necessary, even if the certificate has redundant facts. -/
theorem forces (hu : Checks F a b)
    (hab : b < a) (hb : 0 < b) (ha : Anchor F (Nat.gcd a b)) :
    Forces F a b := by
  classical
  intro S h0 hS hc
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hb
  let C (x : ℕ) := if x < g then x else if x ∈ S then 0 else g
  have he {i} (hr : Reach F a b i) : C i = if i ∈ S then 0 else g := by
    have d : g ∣ i := hr.dvd (π := id) hu.sound (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    by_cases hi : i = 0
    · simp [C,hi,h0]
    · simp [C,not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) d)]
  have hz {i} (hr : Reach F a b i) : C i = 0 ↔ i ∈ S := by
    rw [he hr]
    by_cases hi : i ∈ S <;> simp [hi,hg.ne']
  have H : Coloring F g C := by
    refine ⟨fun i hi => by simp [C,hi],(hz hu.reach).mpr hS,?_,?_⟩
    · intro i
      unfold C
      split_ifs <;> omega
    · intro x v z hf _ hv
      obtain ⟨hx,hy⟩ := hu.gen _ hf
      rw [he hx,he (.step hf hx hy)]
      simp only [hc x v z hf ((hz hy).mp hv)]
  have hl : g ≤ a := (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)).trans hab.le
  obtain ⟨π,h⟩ := realize hu.sound ha hg H hl
    (fun f hf => ⟨bound hu.sound hab.le (hu.gen f hf).1,
      bound hu.sound hab.le (hu.gen f hf).2⟩)
  have hπ := hu.eq_of_realizes le_rfl h
  rw [← hz .left,← hz .right,← h.dvd a le_rfl,← h.dvd b hab.le]
  rw [hπ]
  exact ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩

/-- Sufficiency does not require any restriction on exact divisions. -/
theorem certifies (hs : U.Sound) (hg : U.Generated a b) (hr : Reach U.rems a b (Nat.gcd a b))
    (ht : (0,true) ∈ U.eq0s) (hf : Forces U.rems a b) : U.CertifiesGcd a b := by
  refine ⟨hs,hg,hr,fun π hπ => ?_⟩
  let d := π (Nat.gcd a b)
  have h0 : π 0 = 0 := (hπ.2.1 _ ht).mpr rfl
  have hc : Closed U.rems {i | d ∣ π i} := by
    intro i j z e hj
    change d ∣ π i ↔ d ∣ π z
    have he : π z = π i % π j := (hπ.1 _ e).2
    rw [he,Nat.dvd_mod_iff (show d ∣ π j from hj)]
  obtain ⟨ha,hb⟩ := hf _ (show d ∣ π 0 by rw [h0]; exact dvd_zero _) (dvd_refl d) hc
  exact Nat.dvd_antisymm (Nat.dvd_gcd ha hb)
    (hr.dvd hπ.1 (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

theorem certifies_iff (hs : U.Sound) (hg : U.Generated a b) (hr : Reach U.rems a b (Nat.gcd a b))
    (ht : (0,true) ∈ U.eq0s) (h1 : U.eq1s = ∅) (hab : b < a) (hb : 0 < b)
    (ha : Anchor U.rems y) (hy : 0 < y) :
    U.CertifiesGcd a b ↔ Forces U.rems a b := by
  refine ⟨fun hu => ?_,certifies hs hg hr ht⟩
  have h' := of_cert hu h1 hab.le
  have h := anchor_eq h' hab hb ha hy
  exact forces h' hab hb (h.symm ▸ ha)

end ShortGCD.Residues
