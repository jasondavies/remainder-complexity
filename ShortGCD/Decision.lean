module

public import ShortGCD.LowerBounds

@[expose] public section

/-! # Deciding coprimeness and generating the gcd

In a certificate for a negative instance, division by the gcd would preserve
all facts unless the certificate tests the gcd itself against one.
-/

namespace ShortGCD
open Finset

variable {a b : ℕ} {U : Cert}

/-- Normalize a homomorphism by the gcd of its two input images. -/
lemma divide_respects {π : ℕ → ℕ} (hg : U.Generated a b)
    (hr : ∀ f ∈ U.rems, π f.2.1 ≠ 0 ∧ π f.2.2 = π f.1 % π f.2.1)
    (hp : 0 < π a) (hq : 0 < π b)
    (hz : ∀ x, Reach U.rems a b x → (π x = 0 ↔ x = 0)) (hs : U.Sound)
    (hne : ∀ p ∈ U.eq1s, p.1 ≠ 1 ∧ π p.1 ≠ Nat.gcd (π a) (π b)) :
    ∃ ρ, U.Respects ρ ∧ BookCoprime (ρ a) (ρ b) := by
  let d := Nat.gcd (π a) (π b)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hp
  have ha := Nat.gcd_dvd_left (π a) (π b)
  have hb := Nat.gcd_dvd_right (π a) (π b)
  have div (x) (hx : Reach U.rems a b x) : d ∣ π x := hx.dvd hr ha hb
  refine ⟨fun x => π x / d, ⟨?_,?_,?_⟩,
    Nat.div_pos (Nat.le_of_dvd hp ha) hd, Nat.div_pos (Nat.le_of_dvd hq hb) hd,
    Nat.coprime_div_gcd_div_gcd hd⟩
  · intro f hf
    obtain ⟨hx,hy⟩ := hg.1 f hf
    obtain ⟨hy0,he⟩ := hr f hf
    refine ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hy0) (div _ hy)) hd).ne',?_⟩
    have he' : d*((π f.1/d)%(π f.2.1/d)) = π f.2.2 := by
      rw [← Nat.mul_mod_mul_left, Nat.mul_div_cancel' (div _ hx),
        Nat.mul_div_cancel' (div _ hy), he]
    dsimp only
    rw [← he',Nat.mul_div_cancel_left _ hd]
  · intro p h
    have hx := hg.2.1 p h
    rw [← hs.2.1 p h, ← hz _ hx]
    exact ⟨fun he => by simpa [he] using (Nat.mul_div_cancel' (div _ hx)).symm,
      fun he => by simp [he]⟩
  · intro p h
    rw [← hs.2.2 p h]
    obtain ⟨h1,h2⟩ := hne p h
    exact iff_of_false (fun he => h2 (by
      simpa [he,d] using (Nat.mul_div_cancel' (div _ (hg.2.2 p h))).symm)) h1

lemma ne_one_of_reach (h : U.Sound) (hc : ¬ Nat.Coprime a b)
    {x} (hx : Reach U.rems a b x) : x ≠ 1 := by
  intro he
  have hd : Nat.gcd a b ∣ x := hx.dvd (π := id) h.1 (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  rw [he] at hd
  exact hc (Nat.dvd_one.mp hd)

/-- Every certificate for noncoprimeness must explicitly record a failed
one-test at the gcd, even if the gcd is already an input. -/
theorem negative_test_gcd (ha : 0 < a) (hb : 0 < b) (hc : ¬ Nat.Coprime a b)
    (h : CertifiesCoprimeness U a b) : (Nat.gcd a b,false) ∈ U.eq1s := by
  by_contra hn
  obtain ⟨ρ,hr,hcop⟩ := divide_respects (π := id) h.2.1 h.1.1 ha hb (fun _ _ => Iff.rfl)
    h.1 (by
      intro p hp
      have hne := ne_one_of_reach h.1 hc (h.2.1.2.2 _ hp)
      exact ⟨hne,fun he => hn (by
        have hfalse : p.2 = false := Bool.eq_false_iff.mpr (mt (h.1.2.2 p hp).mpr hne)
        change p.1 = Nat.gcd a b at he
        rwa [← he, ← hfalse, Prod.mk.eta])⟩)
  exact hc ((h.2.2 _ hr).mp hcop).2.2

theorem G_le_callsCoprimeness (ha : 0 < a) (hb : 0 < b) : G a b ≤ callsCoprimeness a b := by
  by_cases hc : Nat.Coprime a b
  · exact (callsCoprimeness_eq_G ha hb hc).ge
  have hn : {k | ∃ U : Cert, CertifiesCoprimeness U a b ∧ U.rems.card = k}.Nonempty := by
    obtain ⟨U,hU⟩ := exists_certifiesCoprimeness ha hb
    exact ⟨_,U,hU,rfl⟩
  obtain ⟨U,hU,hk⟩ := Nat.sInf_mem hn
  unfold callsCoprimeness
  rw [← hk]
  exact G_le (generates_of_reach hU.1.1
    (hU.2.1.2.2 _ (negative_test_gcd ha hb hc hU)))

theorem callsRemGcd_eq_G (hc : Nat.Coprime a b) : callsRemGcd a b = G a b := by
  apply le_antisymm _ (G_le_callsRemGcd a b)
  obtain ⟨U,⟨hs,hg,hr⟩,hk⟩ := coprime_certificate_bound hc
  have hu : U.CertifiesCoprime a b := ⟨hs,hg,hr⟩
  let V : Cert := { U with eq1s := {(1,true)} }
  have h1 := Cert.reach_one hu
  have hV : V.CertifiesGcd a b := by
    refine ⟨⟨hs.1,hs.2.1,by simp [V]⟩,⟨hg.1,hg.2.1,by simpa [V] using h1⟩,
      by rw [hc.gcd_eq_one]; exact h1,fun π hπ => ?_⟩
    have hd := h1.dvd hπ.1 (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have he : π 1 = 1 := by simpa using hπ.2.2 (1,true) (by simp [V])
    rw [he] at hd
    rw [hc.gcd_eq_one,he,Nat.dvd_one.mp hd]
  exact (Nat.sInf_le (show V.rems.card ∈ {k | ∃ R : Cert, R.CertifiesGcd a b ∧ R.rems.card = k}
    from ⟨V,hV,rfl⟩)).trans hk

/-- On a negative input, every reachable one-test fails. Doubling any
map respecting the other facts makes it preserve all these failures. -/
theorem callsRemGcd_eq_callsGcd (hc : ¬ Nat.Coprime a b) :
    callsRemGcd a b = callsGcd a b := by
  apply le_antisymm (callsRemGcd_le_callsGcd a b)
  obtain ⟨U,⟨hs,hg,hr,hu⟩,hk⟩ := Nat.sInf_mem (callsRemGcd_set_nonempty' a b)
  let V : Cert := { U with eq1s := ∅ }
  have hv : V.CertifiesGcd a b := by
    refine ⟨⟨hs.1,hs.2.1,by simp [V]⟩,⟨hg.1,hg.2.1,by simp [V]⟩,hr,fun π hπ => ?_⟩
    have hd : U.Respects (fun x => 2*π x) := by
      refine ⟨fun f hf => ?_, fun p hp => ?_, fun p hp => ?_⟩
      · obtain ⟨hy,he⟩ := hπ.1 f hf
        dsimp only
        exact ⟨by positivity,by rw [he,Nat.mul_mod_mul_left]⟩
      · simpa using (hπ.2.1 p hp)
      · exact iff_of_false (by dsimp only; omega)
          (mt (hs.2.2 _ hp).mpr (ne_one_of_reach hs hc (hg.2.2 _ hp)))
    have h := hu _ hd
    rw [Nat.gcd_mul_left] at h
    omega
  unfold callsGcd callsRemGcd
  rw [← hk]
  exact Nat.sInf_le ⟨V,hv,rfl,rfl⟩

theorem callsCoprimeness_le_callsGcd (ha : 0 < a) (hb : 0 < b) :
    callsCoprimeness a b ≤ callsGcd a b := by
  by_cases hc : Nat.Coprime a b
  · rw [callsCoprimeness_eq_G ha hb hc]
    exact G_le_callsGcd a b
  obtain ⟨U,hU,h1,hk⟩ := Nat.sInf_mem (callsGcd_set_nonempty a b)
  let V : Cert := { U with eq1s := {(Nat.gcd a b,false)} }
  have hv : CertifiesCoprimeness V a b := by
    refine ⟨⟨hU.1.1,hU.1.2.1,?_⟩,⟨hU.2.1.1,hU.2.1.2.1,?_⟩,fun π hπ => ?_⟩
    · simpa [V, Nat.Coprime] using hc
    · simpa [V] using hU.2.2.1
    · have hr : U.Respects π := ⟨hπ.1,hπ.2.1,by simp [h1]⟩
      have he : π (Nat.gcd a b) ≠ 1 := by simpa using hπ.2.2 (Nat.gcd a b,false) (by simp [V])
      exact iff_of_false (fun h => he ((hU.2.2.2 _ hr).trans h.2.2.gcd_eq_one))
        (fun h => hc h.2.2)
  unfold callsGcd callsCoprimeness
  rw [← hk]
  exact Nat.sInf_le ⟨V,hv,rfl⟩

end ShortGCD
