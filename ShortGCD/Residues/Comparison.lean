module

public import ShortGCD.Residues.AllPairs

@[expose] public section

/-! # Free comparisons and one-tests

A coprimeness certificate on a negative instance verifies the gcd
under every increasing relabeling. The same remains true when
the decision procedure can compare all its values for free.
-/

namespace ShortGCD.Residues

variable {F : Finset RemFact} {a b x y : ℕ} {π : ℕ → ℕ} {U : Cert}

def Ordered (F : Finset RemFact) (a b : ℕ) (π : ℕ → ℕ) :=
  π 0 = 0 ∧ StrictMonoOn π {x | x = 0 ∨ Reach F a b x} ∧
  (∀ x, Reach F a b x → (π x = 1 ↔ x = 1)) ∧
  ∀ f ∈ F, π f.2.1 ≠ 0 ∧ π f.2.2 = π f.1 % π f.2.1

structure Decides (F : Finset RemFact) (a b : ℕ) : Prop where
  sound : SoundRems F
  gen : ∀ f ∈ F, Reach F a b f.1 ∧ Reach F a b f.2.1
  verify : ∀ π, Ordered F a b π → (BookCoprime (π a) (π b) ↔ BookCoprime a b)

lemma Ordered.respects (ho : Ordered U.rems a b π) (hs : U.Sound) (hg : U.Generated a b) :
    U.Respects π := by
  obtain ⟨h0,hi,h1,hr⟩ := ho
  refine ⟨hr,fun p e => ?_,fun p e => (h1 _ (hg.2.2 p e)).trans (hs.2.2 p e)⟩
  rw [← hs.2.1 p e]
  exact ⟨fun he => hi.injOn (.inr (hg.2.1 _ e)) (.inl rfl) (he.trans h0.symm),
    fun he => by rw [he,h0]⟩

lemma of_decision (h : CertifiesCoprimeness U a b) : Decides U.rems a b :=
  ⟨h.1.1,h.2.1.1,fun _ hr => h.2.2 _ (hr.respects h.1 h.2.1)⟩

lemma Decides.positive (h : Decides F a b) (ha : 0 < a) (hb : 0 < b)
    (hc : Nat.Coprime a b) : Reach F a b 1 := by
  by_contra hn
  have ho : Ordered F a b (fun x => 2*x) := by
    refine ⟨rfl,fun _ _ _ _ he => by dsimp; omega,fun x hr => ?_,?_⟩
    · exact iff_of_false (by dsimp; omega) (fun e => hn (e ▸ hr))
    · intro f e
      obtain ⟨hp,he⟩ := h.sound _ e
      exact ⟨mul_ne_zero (by decide) hp,by rw [he,Nat.mul_mod_mul_left]⟩
  have h2 := ((h.verify _ ho).mpr ⟨ha,hb,hc⟩).2.2.gcd_eq_one
  rw [Nat.gcd_mul_left] at h2
  omega

lemma at_most (hs : SoundRems F) (hab : b < a) (h : x = 0 ∨ Reach F a b x) : x ≤ a :=
  h.elim (fun e => by omega) (bound hs hab.le)

lemma divides (hs : SoundRems F) (hx : Reach F a b x) : Nat.gcd a b ∣ x :=
  hx.dvd (π:=id) hs (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

/-- Divide an increasing relabeling by the common divisor of the
new inputs. A successful rejection of coprimeness forces some
reachable value to have that exact image. -/
lemma Decides.witness (h : Decides F a b) (hab : b < a) (hb : 0 < b) (hc : ¬ Nat.Coprime a b)
    (hz : π 0 = 0) (hi : StrictMonoOn π (Set.Iic a))
    (hr : ∀ f ∈ F, π f.2.1 ≠ 0 ∧ π f.2.2 = π f.1 % π f.2.1) :
    ∃ x, Reach F a b x ∧ π x = Nat.gcd (π a) (π b) := by
  by_contra! hn
  let d := Nat.gcd (π a) (π b)
  have hp : 0 < π a := hz ▸ hi (Nat.zero_le _) (show a ≤ a from le_rfl) (hb.trans hab)
  have hq : 0 < π b := hz ▸ hi (Nat.zero_le _) hab.le hb
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hp
  have ha := Nat.gcd_dvd_left (π a) (π b)
  have hb' := Nat.gcd_dvd_right (π a) (π b)
  have div {x} (hx : Reach F a b x) : d ∣ π x := hx.dvd hr ha hb'
  have div' {x} (hx : x = 0 ∨ Reach F a b x) : d*(π x/d) = π x := by
    rcases hx with rfl|hx
    · simp [hz]
    · exact Nat.mul_div_cancel' (div hx)
  have ho : Ordered F a b (fun x => π x/d) := by
    refine ⟨by simp [hz],?_,?_,?_⟩
    · intro i hix j hjx hij
      apply lt_of_mul_lt_mul_left' (a:=d)
      rw [div' hix,div' hjx]
      exact hi (at_most h.sound hab hix) (at_most h.sound hab hjx) hij
    · intro x hx
      have hx1 : x ≠ 1 := fun e => hc (Nat.dvd_one.mp (e ▸ divides h.sound hx))
      exact iff_of_false (fun e => hn x hx (by
        simpa [e] using (div' (.inr hx)).symm)) hx1
    · intro f e
      obtain ⟨hx,hy⟩ := h.gen f e
      obtain ⟨hv,he⟩ := hr f e
      refine ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) (div hy)) hd).ne',?_⟩
      apply Nat.eq_of_mul_eq_mul_left hd
      rw [div' (.inr (Reach.step e hx hy)),← Nat.mul_mod_mul_left,
        div' (.inr hx),div' (.inr hy),he]
  have ht := (h.verify _ ho).mp ⟨Nat.div_pos (Nat.le_of_dvd hp ha) hd,
    Nat.div_pos (Nat.le_of_dvd hq hb') hd,Nat.coprime_div_gcd_div_gcd hd⟩
  exact hc ht.2.2


theorem Decides.negative (h : Decides F a b) (hab : b < a) (hb : 0 < b)
    (hc : ¬ Nat.Coprime a b) : Checks F a b := by
  obtain ⟨_,hr,he⟩ := h.witness hab hb hc (π:=id) rfl (strictMono_id.strictMonoOn _) h.sound
  simp only [id_eq] at he
  rw [he] at hr
  refine ⟨h.sound,h.gen,hr,fun π hz hi hf => ?_⟩
  obtain ⟨x,hx,he⟩ := h.witness hab hb hc hz hi hf
  have hp : 0 < π b := hz ▸ hi (Nat.zero_le _) hab.le hb
  have hq := Nat.gcd_pos_of_pos_right (π a) hp
  have hxp : 0 < x := Nat.pos_of_ne_zero (fun h => by rw [h,hz] at he; omega)
  have hg : 0 < π (Nat.gcd a b) := hz ▸ hi (Nat.zero_le _) (bound h.sound hab.le hr)
    (Nat.gcd_pos_of_pos_right _ hb)
  apply le_antisymm
  · rw [← he]
    exact hi.monotoneOn (bound h.sound hab.le hr) (bound h.sound hab.le hx)
      (Nat.le_of_dvd hxp (divides h.sound hx))
  · exact Nat.le_of_dvd hg (hr.dvd hf (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))

structure ChecksOne (F : Finset RemFact) (a b : ℕ) : Prop where
  sound : SoundRems F
  gen : ∀ f ∈ F, Reach F a b f.1 ∧ Reach F a b f.2.1
  reach : Reach F a b (Nat.gcd a b)
  verify : ∀ π, Ordered F a b π → π (Nat.gcd a b) = Nat.gcd (π a) (π b)

lemma ChecksOne.decides (h : ChecksOne F a b) (ha : 0 < a) (hb : 0 < b) :
    Decides F a b := by
  refine ⟨h.sound,h.gen,fun π hp => ?_⟩
  have h₁ : 0 < π a := hp.1 ▸ hp.2.1 (.inl rfl) (.inr .left) ha
  have h₂ : 0 < π b := hp.1 ▸ hp.2.1 (.inl rfl) (.inr .right) hb
  simp only [BookCoprime,ha,hb,h₁,h₂,true_and,Nat.coprime_iff_gcd_eq_one,← h.verify π hp]
  exact hp.2.2.1 _ h.reach

theorem Decides.lower (h : Decides F a b) (hab : b < a) (hb : 0 < b) :
    Book.callsRemGcd a b ≤ F.card := by
  rw [(Book.all_pairs a b).2.1]
  split
  next hc =>
    apply G_le
    rw [hc.gcd_eq_one]
    exact generates_of_reach h.sound (h.positive (hb.trans hab) hb hc)
  next hc => exact (h.negative hab hb hc).lower hab hb

theorem comparisons_one (hab : b < a) (hb : 0 < b) (n : ℕ) :
    ((∃ F, Decides F a b ∧ F.card ≤ n) ↔ Book.callsCoprimeness a b ≤ n) ∧
    ((∃ F, ChecksOne F a b ∧ F.card ≤ n) ↔ Book.callsRemGcd a b ≤ n) := by
  have ha := hb.trans hab
  rw [Book.callsCoprimeness_eq_callsRemGcd]
  have aux : Book.callsRemGcd a b ≤ n → ∃ F, ChecksOne F a b ∧ F.card ≤ n := by
    intro hn
    obtain ⟨U,h,hk⟩ := Nat.sInf_mem (callsRemGcd_set_nonempty' a b)
    rw [Book.callsRemGcd_eq] at hn
    exact ⟨U.rems,⟨h.1.1,h.2.1.1,h.2.2.1,fun π hp =>
      h.2.2.2 π (hp.respects h.1 h.2.1)⟩,(show U.rems.card = callsRemGcd a b from hk).trans_le hn⟩
  refine ⟨⟨fun ⟨_,h,hc⟩ => (h.lower hab hb).trans hc,?_⟩,
    ⟨fun ⟨_,h,hc⟩ => ((h.decides ha hb).lower hab hb).trans hc,aux⟩⟩
  intro hn
  obtain ⟨F,h,hc⟩ := aux hn
  exact ⟨F,h.decides ha hb,hc⟩

end ShortGCD.Residues
