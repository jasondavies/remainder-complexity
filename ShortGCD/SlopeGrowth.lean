module

public import ShortGCD.SlopeRows

@[expose] public section

/-! # Relative-slope control in the original order of calls -/

namespace ShortGCD.Slope

open Real Finset
noncomputable section

variable {t A p l u Z K P H : ℝ} {n k : ℕ} {S : Finset Row} {x y : Row} {q : ℕ}

lemma big_exp (hA : 2 ≤ A) : 2 ≤ exp A := by linarith [add_one_le_exp A]

lemma exp_four (hA : 2 ≤ A) : 4 * exp A ≤ exp (4*A) := by
  have h : 4 ≤ exp (3*A) := by linarith [add_one_le_exp (3*A)]
  rw [show 4*A = 3*A+A by ring, exp_add]
  gcongr

lemma step_bound (hA : 2 ≤ A) {U L R z : ℝ} (h : L ≤ U) (hz : 0 < z)
    (hR : 1 ≤ exp L * R) (he : R ≤ 2 * exp A * z) :
    1 ≤ exp (U+2*A) * z := by
  have hp : 0 < R := pos_of_mul_pos_right (by linarith : 0 < exp L * R) (exp_pos L).le
  rw [exp_add, two_mul, exp_add, mul_assoc]
  replace he := he.trans (show 2 * exp A * z ≤ exp A * exp A * z by
    gcongr; exact big_exp hA)
  exact hR.trans (by gcongr)

lemma room_for_call (cap : Cap t P S) (fl : Floor t H S)
    (hp : 0 ≤ P) (hZ : 2*P*H ≤ Z)
    (hx : x ∈ S) (hy : y ∈ S) (c : Call t x y q) :
    D (out x y q) ≤ Z * val t y := by
  calc D (out x y q) ≤ 2*P := c.slope hp (cap _ hx) (cap _ hy)
       _ ≤ 2*P*(H*val t y) := le_mul_of_one_le_right (by positivity) (fl _ hy)
       _ ≤ Z * val t y := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hZ c.divisor.le

/-- If one operand dominates all older relative slopes, the signed
subtraction cannot cancel more than half its contribution. -/
lemma hot (c : Call t x y q) (hp : 0 ≤ P) (hH : 4*P ≤ H)
    (h : (D x = H * val t x ∧ D y ≤ P * val t y) ∨
         (D y = H * val t y ∧ D x ≤ P * val t x)) :
    H * val t y ≤ 2 * D (out x y q) := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast c.quot
  have hv := c.divisor
  have he := val_out t x y q
  have hlo : q * val t y ≤ val t x := by linarith [c.pos]
  have hhi : val t x ≤ 2 * (q * val t y) := by nlinarith [c.lt]
  have h₁ : D x ≤ D (out x y q) + q*D y := by
    have e := abs_add_le ((x.2:ℝ)-q*y.2) ((q:ℝ)*y.2)
    simpa [D, out, abs_mul] using e
  have h₂ : (q:ℝ)*D y ≤ D (out x y q) + D x := by
    have e := abs_sub ((x.2:ℝ)-q*y.2) (x.2:ℝ)
    rw [show (x.2:ℝ)-q*y.2-x.2 = -(q*y.2:ℝ) by ring, abs_neg] at e
    simpa [D, out, abs_mul] using e
  have h0 : 0 ≤ H := by linarith
  have h3 := mul_le_mul_of_nonneg_left (show val t y ≤ q * val t y by nlinarith) h0
  have h4 := mul_le_mul_of_nonneg_right hH (mul_nonneg (Nat.cast_nonneg q) hv.le)
  rcases h with ⟨e,f⟩|⟨e,f⟩
  · nlinarith [mul_le_mul_of_nonneg_left hlo h0, mul_le_mul_of_nonneg_left f (Nat.cast_nonneg q)]
  · nlinarith [mul_le_mul_of_nonneg_left hhi hp, congrArg (fun z : ℝ => q*z) e]

/-- Hypotheses on one point of the grid. -/
structure Good (t A Z K : ℝ) (k : ℕ) : Prop where
  ht : 0 < t
  ha : 2 ≤ A
  hk : ceiling A k 2 ≤ K
  hz : 2 * exp K * exp K ≤ Z
  reg : Regular t (exp A) Z
  ctrl : Controlled t (exp A) Z k

lemma Good.ak (g : Good t A Z K k) : A ≤ K := by
  exact (ceiling_lower (by linarith [g.ha]) _ _).trans g.hk

lemma Good.ez (g : Good t A Z K k) : exp K ≤ Z := by
  have h := big_exp (g.ha.trans g.ak)
  nlinarith [g.hz]

lemma Good.room (g : Good t A Z K k) (cap : Cap t (exp K) S) (fl : Floor t (exp K) S)
    (hx : x ∈ S) (hy : y ∈ S) (c : Call t x y q) :
    D (out x y q) ≤ Z * val t y :=
  room_for_call cap fl (exp_pos _).le g.hz hx hy c

/-- A prospective output is bounded using regularity, or by charging
a factor exp(A) to the available divisor. -/
lemma Good.prepare (g : Good t A Z K k) (hs : Path t n S) (hn : n ≤ k)
    (hp : 0 ≤ p) (hpK : p ≤ K) (hlK : l ≤ K)
    (cap : Cap t (exp p) S) (fl : Floor t (exp l) S)
    (hu₁ : p/2+A ≤ u) (hu₂ : l+A ≤ u) : Ahead t (exp u) S := by
  intro x hx y hy q c
  have hp' := hs.pos g.ht
  have hc := cap.mono hp' (exp_le_exp.mpr hpK)
  have hf := fl.mono hp' (exp_le_exp.mpr hlK)
  have h := estimate g.ctrl g.ht hn hs (one_le_exp_iff.mpr hp) ((exp_le_exp.mpr hpK).trans g.ez)
    cap hx hy c (g.room hc hf hx hy c)
  have hz := c.pos
  rcases h with h|h
  · have hd : D (out x y q) ≤ Z := by
      have a := c.slope (exp_pos K).le (hc _ hx) (hc _ hy)
      nlinarith [g.hz, big_exp (g.ha.trans g.ak)]
    have b := g.reg _ (D_lower hz c.small) hd hz.le
    have hsq : 1 ≤ (exp (p/2+A) * val t (out x y q))^2 := by
      rw [mul_pow, sq (exp _), ← exp_add, show p/2+A+(p/2+A) = A+(A+p) by ring,
        exp_add, exp_add, sq]
      apply b.trans
      have he := mul_le_mul_of_nonneg_left h (exp_pos A).le
      nlinarith [mul_le_mul_of_nonneg_right he hz.le]
    have hh : 1 ≤ exp (p/2+A) * val t (out x y q) := by
      nlinarith [mul_pos (exp_pos (p/2+A)) hz]
    exact hh.trans (by gcongr)
  · rw [le_div_iff₀ c.divisor] at h
    rw [one_mul] at h
    have he : 1 ≤ exp (l+A) * val t (out x y q) := by
      rw [exp_add, mul_assoc]
      exact (fl _ hy).trans (by gcongr)
    exact he.trans (by gcongr)


lemma Good.limits (g : Good t A Z K k) (hn : n ≤ k) (e : Envelope A n p l u)
    (hp : 0 ≤ p) : p ≤ K ∧ l ≤ K := by
  have h := (e.now 1).trans ((ceiling_mono (by linarith [g.ha]) hn (by decide : 1 ≤ 2)).trans g.hk)
  norm_num at h
  constructor <;> linarith [e.nonneg]

lemma Good.keepAhead (g : Good t A Z K k) (hs : Path t n S) (hn : n+1 ≤ k)
    (hx : x ∈ S) (hy : y ∈ S) (c : Call t x y q)
    (hp0 : 0 ≤ p) (cap : Cap t (exp p) S) (ahead : Ahead t (exp u) S)
    (fl : Floor t (exp u) (insert (out x y q) S))
    (hH : 4*exp p < H) (hh : H ≤ exp K) (hslope : D (out x y q) = H * val t (out x y q))
    (hf : Floor t (exp K) (insert (out x y q) S)) :
    Ahead t (exp (u+2*A)) (insert (out x y q) S) := by
  have ht := hs.step hx hy c
  have hp := ht.pos g.ht
  have he : exp p ≤ H := by linarith [exp_pos p]
  have hcap : Cap t H (insert (out x y q) S) := by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact hslope.le
    · exact cap.mono (hs.pos g.ht) he _ hz
  intro w hw v hv r f
  have hest := estimate g.ctrl g.ht hn ht ((one_le_exp_iff.mpr hp0).trans he) (hh.trans g.ez) hcap hw hv f
      (g.room (hcap.mono hp hh) hf hw hv f)
  by_cases both : w ∈ S ∧ v ∈ S
  · exact (ahead _ both.1 _ both.2 _ f).trans (by gcongr; exact f.pos.le; linarith [g.ha])
  apply step_bound g.ha le_rfl f.pos (fl _ hv)
  apply f.loss (exp_pos _) _ hest
  apply hot f (exp_pos p).le hH.le
  rcases mem_insert.mp hw with rfl|hw <;> rcases mem_insert.mp hv with rfl|hv
  · have hq : (1:ℝ) ≤ r := by exact_mod_cast f.quot
    nlinarith [val_out t (out x y q) (out x y q) r, f.pos, c.pos]
  · exact .inl ⟨hslope, cap _ hv⟩
  · exact .inr ⟨hslope, cap _ hw⟩
  · exact (both ⟨hw,hv⟩).elim

lemma Good.growth (g : Good t A Z K k) (baseFloor : 1 ≤ exp A * t)
    (hs : Path t n S) (hn : n ≤ k) :
    ∃ p l u, 0 ≤ p ∧ Envelope A n p l u ∧ Cap t (exp p) S ∧
      Floor t (exp l) S ∧ Ahead t (exp u) S := by
  have hA : 0 ≤ A := by linarith [g.ha]
  have hB := big_exp g.ha
  induction hs with
  | start =>
    have cap : Cap t (exp A) base := by
      simp [Cap, base, D, val, baseFloor, (exp_pos A).le]
    have fl : Floor t (exp A) base := by
      simp [Floor, base, val, baseFloor, one_le_exp_iff.mpr hA]
    exact ⟨A,A,4*A,hA,initial hA,cap,fl,
      g.prepare .start hn hA g.ak g.ak cap fl (by linarith) (by linarith)⟩
  | @step n S x y q hs hx hy c ih =>
    obtain ⟨p,l,u,hp,e,hc,hf,hu⟩ := ih (by omega)
    obtain ⟨hpk,hlk⟩ := g.limits (by omega) e hp
    have hpos := hs.pos g.ht
    have hn' : n ≤ k := by omega
    have he := estimate g.ctrl g.ht hn' hs (one_le_exp_iff.mpr hp)
      ((exp_le_exp.mpr hpk).trans g.ez) hc hx hy c
      (g.room (hc.mono hpos (exp_le_exp.mpr hpk)) (hf.mono hpos (exp_le_exp.mpr hlk)) hx hy c)
    have hz := c.pos
    have fu : Floor t (exp u) (insert (out x y q) S) := by
      intro z h
      rcases mem_insert.mp h with rfl|h
      · exact hu _ hx _ hy _ c
      · exact hf.mono hpos (exp_le_exp.mpr e.prior) _ h
    by_cases hotStep : 4*exp p * val t y < D (out x y q)
    · have hm : 4*exp p * val t (out x y q) < D (out x y q) := by
        nlinarith [mul_lt_mul_of_pos_left c.lt (exp_pos p)]
      have hval : val t y ≤ exp A * val t (out x y q) := by
        rcases he with he|he
        · have hmul : 4 * exp p * val t y ≤ exp A * exp p * val t (out x y q) := hotStep.le.trans he
          have hi : 4 * val t y ≤ exp A * val t (out x y q) :=
            le_of_mul_le_mul_left (by nlinarith) (exp_pos p)
          linarith [c.divisor]
        · simpa using (le_div_iff₀ c.divisor).mp he
      have fl : Floor t (exp (l+A)) (insert (out x y q) S) := by
        intro z h
        rcases mem_insert.mp h with rfl|h
        · rw [exp_add, mul_assoc]
          exact (hf _ hy).trans (by gcongr)
        · exact hf.mono hpos (exp_le_exp.mpr (by linarith)) _ h
      have hcap : Cap t (exp (p+l+4*A)) (insert (out x y q) S) := by
        intro z h
        rcases mem_insert.mp h with rfl|h
        · apply (c.slope (exp_pos p).le (hc _ hx) (hc _ hy)).trans
          have hh := fl _ (mem_insert_self _ _)
          have hh' : 2 * exp p * (exp (l+A) * val t (out x y q)) ≤
              exp (p+l+4*A) * val t (out x y q) := by
            rw [show p+l+4*A = (3*A+p)+(l+A) by ring, exp_add (3*A+p), exp_add (3*A) p]
            simp only [mul_assoc]
            have : 2 ≤ exp (3*A) := big_exp (by linarith [g.ha])
            gcongr
          exact (le_mul_of_one_le_right (by positivity) hh).trans hh'
        · exact hc.mono hpos (exp_le_exp.mpr (by linarith [e.nonneg])) _ h
      have hp' : 0 ≤ p+l+4*A := by linarith [e.nonneg]
      have ef := e.fast hA
      obtain ⟨h1,h2⟩ := g.limits hn ef hp'
      let H := D (out x y q) / val t (out x y q)
      have hh : H ≤ exp K := (div_le_iff₀ hz).mpr
        (hcap.mono ((hs.step hx hy c).pos g.ht) (exp_le_exp.mpr h1) _ (mem_insert_self _ _))
      exact ⟨_,_,_,hp',ef,hcap,fl,g.keepAhead hs hn hx hy c hp hc hu fu
        ((lt_div_iff₀ hz).mpr hm) hh (div_mul_cancel₀ _ hz.ne').symm
        (fl.mono ((hs.step hx hy c).pos g.ht) (exp_le_exp.mpr h2))⟩
    · have hcap : Cap t (exp (p+4*A)) (insert (out x y q) S) := by
        intro z h
        rcases mem_insert.mp h with rfl|h
        · have h1 := exp_four g.ha
          rw [exp_add]
          have hh : D (out x y q) ≤ exp p * (4*exp A) * val t (out x y q) := by
            rcases he with he|he
            · nlinarith [D_nonneg (out x y q)]
            · have hh := (le_div_iff₀ c.divisor).mp he
              nlinarith [mul_le_mul_of_nonneg_left hh (exp_pos p).le]
          exact hh.trans (by gcongr)
        · exact hc.mono hpos (exp_le_exp.mpr (by linarith)) _ h
      have es := e.slow hA
      have hp' : 0 ≤ p+4*A := by linarith
      obtain ⟨h1,h2⟩ := g.limits hn es hp'
      exact ⟨_,_,_,hp',es,hcap,fu,g.prepare (hs.step hx hy c) hn hp' h1 h2 hcap fu
        (by linarith) (by linarith [e.next])⟩

end
end ShortGCD.Slope
