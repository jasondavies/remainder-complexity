module

public import ShortGCD.SlopeGrowth
public import ShortGCD.Composition

@[expose] public section

/-! # Applying the growth estimates to the original derivation cost -/

namespace ShortGCD.Slope

open Real Finset

variable {a b k n : ℕ} {T : Finset ℕ} {A K Z : ℝ}

/-- Project a derivation onto its productive steps, preserving their order. -/
lemma path_of_derives (hb : 0 < b) (hba : b < a) (h : Derives {a,b} n T) :
    ∃ j ≤ n, ∃ S, Path ((b:ℝ)/a) j S ∧
      ∀ z ∈ T, 0 < z → z ≤ a ∧ ∃ r ∈ S, val ((b:ℝ)/a) r * a = z := by
  have ha : (0:ℝ) < a := by exact_mod_cast (hb.trans hba)
  induction h with
  | refl =>
    refine ⟨0,le_rfl,base,.start,fun z hz _ => ?_⟩
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨le_rfl,(1,0),by simp [base],by simp [val]⟩
    · exact ⟨hba.le,(0,1),by simp [base],by simp [val,ha.ne']⟩
  | @step T n x y _ hx hy hpos ih =>
    obtain ⟨j,hj,S,hs,hr⟩ := ih
    by_cases hxy : x < y ∨ x % y = 0
    · refine ⟨j,by omega,S,hs,fun z hz hzp => ?_⟩
      rcases mem_insert.mp hz with rfl|hz
      · rcases hxy with hxy|hxy
        · rw [Nat.mod_eq_of_lt hxy] at hzp ⊢
          exact hr x hx hzp
        · omega
      · exact hr z hz hzp
    push Not at hxy
    obtain ⟨hle,hne⟩ := hxy
    obtain ⟨hxa,u,hu,he⟩ := hr x hx (hpos.trans_le hle)
    obtain ⟨hya,v,hv,hf⟩ := hr y hy hpos
    have hd : val ((b:ℝ)/a) (out u v (x/y)) * a = (x % y : ℕ) := by
      have hdiv : ((x%y:ℕ):ℝ) + y * ((x/y:ℕ):ℝ) = x := by exact_mod_cast Nat.mod_add_div x y
      rw [val_out,sub_mul,he,mul_assoc,hf]
      linarith
    have hc : Call ((b:ℝ)/a) u v (x/y) := by
      refine ⟨Nat.div_pos hle hpos, (mul_le_mul_iff_left₀ ha).mp ?_,
        (mul_lt_mul_iff_left₀ ha).mp ?_, (mul_lt_mul_iff_left₀ ha).mp ?_⟩
      · rw [he,one_mul]; exact_mod_cast hxa
      · rw [hd,zero_mul]; exact_mod_cast Nat.pos_of_ne_zero hne
      · rw [hd,hf]; exact_mod_cast Nat.mod_lt _ hpos
    refine ⟨j+1,by omega,_,hs.step hu hv hc,fun z hz hzp => ?_⟩
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨(Nat.mod_lt _ hpos).le.trans hya,_,mem_insert_self _ _,hd⟩
    · obtain ⟨h,w,hw,he⟩ := hr z hz hzp
      exact ⟨h,w,mem_insert_of_mem hw,he⟩

/-- A short gcd derivation forces either a small affine form (possibly zero)
or a violation of the last-call inequality. -/
theorem Good.lt_G (hb : 0 < b) (hba : b < a) (g : Good ((b:ℝ)/a) A Z K k) :
    k < G a b := by
  by_contra! h
  obtain ⟨n,T,hn,hd,hg⟩ := generates_G a b
  obtain ⟨j,hj,S,hs,hr⟩ := path_of_derives hb hba hd
  have hjk := hj.trans (hn.trans h)
  have h0 : 1 ≤ exp A * ((b:ℝ)/a) := by
    have hz : 1 ≤ Z := by linarith [g.ez,big_exp (g.ha.trans g.ak)]
    simpa [val,D] using g.reg (0,1) (by simp [D]) (by simpa [D] using hz)
      (by simpa [val] using g.ht.le)
  obtain ⟨p,l,u,hp,e,hc,-⟩ := g.growth h0 hs hjk
  have hpk := (g.limits hjk e hp).1
  have hgp := Nat.gcd_pos_of_pos_right a hb
  obtain ⟨_,r,hr,he⟩ := hr _ hg hgp
  obtain ⟨q,hq⟩ := Nat.gcd_dvd_left a b
  have ha : (0:ℝ) < a := by exact_mod_cast hb.trans hba
  let t := (b:ℝ)/a
  have hq1 : (q:ℝ) * val t r = 1 := by
    apply (mul_left_inj' ha.ne').mp
    rw [mul_assoc, he, one_mul, mul_comm]
    exact_mod_cast hq.symm
  have hlt : val t r < 1 := by
    apply (mul_lt_mul_iff_left₀ ha).mp
    rw [he,one_mul]
    exact_mod_cast (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)).trans_lt hba
  let w := out (1,0) r q
  have hw : val t w = 0 := by rw [show w = out (1,0) r q from rfl, val_out, hq1]; simp [val]
  have hwD : D w = q * D r := by simp [w,D,out,abs_mul]
  have hqpos : 1 ≤ (q:ℝ) := by
    have hq' : 0 < q := Nat.pos_of_ne_zero (fun hzero => by rw [hzero,mul_zero] at hq; omega)
    exact_mod_cast hq'
  have hd1 : 1 ≤ D w := by
    rw [hwD]
    exact one_le_mul_of_one_le_of_one_le hqpos (D_lower (hs.pos g.ht _ hr) hlt)
  have hdZ : D w ≤ Z := by
    rw [hwD]
    calc (q:ℝ) * D r ≤ q * (exp p * val t r) := by gcongr; exact hc _ hr
         _ = exp p := by rw [mul_left_comm, hq1, mul_one]
         _ ≤ Z := (exp_le_exp.mpr hpk).trans g.ez
  have := g.reg w hd1 hdZ hw.ge
  rw [hw,mul_zero] at this
  linarith

end ShortGCD.Slope
