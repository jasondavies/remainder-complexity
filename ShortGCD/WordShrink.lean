module

public import ShortGCD.WordDivision

@[expose] public section

/-! # Shrinking an independent pair by an arbitrary power of D

Each round computes a short linear form in the actual inputs and, in
parallel, the same form on a normalized scale. If the normalized form is
very small we stop. Otherwise the number of base-D digits needed for one
long division is paid for by the normalization gain of this round.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item

variable {M : Device} {D n m p q : ℕ} {x y v z a b : ℝ}

/-- All unscaled outputs stay in the additive group of the original pair. -/
def Comb (x y z : ℝ) : Prop := ∃ i j : ℤ, z = i*x+j*y

theorem Comb.left (x y : ℝ) : Comb x y x := ⟨1,0,by simp⟩

theorem Comb.right (x y : ℝ) : Comb x y y := ⟨0,1,by simp⟩

theorem Comb.sub_mul (h : Comb x y a) (g : Comb x y b) (n : ℕ) :
    Comb x y (a-n*b) := by
  obtain ⟨i,j,rfl⟩ := h
  obtain ⟨u,w,rfl⟩ := g
  exact ⟨i-n*u,j-n*w,by push_cast; ring⟩

theorem Comb.compose (h : Comb a b z) (ha : Comb x y a) (hb : Comb x y b) :
    Comb x y z := by
  obtain ⟨i,j,rfl⟩ := h
  obtain ⟨u,w,rfl⟩ := ha
  obtain ⟨v,t,rfl⟩ := hb
  exact ⟨i*u+j*v,i*w+j*t,by push_cast; ring⟩

theorem Comb.shorten (x y : ℝ) (p q : ℕ) : Comb x y |(q:ℝ)*y-p*x| := by
  rcases le_total (p*x) (q*y) with h|h
  · exact ⟨-(p:ℤ),q,by rw [abs_of_nonneg (sub_nonneg.mpr h)]; push_cast; ring⟩
  · exact ⟨p,-(q:ℤ),by rw [abs_of_nonpos (sub_nonpos.mpr h)]; push_cast; ring⟩

theorem Comb.independent (h : Comb x y z) (hy : Irrational (y/x)) (hz : 0 < z)
    (hl : z < x) : Irrational (z/x) := by
  obtain ⟨i,j,he⟩ := h
  have hx := hz.trans hl
  have hj : j ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero,zero_mul,add_zero] at he
    have hi : (0:ℝ) < i := pos_of_mul_pos_left (he ▸ hz) hx.le
    have h₁ : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by exact_mod_cast hi)
    exact hl.not_ge (he ▸ le_mul_of_one_le_left hx.le h₁)
  rw [he,add_div,mul_div_cancel_right₀ _ hx.ne',mul_div_assoc]
  exact (hy.intCast_mul hj).intCast_add i

/-- Raw values x,y and normalized values ax,ay in the word registers. -/
def pair (a x y : ℝ) : Finset Item :=
  {raw x,raw y,word (a*x),word (a*y)}

theorem scaled_pair_card (a x y : ℝ) : #(pair a x y) ≤ 4 := card_four ..

structure Scaled (M : Device) (D : ℕ) (a x y : ℝ) : Prop where
  pos : 0 < y
  less : y < x
  irr : Irrational (y/x)
  factor : 0 < a
  lo : 1 ≤ a*x
  hi : a*x ≤ D
  room : 2*(M.B:ℝ)^16*x ≤ M.Z

namespace Scaled

variable (P : Scaled M D a x y) (F : Fast M D)

include P in
theorem xpos : 0 < x := P.pos.trans P.less

include P in
theorem near : Grid.Near D (a*x) (a*y) :=
  ⟨P.lo,P.hi,(mul_pos P.factor P.pos).le,mul_le_mul_of_nonneg_left P.less.le P.factor.le⟩

private theorem short_irr (hx : 0 < x) (hi : Irrational (y/x)) (p : ℕ) (hq : 0 < q) :
    Irrational (|(q:ℝ)*y-p*x|/x) := by
  have he : Irrational (((q:ℝ)*y-p*x)/x) := by
    rw [sub_div,mul_div_cancel_right₀ _ hx.ne',mul_div_assoc]
    exact (hi.natCast_mul hq.ne').sub_natCast p
  rcases le_total ((p:ℝ)*x) (q*y) with h|h
  · rwa [abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_div]
    exact he.neg

include F in
private theorem prod_word (hq : q ≤ D^3) {X : ℝ} (hp : 0 ≤ X) (hx : X ≤ D) :
    |(q:ℝ)*X| ≤ (M.B:ℝ)^2 := by
  have hD : (D:ℝ) ≤ M.B := by simpa using F.powerR (j:=1) (by decide)
  rw [abs_of_nonneg (by positivity),sq]
  exact mul_le_mul (by exact_mod_cast (hq.trans (F.power (by decide)))) (hx.trans hD)
    hp (by positivity)

include F P in
private theorem prod_raw (hq : q ≤ D^3) {X : ℝ} (hp : 0 ≤ X) (hx : X ≤ x) :
    2*(M.B:ℝ)^16*|X| ≤ M.Z ∧ |(q:ℝ)*X| ≤ M.Z := by
  have hb : (1:ℝ) ≤ M.B := by exact_mod_cast F.B_pos
  have hv := pow_le_pow_right₀ hb (by decide : 1 ≤ 16)
  rw [pow_one] at hv
  have hq' : (q:ℝ) ≤ M.B := by exact_mod_cast hq.trans (F.power (by decide))
  rw [abs_of_nonneg hp,abs_of_nonneg (by positivity)]
  have h := (mul_le_mul_of_nonneg_left hx (by positivity)).trans P.room
  exact ⟨h,(mul_le_mul_of_nonneg_right (by linarith : (q:ℝ) ≤ 2*(M.B:ℝ)^16) hp).trans h⟩


include F P in
theorem shorten :
    ∃ v : ℝ, 0 < v ∧ a*v < 1 ∧ Irrational (v/x) ∧ Comb x y v ∧
      M.Flow 32768 (pair a x y) 9 (pair a x v) := by
  have hx := P.xpos
  have hy := P.pos
  have ha := P.factor
  have hu : M.Reach (pair a x y) 0 (word (a*x)) := .mem (by simp [pair])
  have hv : M.Reach (pair a x y) 0 (word (a*y)) := .mem (by simp [pair])
  obtain ⟨p,q,⟨hq,hq',hp,hs⟩,hP,hQ⟩ := F.approximation hu hv P.near
  let v := |(q:ℝ)*y-p*x|
  have hi : Irrational (v/x) := short_irr hx P.irr p hq
  have hpv : 0 < v := lt_of_le_of_ne (abs_nonneg _) (fun h =>
    hi.ne_zero (by rw [← h,zero_div]))
  have he : |(q:ℝ)*(a*y)-p*(a*x)| = a*v := by
    rw [show (q:ℝ)*(a*y)-p*(a*x) = a*(q*y-p*x) by ring,abs_mul,abs_of_pos ha]
  have hs' : a*v < 1 := he ▸ hs
  have hlt : v < x := lt_of_mul_lt_mul_left (hs'.trans_le P.lo) ha.le
  have h₁ := prod_word F hq' P.near.2.2.1 (P.near.2.2.2.trans P.hi)
  have h₂ := prod_word F hp (by linarith [P.lo] : 0 ≤ a*x) P.hi
  have h₃ := P.prod_raw F hq' hy.le P.less.le
  have h₄ := P.prod_raw F hp hx.le le_rfl
  have h₅ := P.prod_raw F (Nat.zero_le _) hpv.le hlt.le
  have hB : (1:ℝ) ≤ M.B := by exact_mod_cast F.B_pos
  have hw := (hQ.mulW (hv.depth (by decide)) h₁).absW (hP.mulW (hu.depth (by decide)) h₂)
    (hs.le.trans (one_le_pow₀ hB))
  rw [he] at hw
  have hxr : M.Reach (pair a x y) 7 (raw x) := .mem (by simp [pair])
  have hyr : M.Reach (pair a x y) 7 (raw y) := .mem (by simp [pair])
  have hsize : v ≤ M.Z := by
    have hr := h₅.1
    rw [abs_of_pos hpv] at hr
    exact (le_mul_of_one_le_left hpv.le
      (show (1:ℝ) ≤ 2*(M.B:ℝ)^16 by linarith [one_le_pow₀ (n:=16) hB])).trans hr
  have hr := (hQ.mulR hyr h₃.1 h₃.2).absR (hP.mulR hxr h₄.1 h₄.2) hsize
  refine ⟨v,hpv,hs',hi,Comb.shorten x y p q,
    Device.bulk ((Nat.mul_le_mul_right _ (scaled_pair_card a x v)).trans (by decide)) ?_⟩
  intro z hz
  simp only [pair,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact hxr.depth (by decide)
  · exact hr
  · exact hu.depth (by decide)
  · exact hw


include F in
private theorem amplify (n : ℕ) (hv : 0 < v) (hle : (D:ℝ)^n*v ≤ D) :
    M.Flow 1 {word v} n {word ((D:ℝ)^n*v)} := by
  have hD : (1:ℝ) ≤ D := by exact_mod_cast F.D_pos
  induction n with
  | zero =>
    simp only [pow_zero,one_mul]
    exact .drop (fun _ hz => .inl hz)
  | succ n ih =>
    have hsmall := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hD (Nat.le_succ n)) hv.le).trans hle
    refine (ih hsmall).trans (.tick (by simp) (by simp) ?_)
    intro z hz
    obtain rfl := mem_singleton.mp hz
    rw [pow_succ',mul_assoc]
    refine (F.load (by simp [constants])).mulW (.mem (by simp)) ?_
    rw [abs_of_nonneg (by positivity),← mul_assoc,← pow_succ']
    have h1 : (D:ℝ) ≤ M.B := by simpa using F.powerR (j:=1) (by decide)
    exact hle.trans (h1.trans (by exact_mod_cast F.room_sq))

private theorem normalize {r : ℕ} (hsmall : v < 1) (hb : 1 ≤ (D:ℝ)^r * v) :
    ∃ n : ℕ, 0 < n ∧ n ≤ r ∧ 1 ≤ (D:ℝ)^n*v ∧ (D:ℝ)^n*v ≤ D := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ (D:ℝ)^n*v := ⟨r,hb⟩
  let n := Nat.find hex
  have h₀ : 1 ≤ (D:ℝ)^n*v := Nat.find_spec hex
  have h₁ : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero,one_mul] at h₀
    exact hsmall.not_ge h₀
  refine ⟨n,h₁,Nat.find_min' hex hb,h₀,?_⟩
  have h₂ : (D:ℝ)^(n-1)*v < 1 :=
    lt_of_not_ge (Nat.find_min hex (m:=n-1) (show n-1 < n by omega))
  have h₃ := mul_le_mul_of_nonneg_left h₂.le (Nat.cast_nonneg (α:=ℝ) D)
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel h₁,mul_one] at h₃
  exact h₃


include F P in
private theorem redivide (hv : 0 < v) (hv' : a*v < 1) (hir : Irrational (v/x))
    (hlo : 1 ≤ (D:ℝ)^n * (a*v)) (hhi : (D:ℝ)^n * (a*v) ≤ D) :
    ∃ z, Scaled M D (D^n*a) v z ∧ Comb x v z ∧
      M.Flow 32768 (pair a x v) (n+12*(n+1)+1) (pair (D^n*a) v z) := by
  have ha := P.factor
  have hlt : v < x := lt_of_mul_lt_mul_left (hv'.trans_le P.lo) ha.le
  let b := (D:ℝ)^n*a
  have hD := F.D_pos
  have hb : 0 < b := by unfold b; positivity
  rw [← mul_assoc] at hlo hhi
  have hgn : Grid.Quot D (b*v/(1:ℕ)) (a*x/(1:ℕ)) := by
    rw [Nat.cast_one,div_one,div_one]
    exact ⟨hlo,hhi,(mul_pos ha P.xpos).le,by nlinarith [P.lo,P.hi]⟩
  obtain ⟨q,r,he,hr,hr',hf⟩ := long_division F (k:=1) (.inl rfl) hgn hv.le hlt.le
    (tag:=raw) (.inl ⟨rfl,P.room⟩) n (by unfold b; exact le_of_eq (by ring))
  let z := x-q*v
  have hzr : b*z = r := by
    rw [← mul_assoc] at he
    change b*x = q*(b*v)+r at he
    unfold z
    linarith
  have hzi : Irrational (z/v) := by
    unfold z
    rw [sub_div,mul_div_cancel_right₀ _ hv.ne']
    exact (show Irrational (x/v) by simpa using hir.inv).sub_natCast q
  have hz : 0 < z := by
    have h0 : 0 ≤ z := nonneg_of_mul_nonneg_right (hzr.symm ▸ hr) hb
    exact lt_of_le_of_ne h0 (fun h => hzi.ne_zero (by rw [← h,zero_div]))
  have hlt' : z < v := lt_of_mul_lt_mul_left (hzr.trans_lt hr') hb.le
  have room := (mul_le_mul_of_nonneg_left hlt.le (by positivity)).trans P.room
  refine ⟨z,⟨hz,hlt',hzi,hb,hlo,hhi,room⟩,
    (Comb.left x v).sub_mul (Comb.right x v) q,?_⟩
  let T : Finset Item := {word (a*x),raw v,raw x}
  have h₁ : M.Flow 32768 (pair a x v) n {word (b*v),word (a*x),raw v,raw x} := by
    have hh := (amplify F n (mul_pos ha hv) (by rwa [← mul_assoc])).retain T
    have hc : #T ≤ 3 := card_three ..
    refine ((hh.width (by omega)).start ?_).finish ?_
    · intro z hz
      simp only [T,pair,mem_insert,mem_union,mem_singleton] at hz ⊢
      tauto
    · rw [← mul_assoc]
      intro z hz
      simp only [T,b,mem_insert,mem_union,mem_singleton] at hz ⊢
      tauto
  let U : Finset Item := {word (b*v),word r,raw v,raw ((q:ℝ)*v),raw x}
  have h₂ : M.Flow 32768 {word (b*v),word (a*x),raw v,raw x} (12*(n+1)) U := by
    refine (((hf.retain {raw x}).width (by simp)).start ?_).finish ?_
    all_goals
      intro z hz
      simp only [U,mem_insert,mem_union,mem_singleton] at hz ⊢
      tauto
  have hB : (1:ℝ) ≤ M.B := by exact_mod_cast F.B_pos
  have hz' : |x-(q:ℝ)*v| ≤ M.Z := by
    change |z| ≤ M.Z
    rw [abs_of_pos hz]
    exact hlt'.le.trans ((le_mul_of_one_le_left hv.le
      (show (1:ℝ) ≤ 2*(M.B:ℝ)^16 by linarith [one_le_pow₀ (n:=16) hB])).trans room)
  refine (h₁.trans h₂).trans
    (Device.bulk ((Nat.mul_le_mul_right _ (scaled_pair_card b v z)).trans (by decide)) ?_)
  intro u hu
  rw [pair,hzr] at hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact .mem (by simp [U,b])
  · exact Device.Reach.subR (.mem (by simp [U,b])) (.mem (by simp [U,b])) hz'
  · exact .mem (by simp [U,b])
  · exact .mem (by simp [U,b])


include F P in
/-- Uniformly in the initial ratio, the cost in layers is linear in the
number of gained digits in base D. -/
theorem shrink (r : ℕ) :
    ∃ w, 0 < w ∧ (D:ℝ)^r*(a*w) < 1 ∧ Comb x y w ∧
      M.Flow 32768 (pair a x y) (40*(r+1)) {raw w} := by
  induction r using Nat.strong_induction_on generalizing a x y with
  | h r ih =>
    obtain ⟨v,hv,hv',hir,hvxy,hf⟩ := P.shorten F
    by_cases h : (D:ℝ)^r * (a*v) < 1
    · exact ⟨v,hv,h,hvxy,(hf.finish (by simp [pair])).pad (by simp) (by omega)⟩
    obtain ⟨n,hn,hnr,hlo,hhi⟩ := normalize hv' (le_of_not_gt h)
    obtain ⟨z,P',hz,hg⟩ := P.redivide F hv hv' hir hlo hhi
    obtain ⟨w,hw,hw',hcomb,hf'⟩ := ih (r-n) (by omega) P'
    refine ⟨w,hw,?_,hcomb.compose hvxy (hz.compose (Comb.left x y) hvxy),
      ((hf.trans hg).trans hf').pad (by simp) (by omega)⟩
    rw [← Nat.sub_add_cancel hnr,pow_add]
    convert hw' using 1
    ring

end Scaled


theorem fast_shrink {r : ℕ} (F : Fast M D) (hD : D^r = M.B^64)
    (hx : 0 < x) (hy : 0 < y) (hl : y < x) (hi : Irrational (y/x))
    (hz : 2*(M.B:ℝ)^16*x ≤ M.Z) :
    ∃ w, 0 < w ∧ (M.B:ℝ)^64*w < x ∧ Irrational (x/w) ∧
      M.Flow 32768 {raw x,raw y,word 1,word (y/x)} (40*(r+1)) {raw w} := by
  have P : Scaled M D x⁻¹ x y := by
    refine ⟨hy,hl,hi,inv_pos.mpr hx,by simp [hx.ne'],?_,hz⟩
    rw [inv_mul_cancel₀ hx.ne']
    exact_mod_cast F.D_pos
  obtain ⟨w,hw,hs,hcomb,hf⟩ := P.shrink F r
  have he : (D:ℝ)^r = (M.B:ℝ)^64 := by exact_mod_cast hD
  rw [he,inv_mul_eq_div,← mul_div_assoc,div_lt_one hx] at hs
  have hb : (1:ℝ) ≤ M.B := by exact_mod_cast F.B_pos
  have hlt : w < x := (le_mul_of_one_le_left hw.le (one_le_pow₀ hb)).trans_lt hs
  refine ⟨w,hw,hs,by simpa using (hcomb.independent hi hw hlt).inv,?_⟩
  rwa [pair,inv_mul_cancel₀ hx.ne',inv_mul_eq_div] at hf

end ShortGCD.FixedRegister.Pulses
