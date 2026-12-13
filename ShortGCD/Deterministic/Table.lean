module

public import ShortGCD.Unimodular

@[expose] public section

/-! # A finite certificate for the five-entry table

Two integer inequalities control the approximation on a complete cell.
The fifth entry is checked by ordinary integer division. The real
variables in the interface are absent from the certificate.
-/

noncomputable section

namespace ShortGCD.Deterministic.Table

open FixedRegister.Pulses.Grid

variable {D a b p q r s : ℕ} {x y : ℝ} {f : ℕ → ℕ}

def cap (D : ℕ) := 5*D^24

def Rows (D a b p q r s : ℕ) : Prop :=
  0 < q ∧ q ≤ D^3 ∧ p ≤ D^3 ∧
  2*q*b < 2*p*a + D^8 ∧ 2*p*a < 2*q*b + D^8 ∧
  s < q ∧ r ≤ p+1 ∧ q*r = p*s+1

def cell (D a b : ℕ) := 5*(a*D^12+b)

def Check (D : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ a < D^12, ∀ b < D^12, D^8 ≤ a → a ≤ D^9 → b ≤ D^10 →
    let i := cell D a b
    (b ≤ a → Rows D a b (f i) (f (i+1)) (f (i+2)) (f (i+3))) ∧ f (i+4) = b/(a+1)

theorem rows_exist (hD : 16 ≤ D) (ha : D^8 ≤ a) (ha' : a ≤ D^9) (hb : b ≤ a) :
    ∃ p q r s, Rows D a b p q r s := by
  have hd : (16:ℝ) ≤ D := by exact_mod_cast hD
  have h₀ : (0:ℝ) < a := by exact_mod_cast (show 0 < a from lt_of_lt_of_le (by positivity) ha)
  obtain ⟨t,ht,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le ((b:ℝ)/a)
    (by positivity : 0 < D^3)
  have hden : (0:ℝ) < t.den := by exact_mod_cast t.pos
  have hm := (le_div_iff₀ (by positivity : 0 < (((D^3:ℕ):ℝ)+1)*t.den)).mp ht
  rw [Rat.cast_def] at hm
  let e := (t.den:ℝ)*b-t.num*a
  have h : |e| * ((D:ℝ)^3+1) ≤ a := by
    have hf : e = ((b:ℝ)/a-(t.num:ℝ)/t.den)*t.den*a := by unfold e; field_simp
    rw [hf,abs_mul,abs_mul,abs_of_pos hden,abs_of_pos h₀]
    push_cast at hm
    nlinarith only [mul_le_mul_of_nonneg_right hm h₀.le]
  have hsmall : |e| < a := by
    have hd' : 0 < (D:ℝ)^3 := by positivity
    by_contra! hf
    nlinarith [mul_pos (h₀.trans_le hf) hd']
  have hlo : 0 ≤ t.num := by
    by_contra! hf
    have hl : (t.num:ℝ) ≤ -1 := by exact_mod_cast (show t.num ≤ -1 by omega)
    unfold e at hsmall
    linarith [abs_lt.mp hsmall, mul_le_mul_of_nonneg_right hl h₀.le,
      mul_nonneg hden.le (Nat.cast_nonneg (α:=ℝ) b)]
  have hhi : t.num ≤ t.den := by
    by_contra! hf
    have hu : (t.den:ℝ)+1 ≤ t.num := by exact_mod_cast hf
    unfold e at hsmall
    linarith [abs_lt.mp hsmall,mul_le_mul_of_nonneg_right hu h₀.le,
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) hden.le]
  have h₂ : 2*|e| < (D:ℝ)^8 := by
    have hp : 0 < (D:ℝ)^3 := by positivity
    have hle : |e| *(D:ℝ)^3 ≤ (D:ℝ)^9 :=
      le_trans (b:=(a:ℝ)) (by linarith [abs_nonneg e]) (by exact_mod_cast ha')
    have he : |e| ≤ (D:ℝ)^6 := le_of_mul_le_mul_right (by rw [← pow_add]; exact hle) hp
    have hbig : 2 < (D:ℝ)^2 := by nlinarith
    calc
      _ ≤ 2*(D:ℝ)^6 := by gcongr
      _ < (D:ℝ)^2*D^6 := mul_lt_mul_of_pos_right hbig (by positivity)
      _ = _ := by ring
  obtain ⟨r,s,H⟩ := frame_of_coprime t.reduced t.pos
  refine ⟨t.num.natAbs,t.den,r,s,t.pos,hq,by omega,?_,?_,H.companion,H.bound,H.det⟩
  all_goals
    have he : (t.num.natAbs:ℝ) = t.num := by rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg
        (by exact_mod_cast hlo)]
    unfold e at h₂
    have hb' := abs_lt.mp (show |(t.den:ℝ)*b-t.num*a| < (D:ℝ)^8/2 by linarith)
  · exact_mod_cast (show 2*(t.den:ℝ)*b < 2*t.num.natAbs*a+(D:ℝ)^8 by linarith [congrArg (·*(a:ℝ)) he])
  · exact_mod_cast (show 2*(t.num.natAbs:ℝ)*a < 2*t.den*b+(D:ℝ)^8 by linarith [congrArg (·*(a:ℝ)) he])


theorem exists_check (hD : 16 ≤ D) : ∃ f, Check D f := by
  classical
  have h (a b : ℕ) : ∃ p q r s, D^8 ≤ a → a ≤ D^9 → b ≤ a → Rows D a b p q r s := by
    by_cases h : D^8 ≤ a ∧ a ≤ D^9 ∧ b ≤ a
    · obtain ⟨p,q,r,s,hh⟩ := rows_exist hD h.1 h.2.1 h.2.2
      exact ⟨p,q,r,s,fun _ _ _ => hh⟩
    · exact ⟨0,0,0,0, fun a b c => (h ⟨a,b,c⟩).elim⟩
  choose P Q R S hh using h
  let g := fun (a b i : ℕ) => if i = 0 then P a b else if i = 1 then Q a b
    else if i = 2 then R a b else if i = 3 then S a b else b/(a+1)
  let f := fun i => g (i/5/D^12) (i/5%D^12) (i%5)
  have he (a b j : ℕ) (hb : b < D^12) (hj : j < 5) : f (cell D a b+j) = g a b j := by
    have hi : (cell D a b+j)/5 = a*D^12+b := by unfold cell; omega
    have hi' : (cell D a b+j)%5 = j := by unfold cell; omega
    have ha : a*D^12+b = b + D^12*a := by ring
    unfold f
    rw [hi,hi',ha,Nat.add_mul_div_left b a (by positivity),Nat.div_eq_of_lt hb,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
  refine ⟨f,?_⟩
  intro a _ b hb hl hu _
  dsimp only
  have hz := he a b 0 hb (by decide)
  rw [Nat.add_zero] at hz
  rw [hz,he _ _ 1 hb (by decide),he _ _ 2 hb (by decide),he _ _ 3 hb (by decide),
    he _ _ 4 hb (by decide)]
  exact ⟨hh a b hl hu,rfl⟩

/-- Unused cells can be truncated. At a used cell each constrained
field already satisfies this bound. -/
theorem bounded_check (hD : 16 ≤ D) :
    ∃ f, Check D f ∧ ∀ j, f j ≤ D^12+1 := by
  obtain ⟨f,hf⟩ := exists_check hD
  refine ⟨fun j => min (f j) (D^12+1),?_,fun _ => min_le_right ..⟩
  intro a ha b hb hl hu hv
  obtain ⟨hr,hq⟩ := hf a ha b hb hl hu hv
  dsimp only
  constructor
  · intro h
    have hs := hr h
    have h₁ : D^3 ≤ D^12 := Nat.pow_le_pow_right (by omega) (by decide)
    have ht := hs
    unfold Rows at ht
    rw [min_eq_left (by omega),min_eq_left (by omega),min_eq_left (by omega),
      min_eq_left (by omega)]
    exact hs
  · rw [hq,min_eq_left ((Nat.div_le_self ..).trans (by omega))]

theorem scale_bounds (h : Quot D x y) :
    D^8 ≤ bin D x ∧ bin D x ≤ D^9 ∧ bin D y ≤ D^10 := by
  have hx : 0 ≤ x := zero_le_one.trans h.1
  have h₁ := Nat.floor_le (by positivity : 0 ≤ (D:ℝ)^8*x)
  have h₂ := Nat.floor_le (by have := h.2.2.1; positivity : 0 ≤ (D:ℝ)^8*y)
  refine ⟨Nat.le_floor ?_,?_,?_⟩
  · push_cast
    exact le_mul_of_one_le_right (by positivity) h.1
  · have hp := h₁.trans (mul_le_mul_of_nonneg_left h.2.1 (by positivity))
    rw [← pow_succ] at hp
    rw [← Nat.cast_le (α:=ℝ),Nat.cast_pow]
    exact hp
  · have hp := h₂.trans (mul_le_mul_of_nonneg_left h.2.2.2 (by positivity))
    rw [← pow_add] at hp
    rw [← Nat.cast_le (α:=ℝ),Nat.cast_pow]
    exact hp


lemma bins (D : ℕ) (hx : 0 ≤ x) :
    (bin D x:ℝ) ≤ (D:ℝ)^8*x ∧ (D:ℝ)^8*x < bin D x+1 :=
  ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem Rows.short (hD : 16 ≤ D) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Rows D (bin D x) (bin D y) p q r s) : Short D x y p q ∧ Frame p q r s := by
  obtain ⟨hq,hqD,hpD,h₁,h₂,h₃,h₄,h₅⟩ := h
  refine ⟨⟨hq,hqD,hpD,?_⟩,h₃,h₄,h₅⟩
  have h₁' : (2:ℝ)*q*bin D y < 2*p*bin D x+(D:ℝ)^8 := by exact_mod_cast h₁
  have h₂' : (2:ℝ)*p*bin D x < 2*q*bin D y+(D:ℝ)^8 := by exact_mod_cast h₂
  have two (n : ℕ) (hn : n ≤ D^3) : (2:ℝ)*n ≤ (D:ℝ)^8 := by
    exact_mod_cast (calc
      2*n ≤ D*D^3 := Nat.mul_le_mul (by omega) hn
      _ = D^4 := by ring
      _ ≤ D^8 := Nat.pow_le_pow_right (by omega) (by decide))
  have h₆ := mul_le_mul_of_nonneg_left (bins D hx).1 (Nat.cast_nonneg (α:=ℝ) p)
  have h₇ := mul_le_mul_of_nonneg_left (bins D hy).1 (Nat.cast_nonneg (α:=ℝ) q)
  have h₈ := mul_le_mul_of_nonneg_left (bins D hx).2.le (Nat.cast_nonneg (α:=ℝ) p)
  have h₉ := mul_le_mul_of_nonneg_left (bins D hy).2.le (Nat.cast_nonneg (α:=ℝ) q)
  have hp : 0 < (D:ℝ)^8 := by positivity
  rw [abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ hp.le <;> linarith [two p hpD,two q hqD]

lemma divide (hD : 16 ≤ D) (h : Quot D x y) :
    let k := bin D y / (bin D x+1)
    k ≤ ⌊y/x⌋₊ ∧ ⌊y/x⌋₊ ≤ k+1 := by
  intro k
  have h₀ : 0 < x := zero_lt_one.trans_le h.1
  have h₁ := h.2.2.1
  have h₂ : k*(bin D x+1) ≤ bin D y := Nat.div_mul_le_self _ _
  have h₃ : bin D y < (k+1)*(bin D x+1) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  have hp : 0 < (D:ℝ)^8 := by positivity
  have hlow : k ≤ ⌊y/x⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ h₀]
    apply le_of_mul_le_mul_left _ hp
    have hb : (k:ℝ)*(bin D x+1) ≤ bin D y := by exact_mod_cast h₂
    linarith [(bins D h₁).1,
      mul_le_mul_of_nonneg_left (bins D h₀.le).2.le (Nat.cast_nonneg (α:=ℝ) k)]
  have hle : k+1 ≤ bin D x := by
    apply le_trans _ (scale_bounds h).1
    have hsmall : D^2 < D^8 := Nat.pow_lt_pow_right (by omega) (by decide)
    exact Nat.succ_le_of_lt ((hlow.trans h.bound).trans_lt hsmall)
  have h₄ : bin D y+1 ≤ (k+2)*bin D x := by nlinarith
  have h₄' : (bin D y:ℝ)+1 ≤ (k+2)*(bin D x:ℝ) := by exact_mod_cast h₄
  refine ⟨hlow,Nat.le_of_lt_succ ?_⟩
  rw [Nat.floor_lt (div_nonneg h₁ h₀.le),div_lt_iff₀ h₀]
  push_cast
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith [(bins D h₁).2,mul_le_mul_of_nonneg_left (bins D h₀.le).1
    (show 0 ≤ (k:ℝ)+2 by positivity)]

theorem Check.correct (hD : 16 ≤ D) (h : Check D f) : IntegralTable D f := by
  have hcell (u v : ℝ) (h' : Quot D u v) :=
    h (bin D u) (bin_lt hD h'.box.1 h'.box.2.1)
      (bin D v) (bin_lt hD h'.box.2.2.1 h'.box.2.2.2)
      (scale_bounds h').1 (scale_bounds h').2.1 (scale_bounds h').2.2
  constructor
  · intro x y hn
    have hm : bin D y ≤ bin D x := Nat.floor_mono
      (mul_le_mul_of_nonneg_left hn.2.2.2 (by positivity))
    exact Rows.short hD hn.quot.box.1 hn.2.2.1 ((hcell x y hn.quot).1 hm)
  · intro x y hq
    have he : f (5*index D x y+4) = bin D y/(bin D x+1) := (hcell x y hq).2
    dsimp only
    rw [he]
    exact divide hD hq

end ShortGCD.Deterministic.Table
