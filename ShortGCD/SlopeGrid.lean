module

public import ShortGCD.SlopeCover
public import ShortGCD.SlopeBridge

@[expose] public section

/-! # Counting exceptional numerators on a single rational grid -/

namespace ShortGCD.Slope
open Real Finset
noncomputable section

variable {a b m i k : ℕ} {B M C Z : ℝ} {x : Row}

def grid (a : ℕ) := Ico 1 a

/-- The two exceptional events use this same narrow strip, at different scales. -/
def strip (a : ℕ) (B M : ℝ) (x : Row) : Finset ℕ :=
  (grid a).filter fun b => 1 ≤ D x ∧ 0 ≤ val ((b:ℝ)/a) x ∧
    B*M*val ((b:ℝ)/a) x ≤ D x

lemma strip_diff (ha : (0:ℝ) < a) (hB : 0 < B) (hM : 0 < M)
    {b c : ℕ} (hb : b ∈ strip a B M x) (hc : c ∈ strip a B M x) :
    B*M*((b:ℝ)-c) ≤ a := by
  obtain ⟨_,hd,hv,he⟩ := mem_filter.mp hb
  obtain ⟨_,_,hw,hf⟩ := mem_filter.mp hc
  have hp := mul_pos hB hM
  have h : B*M*|val ((b:ℝ)/a) x - val ((c:ℝ)/a) x| ≤ D x := by
    rw [← abs_of_pos hp, ← abs_mul, mul_sub, abs_le]
    constructor <;> nlinarith
  rw [abs_change, ← sub_div, abs_div, abs_of_pos ha, ← mul_div_assoc, ← mul_div_assoc,
    div_le_iff₀ ha] at h
  apply le_of_mul_le_mul_left _ (by linarith : 0 < D x)
  calc _ ≤ D x * (B*M*|(b:ℝ)-c|) := by gcongr; exact le_abs_self _
       _ = B*M*(D x*|(b:ℝ)-c|) := by ring
       _ ≤ _ := h

lemma strip_card (ha : (0:ℝ) < a) (hB : 0 < B) (hM : 0 < M) (hm : B*M ≤ a) (x : Row) :
    B*M*((strip a B M x).card : ℝ) ≤ 2*a := by
  let F := strip a B M x
  by_cases h : F.Nonempty
  · have hi := F.max'_mem h
    have lo := F.min'_mem h
    have hsub : F ⊆ Icc (F.min' h) (F.max' h) := fun z hz =>
      mem_Icc.mpr ⟨min'_le F z hz, le_max' F z hz⟩
    have he := card_le_card hsub
    rw [Nat.card_Icc] at he
    have hle := min'_le F _ hi
    have hr : (F.card:ℝ) + F.min' h ≤ (F.max' h:ℝ)+1 := by
      exact_mod_cast (show F.card + F.min' h ≤ F.max' h+1 by omega)
    change B*M*(F.card:ℝ) ≤ _
    have hg := strip_diff ha hB hM (x := x) hi lo
    linarith [mul_le_mul_of_nonneg_left hr (mul_pos hB hM).le]
  · rw [show strip a B M x = ∅ from not_nonempty_iff_eq_empty.mp h]
    simp [ha.le]

lemma weighted_union {α : Type} (U : Finset α) (f : α → Finset ℕ)
    (hB : 0 < B) (h : ∀ i ∈ U, B*((f i).card:ℝ) ≤ C) :
    B*((U.biUnion f).card:ℝ) ≤ U.card * C := by
  calc B*((U.biUnion f).card:ℝ) ≤ B * ((∑ i ∈ U, (f i).card : ℕ) : ℝ) := by
          gcongr
          exact card_biUnion_le
       _ = ∑ i ∈ U, B * ((f i).card:ℝ) := by rw [Nat.cast_sum,mul_sum]
       _ ≤ ∑ _i ∈ U, C := sum_le_sum h
       _ = _ := by simp

lemma cover_card (ha : (0:ℝ) < a) (hB : 0 < B) (hM : 0 < M) (hm : B*M ≤ a)
    (U : Finset Row) (hu : (U.card:ℝ) ≤ M*C) :
    B*((U.biUnion (strip a B M)).card:ℝ) ≤ C*(2*a) := by
  have he := weighted_union U (strip a B M) (mul_pos hB hM)
    (fun x _ => strip_card ha hB hM hm x)
  apply le_of_mul_le_mul_left _ hM
  linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ (2:ℝ)*a by positivity)]

def square (m : ℕ) : Finset Row :=
  Icc (-(2*m:ℤ)) (2*m:ℤ) ×ˢ Icc (-(2*m:ℤ)) (2*m:ℤ)

lemma square_card (hm : 1 ≤ m) : ((square m).card:ℝ) ≤ (m:ℝ)^2*25 := by
  have he : (square m).card ≤ m^2*25 := by
    rw [square,card_product,Int.card_Icc]
    have : (2*(m:ℤ)+1- -(2*m)).toNat ≤ 5*m := by omega
    nlinarith [Nat.mul_self_le_mul_self this]
  exact_mod_cast he

lemma mem_square {t : ℝ} (hm : 1 ≤ m) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : D x < 2*m) (hv : 0 ≤ val t x) (hl : val t x < 1) : x ∈ square m := by
  have hw := abs_lt.mp hd
  have hu := (show (1:ℝ) ≤ m by exact_mod_cast hm)
  have hd' : -(2*(m:ℤ)) < x.2 ∧ x.2 < 2*(m:ℤ) := by exact_mod_cast hw
  have hv' : (-(2*(m:ℝ)) ≤ (x.1:ℝ)) ∧ (x.1:ℝ) < 2*m+1 := by
    unfold val at hv hl
    constructor <;> nlinarith [hw.1,hw.2]
  have he : -(2*(m:ℤ)) ≤ x.1 ∧ x.1 < 2*(m:ℤ)+1 := by exact_mod_cast hv'
  simp only [square,mem_product,mem_Icc]
  omega

def pool (m k : ℕ) := (range (2*m)).biUnion fun i => outputs (2*m) i k
def factor (k : ℕ) := branching k ^ (k+1) * (k+3)

lemma pool_card (m k : ℕ) : ((pool m k).card:ℝ) ≤ m * (2 * (factor k:ℝ)) := by
  have he : (pool m k).card ≤ m*(2*factor k) := by
    rw [← Nat.mul_assoc,Nat.mul_comm m 2]
    apply (card_biUnion_le_card_mul _ _ (factor k) (fun i _ => outputs_card _ i k)).trans
    simp
  exact_mod_cast he

def layer (a k : ℕ) (B : ℝ) (m : ℕ) : Finset ℕ :=
  (square m).biUnion (strip a B ((m:ℝ)^2)) ∪ (pool m k).biUnion (strip a B m)

lemma layer_card (ha : (0:ℝ) < a) (hB : 0 < B) (hm : 1 ≤ m)
    (h : B*(m:ℝ)^2 ≤ a) (k : ℕ) :
    B*((layer a k B m).card:ℝ) ≤ (50+4*(factor k:ℝ))*a := by
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have he := cover_card ha hB (by positivity) h _ (square_card hm)
  have hma : B*m ≤ a := (mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ (m:ℝ)^2 by nlinarith) hB.le).trans h
  have hl := cover_card ha hB hm0 hma _ (pool_card m k)
  unfold layer
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_union_le _ _)) hB.le).trans
  rw [Nat.cast_add]
  linarith


def scales (a : ℕ) (Z : ℝ) :=
  (range (Nat.log 2 a + 1)).filter fun i => (2:ℝ)^i ≤ Z

def exceptional (a k : ℕ) (B Z : ℝ) :=
  (scales a Z).biUnion fun i => layer a k B (2^i)

lemma scale_exists {R : ℝ} (hR : 1 ≤ R) (hu : R ≤ Z) (hz : Z ≤ a) :
    ∃ i ∈ scales a Z, ((2^i:ℕ):ℝ) ≤ R ∧ R < 2*((2^i:ℕ):ℝ) := by
  obtain ⟨i,h1,h2⟩ := exists_nat_pow_near hR (by norm_num : (1:ℝ) < 2)
  have he := h1.trans hu
  have hi : 2^i ≤ a := by exact_mod_cast he.trans hz
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hi
  refine ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩,by simpa using h1,?_⟩
  simpa [pow_succ, mul_comm] using h2

lemma regular_off (hg : b ∈ grid a) (hB : 1 ≤ B) (hZ : Z ≤ a)
    (h : b ∉ exceptional a k B Z) : Regular ((b:ℝ)/a) B Z := by
  intro x hd hu hv
  by_contra! hl
  obtain ⟨i,hi,h1,h2⟩ := scale_exists hd hu hZ
  let m := 2^i
  have hm : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
  have ha : (0:ℝ) < a := by exact_mod_cast (show 0 < a by
    have := mem_Ico.mp hg
    omega)
  have ht : (b:ℝ)/a ≤ 1 := (div_le_one ha).mpr (by exact_mod_cast (mem_Ico.mp hg).2.le)
  have hl' : val ((b:ℝ)/a) x < 1 := by nlinarith [one_le_mul_of_one_le_of_one_le hB hd]
  apply h
  refine mem_biUnion.mpr ⟨i,hi,mem_union_left _ (mem_biUnion.mpr
    ⟨x,mem_square hm (by positivity) ht h2 hv hl',mem_filter.mpr ⟨hg,hd,hv,?_⟩⟩)⟩
  calc B*(m:ℝ)^2*val ((b:ℝ)/a) x ≤ B*D x*val ((b:ℝ)/a) x*D x := by
         rw [show B*D x*val ((b:ℝ)/a) x*D x = B*(D x)^2*val ((b:ℝ)/a) x by ring]
         gcongr
       _ ≤ D x := mul_le_of_le_one_left (D_nonneg x) hl.le

lemma controlled_off (hg : b ∈ grid a) (hB : 1 ≤ B) (hZ : Z ≤ a)
    (h : b ∉ exceptional a k B Z) : Controlled ((b:ℝ)/a) B Z k := by
  intro n hn S hs P hp hu cap x hx y hy q c hd
  by_contra! hl
  obtain ⟨i,hi,h1,h2⟩ := scale_exists hp hu hZ
  let m : ℕ := 2^i
  let t := (b:ℝ)/a
  have hlt : b < a := (mem_Ico.mp hg).2
  have ha : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have ht : t < 1 := (div_lt_one ha).mpr (by exact_mod_cast hlt)
  have ht0 : 0 < t := div_pos (by exact_mod_cast (mem_Ico.mp hg).1) ha
  let j := ⌊(↑(2*m) : ℝ)*t⌋₊
  have hj : j < 2*m := (Nat.floor_lt (by positivity)).mpr (by
    have hm : 0 < m := by unfold m; positivity
    exact mul_lt_of_lt_one_right (by positivity) ht)
  have hcell : Cell (2*m) j t := ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have hP : P ≤ ((2*m:ℕ):ℝ) := by push_cast; exact h2.le
  have hc := cap.mono (hs.pos ht0) hP
  have hc' : Allowed (2*m) j t x y q := ⟨hcell,c,hc y hy,
    hd.trans (mul_le_mul_of_nonneg_right hP c.divisor.le)⟩
  have hz : out x y q ∈ pool m k :=
    mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_outputs hs hn hc hx hy hc'⟩
  apply h
  refine mem_biUnion.mpr ⟨i,hi,mem_union_right _ (mem_biUnion.mpr
    ⟨_,hz,mem_filter.mpr ⟨hg,D_lower c.pos c.small,c.pos.le,?_⟩⟩)⟩
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
    (by linarith : 0 ≤ B)) c.pos.le) hl.le

/-- A finite bound directly for the exceptional set of the original G. -/
theorem card_short {A K : ℝ} (a k : ℕ) (ha : 0 < a) (hA : 2 ≤ A)
    (hk : ceiling A k 2 ≤ K) (hz : 2*exp K*exp K ≤ Z) (hsize : exp A*Z^2 ≤ a) :
    exp A * (((grid a).filter fun b => G a b ≤ k).card:ℝ) ≤
      (Nat.log 2 a + (1:ℝ)) * (50+4*(factor k:ℝ)) * a := by
  have hB : 1 ≤ exp A := one_le_exp_iff.mpr (by linarith)
  have hk0 : 0 ≤ K := by
    have h : A ≤ K := (ceiling_lower (by linarith) _ _).trans hk
    linarith
  have hz1 : 1 ≤ Z := by nlinarith [one_le_exp_iff.mpr hk0]
  have hz' : Z ≤ a := by nlinarith [mul_le_mul_of_nonneg_right hB (sq_nonneg Z)]
  have hsub : ((grid a).filter fun b => G a b ≤ k) ⊆ exceptional a k (exp A) Z := by
    intro b hb
    obtain ⟨hg,hle⟩ := mem_filter.mp hb
    by_contra h
    obtain ⟨hb,hba⟩ := mem_Ico.mp hg
    have g : Good ((b:ℝ)/a) A Z K k := ⟨div_pos (by exact_mod_cast hb) (by exact_mod_cast ha),
      hA,hk,hz,regular_off hg hB hz' h,controlled_off hg hB hz' h⟩
    exact (g.lt_G hb hba).not_ge hle
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) (exp_pos A).le).trans
  have hh (i) (hi : i ∈ scales a Z) :=
    layer_card (by exact_mod_cast ha : (0:ℝ) < a) (exp_pos A)
      (Nat.one_le_pow i 2 (by decide)) (le_trans (by
        push_cast
        have hm := (mem_filter.mp hi).2
        gcongr) hsize) k
  apply (weighted_union _ _ (exp_pos A) hh).trans
  have hcard : (scales a Z).card ≤ Nat.log 2 a + 1 := (card_filter_le _ _).trans_eq (card_range _)
  rw [mul_assoc]
  gcongr
  exact_mod_cast hcard

end
end ShortGCD.Slope
