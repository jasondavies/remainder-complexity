module

public import ShortGCD.FixedTransfer
public import ShortGCD.TailRecursive

@[expose] public section

/-! # Serial use of the real path bound in a single register program -/

noncomputable section

namespace ShortGCD.FixedRegister

open Finset TailProgram
open scoped Topology
open Filter

variable {w p R a b g m : ℕ}

private theorem card_pair (x y : ℝ) :
    #({x,y} : Finset ℝ) ≤ 2 := by
  simpa using card_insert_le x ({y} : Finset ℝ)


/-- Euclid can clean up in at most K calls when the second input
is at most K times a common positive scale. -/
theorem gcd_path {K : ℕ} (hga : g ∣ a) (hgb : g ∣ b) (hb : b ≤ K*g) :
    Path 3 {(a:ℝ),(b:ℝ)} K {↑(Nat.gcd a b)} := by
  induction K generalizing a b with
  | zero =>
    have : b = 0 := by omega
    subst b
    simp
    exact .drop (by simp)
  | succ K ih =>
    by_cases h : b = 0
    · subst b
      rw [Nat.gcd_zero_right]
      exact (Path.drop (by simp)).cost (by omega)
    have hp : 0 < b := Nat.pos_of_ne_zero h
    have hd : g ∣ a%b := (Nat.dvd_mod_iff hgb).mpr hga
    have hl : a%b < b := Nat.mod_lt a hp
    have hx := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (Nat.dvd_sub hgb hd)
    have step : Path 3 {(a:ℝ),(b:ℝ)} 1 {(b:ℝ),↑(a%b)} := by
      apply (Path.cast_rem (by exact lt_of_le_of_lt (card_pair _ _) (by decide))
        (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hp).finish
      intro z hz
      simp only [mem_insert, mem_singleton] at hz ⊢
      tauto
    have hk : a%b ≤ K*g := by rw [Nat.succ_mul] at hb; omega
    have hpath := step.trans (ih hgb hd hk)
    rw [Nat.gcd_comm b (a%b), ← Nat.gcd_rec, Nat.gcd_comm b a, Nat.add_comm 1] at hpath
    exact hpath

/-- A long-lived dividend can be chosen from the original pair. -/
theorem select_original (ha : 0 < a) (hm : 0 < m) (hR : 0 < R)
    (hbig : R^2 * Nat.gcd a b < m) :
    ∃ X ∈ ({a,b} : Finset ℕ), 0 < X%m ∧ R * Nat.gcd m (X%m) < m := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hd : Nat.gcd (Nat.gcd m a) (Nat.gcd m b) ∣ Nat.gcd a b :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hl : Nat.lcm (Nat.gcd m a) (Nat.gcd m b) ∣ m :=
    Nat.lcm_dvd (Nat.gcd_dvd_left m a) (Nat.gcd_dvd_left m b)
  have hprod : Nat.gcd m a * Nat.gcd m b ≤ Nat.gcd a b * m := by
    rw [← Nat.gcd_mul_lcm]
    exact Nat.mul_le_mul (Nat.le_of_dvd hg hd) (Nat.le_of_dvd hm hl)
  have hsel : ∃ X ∈ ({a,b} : Finset ℕ), R * Nat.gcd m X < m := by
    by_cases ha : R * Nat.gcd m a < m
    · exact ⟨a,by simp,ha⟩
    refine ⟨b,by simp,?_⟩
    by_contra! hb
    have h := Nat.mul_le_mul (le_of_not_gt ha) hb
    apply (Nat.mul_lt_mul_of_pos_right hbig hm).not_ge
    refine h.trans ?_
    calc
      _ = R^2 * (Nat.gcd m a * Nat.gcd m b) := by ring
      _ ≤ _ := by rw [mul_assoc (R^2)]; exact Nat.mul_le_mul_left _ hprod
  obtain ⟨X,hX,h⟩ := hsel
  have he : Nat.gcd m (X%m) = Nat.gcd m X := by rw [Nat.gcd_comm, ← Nat.gcd_rec]
  refine ⟨X,hX,?_,by rwa [he]⟩
  by_contra! hu
  rw [← he, Nat.eq_zero_of_le_zero hu, Nat.gcd_zero_right] at h
  exact h.not_ge (Nat.le_mul_of_pos_left m hR)


abbrev triple (a b m : ℕ) : Finset ℝ := {(m:ℝ),(a:ℝ),(b:ℝ)}

theorem pair_step (hw : 3 ≤ w) (hR : 0 < R) (hp : PairEfficient w p R)
    (ha : 0 < a) (hm : 0 < m) (hd : Nat.gcd a b ∣ m) (hbig : R^2*Nat.gcd a b < m) :
    ∃ k z : ℕ, Path (w+2) (triple a b m) k (triple a b z) ∧
      Nat.gcd a b ∣ z ∧ 0 < z ∧ z * 2^(p*k) < m := by
  obtain ⟨X,hX,hx,hX'⟩ := select_original ha hm hR hbig
  have hmem : (X:ℝ) ∈ triple a b m := by
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl|rfl <;> simp [triple]
  have hXg : Nat.gcd a b ∣ X := by
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl|rfl
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _
  obtain ⟨k,z,h,hz,hcost⟩ := hp m (X%m) hx (Nat.mod_lt _ hm) hX'
  have hd' : Nat.gcd a b ∣ z := by
    obtain ⟨g,hg,_,_,hr⟩ := h.compute (by omega)
    have hg' : g = z := by exact_mod_cast hg
    subst g
    apply hr.dvd
    intro i
    simp only [inputs]
    split
    · exact (Nat.dvd_mod_iff hd).mpr hXg
    · exact hd
  refine ⟨k+1,z,?_,hd',hz,hcost⟩
  have hh := h.retain {(a:ℝ),(b:ℝ)}
  have hcard : #(triple a b m) < w+2 := by
    have h' := card_insert_le (m:ℝ) ({(a:ℝ),(b:ℝ)} : Finset ℝ)
    unfold triple
    have hc := card_pair a b
    omega
  have hh' := Path.cast_rem hcard hmem (mem_insert_self _ _) hm
  rw [Nat.add_comm k]
  apply hh'.trans
  apply (hh.width (Nat.add_le_add_left (card_pair _ _) w)).start
  intro v hv
  simp only [triple,mem_union,mem_insert,mem_singleton] at hv ⊢
  tauto

private theorem cleanup (hw : 3 ≤ w) (hm : 0 < m) (hd : Nat.gcd a b ∣ m)
    (hstop : m ≤ R^2 * Nat.gcd a b) :
    Path (w+2) (triple a b m) (2*R^2) {↑(Nat.gcd a b)} := by
  have he : Nat.gcd b (Nat.gcd a m) = Nat.gcd a b := by
    rw [← Nat.gcd_assoc, Nat.gcd_comm b a, Nat.gcd_eq_left hd]
  have h1 := (gcd_path (Nat.gcd_dvd_left a b) hd hstop).retain {(b:ℝ)}
  have h2 := gcd_path (Nat.gcd_dvd_right a b) (Nat.dvd_gcd (Nat.gcd_dvd_left a b) hd)
    ((Nat.gcd_le_right a hm).trans hstop)
  rw [he] at h2
  rw [two_mul]
  refine ((h1.width (show 3 + #({(b:ℝ)} : Finset ℝ) ≤ w+2 by simp; omega)).start ?_).trans
    ((h2.width (by omega)).start ?_)
  all_goals
    intro u hu
    simp only [triple,mem_union,mem_insert,mem_singleton] at hu ⊢
    tauto

theorem serial (hw : 3 ≤ w) (hR : 0 < R) (hp : PairEfficient w p R)
    (ha : 0 < a) (hm : 0 < m) (hd : Nat.gcd a b ∣ m) :
    ∃ k : ℕ, Path (w+2) (triple a b m) (k+2*R^2) {↑(Nat.gcd a b)} ∧ Nat.gcd a b * 2^(p*k) ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hstop : m ≤ R^2 * Nat.gcd a b
    · exact ⟨0,by simpa using cleanup hw hm hd hstop,by simpa using Nat.le_of_dvd hm hd⟩
    obtain ⟨k,z,hpath,hz,hz',hk⟩ := pair_step hw hR hp ha hm hd (lt_of_not_ge hstop)
    have hlt : z < m := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hk
    obtain ⟨j,hj,hj'⟩ := ih z hlt hz' hz
    refine ⟨k+j,by rw [Nat.add_assoc]; exact hpath.trans hj,?_⟩
    rw [Nat.mul_add, pow_add, mul_comm (2^(p*k)), ← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ hj') hk.le


/-- Both final checks are charged. The variable part of the cost is
controlled by the smaller input after dividing out the common factor. -/
theorem executes_bound (hw : 3 ≤ w) (hR : 0 < R) (hp : PairEfficient w p R)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ k c : ℕ, TailSource.Executes (w+2) a b c (Nat.gcd a b) ∧ c ≤ k+2*R^2+2 ∧
      2^(p*k) ≤ min a b / Nat.gcd a b := by
  have hd : Nat.gcd a b ∣ min a b := by
    rcases min_choice a b with h|h <;> rw [h]
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _
  obtain ⟨k,h,hk⟩ := serial hw hR hp ha (lt_min ha hb) hd
  have h' := h.start (S:={(a:ℝ),(b:ℝ)}) (by
    rcases min_choice a b with e|e <;> simp [triple,e])
  have hbound := (Nat.le_div_iff_mul_le (Nat.gcd_pos_of_pos_left b ha)).mpr
    (show 2^(p*k) * Nat.gcd a b ≤ min a b by rwa [mul_comm])
  obtain ⟨z,hz,l,hl,hr⟩ := h'.compute (by omega)
  have hzg : z = Nat.gcd a b := by exact_mod_cast hz
  subst z
  refine ⟨k,l+2,(TailSource.executes_iff ..).mpr ?_,by omega,hbound⟩
  exact .checked hb hr (Nat.gcd_pos_of_pos_left b ha)
    (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b)) (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b))


/-- Uniform little-oh cost with the minimum-convergent-cost convention. -/
def Sublogarithmic (w : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℕ in atTop, ∀ b : ℕ, 0 < b → b ≤ a →
    ∃ c, TailSource.Executes w a b c (Nat.gcd a b) ∧ (c:ℝ) < ε * Real.logb 2 a

theorem sublogarithmic_of_pairs (hw : 3 ≤ w)
    (h : ∀ p : ℕ, ∃ R, 0 < R ∧ PairEfficient w p R) : Sublogarithmic (w+2) := by
  intro ε he
  obtain ⟨p,hp⟩ := exists_nat_gt (2 / ε)
  have hp0 : (0:ℝ) < p := (by positivity : (0:ℝ) < 2 / ε).trans hp
  have hpe := (div_lt_iff₀ he).mp hp
  obtain ⟨R,hR,hr⟩ := h p
  have ht : Tendsto (fun a : ℕ => Real.logb 2 a) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    ht.eventually (eventually_gt_atTop ((p:ℝ) * (2 * R^2 + 2)))] with a ha hlarge
  intro b hb _
  obtain ⟨k,c,hc,hc',hk⟩ := executes_bound hw hR hr (by omega : 0 < a) hb
  refine ⟨c,hc,?_⟩
  have hk' := hk.trans ((Nat.div_le_self _ _).trans (min_le_left _ _))
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity) (show (2:ℝ)^(p*k) ≤ a by exact_mod_cast hk')
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hlog
  push_cast at hlog
  have hc'' : (c:ℝ) ≤ k + 2 * (R:ℝ)^2 + 2 := by exact_mod_cast hc'
  have hpos : 0 < Real.logb 2 (a:ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < a))
  have hle := mul_le_mul_of_nonneg_left hc'' hp0.le
  apply lt_of_mul_lt_mul_left _ hp0.le
  nlinarith [mul_lt_mul_of_pos_right hpe hpos]

/-- The real efficiency condition implies a single bounded-width
nondeterministic program with uniform sublogarithmic cost. -/
theorem sublogarithmic_of_reals
    (h : ∀ t : ℝ, t ∈ Set.Ioo (0:ℝ) 1 → Irrational t → UnboundedRate w t) :
    Sublogarithmic (w+3+2) := by
  apply sublogarithmic_of_pairs (by omega)
  intro p
  exact compactness (by omega) p (fun t ht hi => (h t ht hi p).width (by omega))

/-- The same register count works for all rates, both for the bound and for
totality and correctness of the generated source. -/
theorem one_source_of_reals
    (h : ∀ t : ℝ, t ∈ Set.Ioo (0:ℝ) 1 → Irrational t → UnboundedRate w t) :
    ∃ W : ℕ, (∀ a b c z, TailSource.Executes W a b c z → z = Nat.gcd a b) ∧
      (∀ a b, ∃ c, TailSource.Executes W a b c (Nat.gcd a b)) ∧
      Sublogarithmic W :=
  ⟨w+3+2,fun _ _ _ _ => TailSource.executes_correct,
    TailSource.executes_total (by omega),sublogarithmic_of_reals h⟩

end ShortGCD.FixedRegister
