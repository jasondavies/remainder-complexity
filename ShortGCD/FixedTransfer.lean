module

public import ShortGCD.FixedPath

@[expose] public section

/-! # Compactness transfer to integer paths

Only the real paths on irrational inputs need to be supplied. A punctured
neighborhood of each rational input is handled by ordinary Euclid.
-/

noncomputable section

namespace ShortGCD.FixedRegister

open Finset
open scoped Topology
open Filter

variable {w p a b : ℕ} {t s : ℝ}

private theorem card_pair_lt (hw : 3 ≤ w) (x y : ℝ) :
    #({x,y} : Finset ℝ) < w := by
  have h := Finset.card_insert_le x ({y} : Finset ℝ)
  rw [card_singleton] at h
  exact lt_of_le_of_lt h hw


/-- One ordinary Euclidean step zooms in on a smaller ratio. -/
theorem Efficient.prepend (hw : 3 ≤ w) (hs : 0 < s) (hs1 : s ≤ 1) (q : ℕ)
    (hf : 0 ≤ (1-q*s)/s) (hf1 : (1-q*s)/s < 1)
    (h : Efficient w (2*p) ((1-q*s)/s)) : Efficient w p s := by
  obtain ⟨k,z,hk,hz,hb⟩ := h
  have he : s * ((1-q*s)/s) = 1-q*s := mul_div_cancel₀ _ hs.ne'
  have step : Path w {1,s} 1 {s,1-q*s} := by
    refine Path.one (card_pair_lt hw _ _) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self s)) q rfl
      (by simpa using (le_div_iff₀ hs).mp hf)
      (by simpa using (div_lt_iff₀ hs).mp hf1) ?_
    intro u hu
    simp only [mem_insert, mem_singleton] at hu ⊢
    tauto
  have hscale := hk.scale hs
  simp only [image_insert, image_singleton, mul_one, he] at hscale
  refine ⟨1+k,s*z,step.trans hscale,mul_pos hs hz,?_⟩
  refine lt_of_le_of_lt ?_ hb
  apply mul_le_mul (mul_le_of_le_one_left hz.le hs1) _ (by positivity) hz.le
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith [Nat.zero_le (p*k)]

private def Near (w p : ℕ) (t : ℝ) : Prop :=
  ∀ᶠ s : ℝ in 𝓝 t, s ∈ Set.Icc (0 : ℝ) 1 → s ≠ t → Efficient w p s

private theorem near_zero (w p : ℕ) : Near w p 0 := by
  have hg : ∀ᶠ s in 𝓝 (0:ℝ), s * 2^(p*(0+1)) < 1 :=
    (continuousAt_id.mul_const _).eventually_lt continuousAt_const (by simp)
  filter_upwards [hg] with s hs hs' hne
  exact ⟨0,s,.drop (by simp),lt_of_le_of_ne hs'.1 (Ne.symm hne),hs⟩

private theorem near_exact (hw : 3 ≤ w) (ht : 0 < t) (q : ℕ) (he : q*t = 1)
    (p : ℕ) : Near w p t := by
  have hq : 0 < q := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he
  have c1 : ContinuousAt (fun s : ℝ => 1 - q*s) t := by fun_prop
  have c2 : ContinuousAt (fun s : ℝ => q*s - 1) t := by fun_prop
  have hf : ∀ᶠ s : ℝ in 𝓝 t, 1 - q*s < s :=
    c1.eventually_lt continuousAt_id (by simpa [he] using ht)
  have hg : ∀ᶠ s : ℝ in 𝓝 t, q*s - 1 < s - (q*s-1) :=
    c2.eventually_lt (continuousAt_id.sub c2) (by simpa [he] using ht)
  have h₁ : ∀ᶠ s : ℝ in 𝓝 t, (1 - q*s)*2^(p*(1+1)) < 1 :=
    (c1.mul_const _).eventually_lt continuousAt_const (by simp [he])
  have h₂ : ∀ᶠ s : ℝ in 𝓝 t, (q*s-1)*2^(p*((1+1)+1)) < 1 :=
    (c2.mul_const _).eventually_lt continuousAt_const (by simp [he])
  filter_upwards [hf,hg,h₁,h₂] with s hs₁ hs₂ h1 h2 _ hne
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have hp : 0 < 1 - q*s := sub_pos.mpr (he ▸ mul_lt_mul_of_pos_left hlt (by positivity : (0:ℝ) < q))
    refine ⟨1,1-q*s,?_,hp,h1⟩
    exact Path.one (card_pair_lt hw _ _) (by simp : (1:ℝ) ∈ ({1,s} : Finset ℝ))
      (by simp : s ∈ ({1,s} : Finset ℝ)) q rfl hp.le hs₁ (by simp)
  · have hp : 0 < q*s - 1 := sub_pos.mpr (he ▸ mul_lt_mul_of_pos_left hlt (by positivity : (0:ℝ) < q))
    have he' : s - (q*s-1) = 1 - ↑(q-1)*s := by
      rw [Nat.cast_sub hq]
      push_cast
      ring
    have step : Path w {1,s} 1 {s,s-(q*s-1)} := by
      refine Path.one (card_pair_lt hw _ _) (mem_insert_self _ _)
        (mem_insert_of_mem (mem_singleton_self s)) (q-1) he' (hp.le.trans hs₂.le)
        (sub_lt_self _ hp) ?_
      intro u hu
      simp only [mem_insert,mem_singleton] at hu ⊢
      tauto
    refine ⟨1+1,q*s-1,step.trans ?_,hp,h2⟩
    exact Path.one (card_pair_lt hw _ _) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_singleton_self _)) 1 (by simp) hp.le hs₂ (by simp)


private theorem near_rational (hw : 3 ≤ w) (ha : 0 < a) (b p : ℕ) (hba : b ≤ a) :
    Near w p ((b : ℝ)/a) := by
  induction a using Nat.strong_induction_on generalizing b p with
  | h a ih =>
    by_cases hb : b = 0
    · subst b; simpa using near_zero w p
    let q := a / b
    let t : ℝ := (b : ℝ) / a
    have ht : 0 < t := by unfold t; positivity
    have ea : (a:ℝ) = ↑(a%b) + (q:ℝ)*b := by
      exact_mod_cast (show a = a%b + q*b by rw [mul_comm]; exact (Nat.mod_add_div a b).symm)
    by_cases he : a % b = 0
    · apply near_exact hw ht q
      rw [he] at ea
      push_cast at ea
      unfold t
      rw [← mul_div_assoc, div_eq_iff (by positivity)]
      linarith
    let f : ℝ → ℝ := fun u => (1 - q*u)/u
    have hft : f t = (↑(a%b) : ℝ) / b := by
      unfold f t
      field_simp
      linarith
    have hc : ContinuousAt f t := by unfold f; fun_prop (disch := exact ht.ne')
    have h₀ : 0 < f t := by rw [hft]; positivity
    have h₁ : f t < 1 := by
      rw [hft,div_lt_one (by positivity)]
      exact_mod_cast Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have hsmall : b < a := lt_of_le_of_ne hba (by intro h; exact he (by rw [h,Nat.mod_self]))
    have hh : Near w (2*p) (f t) := by
      rw [hft]
      exact ih b hsmall (Nat.pos_of_ne_zero hb) (a%b) (2*p) (Nat.mod_lt _ (Nat.pos_of_ne_zero hb)).le
    have hpos : ∀ᶠ u in 𝓝 t, 0 < u := lt_mem_nhds ht
    unfold Near at hh ⊢
    filter_upwards [hc.eventually hh,hpos, continuousAt_const.eventually_lt hc h₀,
      hc.eventually_lt continuousAt_const h₁] with u hu hu₀ hf₀ hf₁ hu₁ hne
    apply Efficient.prepend hw hu₀ hu₁.2 q hf₀.le hf₁
    apply hu ⟨hf₀.le,hf₁.le⟩
    intro heq
    apply hne
    unfold f at heq
    rw [div_eq_div_iff hu₀.ne' ht.ne'] at heq
    change u = t
    linarith


private theorem represent (ht : t ∈ Set.Icc (0:ℝ) 1) (hir : ¬ Irrational t) :
    ∃ a b : ℕ, 0 < a ∧ b ≤ a ∧ t = (b : ℝ)/a := by
  obtain ⟨q,rfl⟩ := not_not.mp (show ¬ ¬ t ∈ Set.range Rat.cast from hir)
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp ht.1)
  have he : (q : ℝ) = q.num.toNat / (q.den : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hn).symm
  refine ⟨q.den,q.num.toNat,q.den_pos,?_,he⟩
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have h := ht.2
  rw [he, div_le_one hd] at h
  exact_mod_cast h

/-- The exceptional set is finite for each prescribed rate. -/
theorem finite_bad (hw : 3 ≤ w) (p : ℕ)
    (h : ∀ t : ℝ, t ∈ Set.Ioo (0:ℝ) 1 → Irrational t → Efficient w p t) :
    {t | t ∈ Set.Icc (0:ℝ) 1 ∧ ¬ Efficient w p t}.Finite := by
  by_contra hi
  obtain ⟨t,ht,ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi isCompact_Icc
    (fun _ h' => h'.1)
  have hn : Near w p t := by
    by_cases hir : Irrational t
    · have ht' : t ∈ Set.Ioo (0:ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm hir.ne_zero),lt_of_le_of_ne ht.2 hir.ne_one⟩
      exact (Efficient.interior hir (h _ ht' hir)).mono fun _ h' _ _ => h'
    · obtain ⟨a,b,hp,hba,rfl⟩ := represent ht hir
      exact near_rational hw hp b p hba
  obtain ⟨u,⟨hu,hu'⟩,hne⟩ := accPt_iff_nhds.mp ha _ (show
    {s | s ∈ Set.Icc (0:ℝ) 1 → s ≠ t → Efficient w p s} ∈ 𝓝 t from hn)
  exact hu'.2 (hu hu'.1 hne)

private theorem ratio_gcd_bound (ha : 0 < a) (hs : (b:ℝ)/a = (t : ℝ))
    {A B : ℕ} (hA : 0 < A) (ht : t = (B : ℝ)/A) : a ≤ A * Nat.gcd a b := by
  rw [ht] at hs
  have e : b*A = B*a := by
    exact_mod_cast (div_eq_div_iff (by positivity : (a:ℝ) ≠ 0)
      (by positivity : (A:ℝ) ≠ 0)).mp hs
  have hd : a ∣ A * Nat.gcd a b := by
    rw [← Nat.gcd_mul_left]
    apply Nat.dvd_gcd (dvd_mul_left _ _)
    rw [mul_comm A b,e]
    exact dvd_mul_left _ _
  exact Nat.le_of_dvd (by exact Nat.mul_pos hA (Nat.gcd_pos_of_pos_left b ha)) hd


/-- Uniformity in the integer pair for each requested rate. -/
def PairEfficient (w p R : ℕ) : Prop :=
  ∀ x y : ℕ, 0 < y → y < x → R * Nat.gcd x y < x →
    ∃ (k z : ℕ), Path w {(x:ℝ), (y:ℝ)} k {(z:ℝ)} ∧ 0 < z ∧ z * 2^(p*(k+1)) < x

theorem compactness (hw : 3 ≤ w) (p : ℕ)
    (h : ∀ t : ℝ, t ∈ Set.Ioo (0:ℝ) 1 → Irrational t → Efficient w p t) :
    ∃ R, 0 < R ∧ PairEfficient w p R := by
  let D := {t | t ∈ Set.Icc (0:ℝ) 1 ∧ ¬ Efficient w p t}
  have hex : ∀ t ∈ D, ∃ A B : ℕ, 0 < A ∧ B ≤ A ∧ t = (B:ℝ)/A := by
    intro t ht
    apply represent ht.1
    intro hir
    exact ht.2 (h t ⟨lt_of_le_of_ne ht.1.1 (Ne.symm hir.ne_zero),
      lt_of_le_of_ne ht.1.2 hir.ne_one⟩ hir)
  choose! A B hA _ hAB using hex
  obtain ⟨R,hR⟩ := ((finite_bad hw p h).image A).exists_le
  refine ⟨R+1,by omega,?_⟩
  intro x y hy hyx hg
  have hx := hy.trans hyx
  have hp : (0:ℝ) < x := by exact_mod_cast hx
  let t : ℝ := (y:ℝ)/x
  have ht : t ∈ Set.Icc (0:ℝ) 1 := by
    unfold t
    exact ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast hyx.le)⟩
  have he : Efficient w p t := by
    by_contra hn
    have hd : t ∈ D := ⟨ht, hn⟩
    have hle : A t ≤ R := hR _ (Set.mem_image_of_mem A hd)
    have hb := ratio_gcd_bound hx (b := y) rfl (hA t hd) (hAB t hd)
    exact hg.not_ge (hb.trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨k,z,hk,hz,hsmall⟩ := he
  have hxs : (x:ℝ)*t = y := mul_div_cancel₀ _ hp.ne'
  have hpath := hk.scale hp
  simp only [image_insert,image_singleton,mul_one,hxs] at hpath
  obtain ⟨g,hg',_⟩ := hpath.compute (by omega)
  rw [← hg'] at hpath
  refine ⟨k,g,hpath,?_,?_⟩
  · exact_mod_cast (show (0:ℝ) < g by rw [hg']; exact mul_pos hp hz)
  · have hmul := mul_lt_mul_of_pos_left hsmall hp
    rw [← mul_assoc,← hg',mul_one] at hmul
    exact_mod_cast hmul

end ShortGCD.FixedRegister
