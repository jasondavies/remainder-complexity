module

public import ShortGCD.Recent.Slots

@[expose] public section

/-! # Strict descent using the three most recent values
-/

noncomputable section

namespace ShortGCD.Recent

open Finset hiding val
open Real Slope
open scoped Classical

variable {a b n h i j x y : ℕ}

/-- h,i,j are the last three values, with the first input repeated
initially. A step need not divide either value by the latest one. -/
inductive Triple (a b : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | init (hb : b ∈ grid a) : Triple a b 0 a a b
  | more {n h i j x y : ℕ} (prev : Triple a b n h i j)
      (hx : x = h ∨ x = i ∨ x = j) (hy : y = h ∨ y = i ∨ y = j)
      (hp : 0 < x%y) (hu : x%y < j) :
      Triple a b (n+1) i j (x%y)

lemma Triple.order (h' : Triple a b n h i j) :
    0 < j ∧ j < i ∧ i ≤ h ∧ h ≤ a := by
  induction h' with
  | init hb =>
    obtain ⟨hb₁,hb₂⟩ := mem_Ico.mp hb
    exact ⟨hb₁,hb₂,le_rfl,le_rfl⟩
  | more _ _ _ hp hu ih => exact ⟨hp,hu,ih.2.1.le,ih.2.2.1.trans ih.2.2.2⟩

def dist (a b : ℕ) := -log (atGrid a b)

lemma dist_anti (ha : 0 < a) (hj : 0 < j) (he : j ≤ i) :
    dist a i ≤ dist a j := by
  apply neg_le_neg
  apply log_le_log (by unfold atGrid; positivity)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (Nat.cast_nonneg _)

lemma quotient_le (ha : 0 < a) (hj : 0 < j) (hx : x ≤ h) (hy : j ≤ y)
    (hq : 1 ≤ x/y) : toll 1 (x/y:ℕ) ≤ dist a j - dist a h := by
  have he : x/y*j ≤ h := (Nat.mul_le_mul_left _ hy).trans ((Nat.div_mul_le_self ..).trans hx)
  have : 0 < h := (Nat.mul_pos hq hj).trans_le he
  rw [toll,mul_one,Int.cast_natCast,dist,dist,neg_sub_neg,←log_div
    (by unfold atGrid; positivity) (by unfold atGrid; positivity)]
  apply log_le_log (by positivity)
  unfold atGrid
  rw [div_div_div_cancel_right₀ (by positivity : (a:ℝ) ≠ 0),le_div_iff₀ (by positivity)]
  exact_mod_cast he

def locations (a b : ℕ) (u : Store 2) (x : ℕ) :=
  ∃ r, val (atGrid a b) (u r) = atGrid a x

def line (r s : Slot 2) : Layout 2 :=
  fun i => if i = 0 then some r else if i = 1 then some s else none

lemma line_fits {r s u₁ u₂ : Slot 2} {u : Store 2}
    (hv : val (atGrid a b) (u s) = atGrid a j)
    (hy : val (atGrid a b) (u u₂) = atGrid a y) (he : j ≤ y) :
    Fits (atGrid a b) 1 u (u₁,u₂,line r s) := by
  refine ⟨r,?_⟩
  rintro l hl ⟨k,hk⟩
  have hls : l = s := by
    change line r s k = some l at hk
    unfold line at hk
    split_ifs at hk <;> simp_all
  rw [hls,hv,one_mul]
  change atGrid a j ≤ val (atGrid a b) (u u₂)
  rw [hy]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr he) (Nat.cast_nonneg _)

lemma mod_eval {u : Store 2} {f : Layout 2} {r s : Slot 2}
    (hx : val (atGrid a b) (u r) = atGrid a x)
    (hy : val (atGrid a b) (u s) = atGrid a y) :
    val (atGrid a b) (outRow u (r,s,f) (x/y:ℕ)) = atGrid a (x%y) := by
  change val _ (residual (u r) (u s) _) = _
  rw [eval_residual,hx,hy,Int.cast_natCast]
  unfold atGrid
  rw [←mul_div_assoc,←sub_div]
  congr 1
  rw [sub_eq_iff_eq_add]
  exact_mod_cast (by rw [mul_comm (x/y)]; exact (Nat.mod_add_div x y).symm :
    x = x%y + x/y*y)

theorem Triple.simulate (h' : Triple a b n h i j) :
    ∃ u P L Γ, Trace 2 (atGrid a b) 0 0 n u P (atGrid a j) L Γ ∧
      locations a b u h ∧ locations a b u i ∧ locations a b u j ∧
      L ≤ dist a h + dist a i := by
  induction h' with
  | init hb =>
    obtain ⟨ht,hu,_⟩ := grid_info hb
    have ha := (mem_Ico.mp hb).2
    have hz : a ≠ 0 := by omega
    have hu' : locations a b (start 2) a := by
      refine ⟨0,?_⟩
      simp [start,val,atGrid,hz]
    refine ⟨_,_,_,_,.init ht hu,hu',hu',⟨1,?_⟩,?_⟩
    · simp [start,val]
    simp [dist,atGrid,hz]
  | @more n h i j x y prev hx hy hp hu ih =>
    obtain ⟨hj,hji,hih,hha⟩ := prev.order
    have ha : 0 < a := by omega
    have hxh : x ≤ h := by omega
    have hjy : j ≤ y := by omega
    have hy' := hj.trans_le hjy
    have hq : 1 ≤ x/y := by
      have : y ≤ x := le_of_not_gt (fun hxy => by rw [Nat.mod_eq_of_lt hxy] at hu; omega)
      simpa using (Nat.le_div_iff_mul_le hy').mpr (by simpa : 1*y ≤ x)
    obtain ⟨u,P,L,Γ,ht,hl₁,hl₂,hl₃,hL⟩ := ih
    have loc (z : ℕ) (hz : z = h ∨ z = i ∨ z = j) : locations a b u z := by
      rcases hz with rfl|rfl|rfl
      · exact hl₁
      · exact hl₂
      exact hl₃
    obtain ⟨r,hr⟩ := loc x hx
    obtain ⟨s,hs⟩ := loc y hy
    obtain ⟨c,hc⟩ := hl₂
    obtain ⟨e,he⟩ := hl₃
    let o : Op 2 := (r,s,line c e)
    have hm : val (atGrid a b) (outRow u o (x/y:ℕ)) = atGrid a (x%y) := mod_eval hr hs
    have hlt : atGrid a (x%y) < atGrid a j :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hu) (by positivity)
    have st : Step (atGrid a b) 1 u o (x/y:ℕ) := by
      refine ⟨by exact_mod_cast hq,?_,?_,le_rfl,line_fits he hs hjy⟩
      · rw [hm]
        unfold atGrid
        positivity
      rw [hm]
      change atGrid a (x%y) < val (atGrid a b) (u s)
      rw [hs]
      exact hlt.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjy) (Nat.cast_nonneg _))
    have hsum : L + toll 1 (x/y:ℕ) ≤ dist a i + dist a j := by
      linarith [quotient_le ha hj hxh hjy hq]
    have hb : L + toll 1 (x/y:ℕ) ≤ (2+0)*(-log (atGrid a j)) + 0 := by
      change L + _ ≤ (2+0)*dist a j + 0
      linarith [dist_anti ha hj hji.le]
    have hnew := ht.more st hb
    rw [hm,min_eq_right hlt.le] at hnew
    refine ⟨_,_,_,_,hnew,⟨0,?_⟩,⟨1,?_⟩,⟨2,?_⟩,hsum⟩
    · exact hc
    · exact he
    exact hm

theorem recent :
    ∃ C F : ℝ, 0 < C ∧ 0 < F ∧
      ∀ a : ℕ, 0 < a → ∀ B : ℝ, 0 ≤ B →
      ∃ S : Finset ℕ, (#S:ℝ)*exp B ≤ a*F ∧
        ∀ (b : ℕ), b ∈ grid a → b ∉ S →
          ∀ {n h i j}, Triple a b n h i j → log (a/(j:ℝ)) ≤ C * (B+(n+1)) := by
  obtain ⟨C,F,hc,hf,hh⟩ := slots (w:=2) (η:=0) (by decide) le_rfl (by norm_num)
  refine ⟨C,F,hc,hf,?_⟩
  intro a ha B hb
  obtain ⟨S,hs,hg⟩ := hh a ha B hb
  refine ⟨S,hs,?_⟩
  intro b ht hu n h i j hr
  obtain ⟨u,P,L,Γ,hl,_⟩ := hr.simulate
  have he := hg b ht hu le_rfl hl
  rw [atGrid, ←log_inv,inv_div,zero_add] at he
  exact he

end ShortGCD.Recent
