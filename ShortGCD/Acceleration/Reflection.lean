module

public import ShortGCD.Acceleration.Bins

@[expose] public section

/-! # Reflecting widely spaced distances

Take two large distances U and V. The expressions (U-d) % V and
(U-d) % (V-x) create pairs in a short interval, with a common
step equal to a multiple of x.
-/

noncomputable section

namespace ShortGCD.Acceleration

open Finset Deterministic.Initialization
open scoped Classical

variable {T A : Finset ℕ} {S : ℕ → Prop} {x y z u v w n H b d G q m M X t : ℕ}

def Lacunary (T : Finset ℕ) :=
  ∀ x ∈ T, ∀ y ∈ T, x < y → 128*x ≤ y

theorem Lacunary.subset (h : Lacunary T) (ha : A ⊆ T) :
    Lacunary A := fun _ hx _ hy => h _ (ha hx) _ (ha hy)

theorem Lacunary.two (h : Lacunary T) (hc : n+2 ≤ #T) :
    ∃ u ∈ T, ∃ v ∈ T, 128*v ≤ u ∧
      ∃ A ⊆ T, n ≤ #A ∧ ∀ z ∈ A, 128*z ≤ v := by
  let u := T.max' (card_pos.mp (by omega))
  have hu : u ∈ T := max'_mem ..
  let B := T.erase u
  have hb : #B = #T - 1 := card_erase_of_mem hu
  let v := B.max' (card_pos.mp (by omega))
  have hv : v ∈ B := max'_mem ..
  have hs : B ⊆ T := erase_subset ..
  have hv' : v < u := lt_of_le_of_ne (le_max' T v (hs hv)) (mem_erase.mp hv).1
  refine ⟨u,hu,v,hs hv,h _ (hs hv) _ hu hv',B.erase v,(erase_subset ..).trans hs,
    by rw [card_erase_of_mem hv]; omega,?_⟩
  intro z hz
  obtain ⟨he,hz'⟩ := mem_erase.mp hz
  exact h _ (hs hz') _ (hs hv) (lt_of_le_of_ne (le_max' B z hz') he)

theorem Lacunary.sides (h : Lacunary T) (hp : ∀ y ∈ T, 0 < y)
    (hc : 2*n+1 ≤ #T) (r : ℕ) :
    ∃ A ⊆ T, n ≤ #A ∧ ((∀ z ∈ A, 4*z < r) ∨ ∀ z ∈ A, 4*r < z) := by
  let p := fun z => r ≤ 4*z ∧ z ≤ 4*r
  have hn : #(T.filter p) ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨hx',hr,hx₁⟩ := mem_filter.mp hx
    obtain ⟨hy',hs,hy₁⟩ := mem_filter.mp hy
    by_contra he
    rcases lt_or_gt_of_ne he with hlt|hlt
    · have := hp x hx'
      have := h _ hx' _ hy' hlt
      omega
    · have := hp y hy'
      have := h _ hy' _ hx' hlt
      omega
  let B := T.filter fun z => ¬p z
  have hb : 2*n ≤ #B := split p (by omega)
  have hs : B ⊆ T := filter_subset ..
  rcases dichotomy (fun z => 4*z < r) hb with h₁|h₁
  · exact ⟨_,(filter_subset ..).trans hs,h₁,.inl fun z hz => (mem_filter.mp hz).2⟩
  · refine ⟨_,(filter_subset ..).trans hs,h₁,.inr ?_⟩
    intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    have hh : ¬(r ≤ 4*z ∧ z ≤ 4*r) := (mem_filter.mp hz').2
    omega

theorem gcd_scale (hx : 0 < x) (hm : 0 < m) (hg : Nat.gcd x y ≤ G) :
    Nat.gcd (m*x) y ≤ m*G := by
  have hd : Nat.gcd (m*x) y ∣ Nat.gcd (m*x) (m*y) := Nat.dvd_gcd
    (Nat.gcd_dvd_left ..) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _)
  rw [Nat.gcd_mul_left] at hd
  exact (Nat.le_of_dvd (Nat.mul_pos hm (Nat.gcd_pos_of_pos_left y hx)) hd).trans
    (Nat.mul_le_mul_left m hg)


theorem assemble (hx : 0 < X) (hn : familySize H ≤ #A)
    (hg : Spaced A X (100*((H+1)*X)) G)
    (f : ℕ → ℕ) (hf : ∀ y ∈ A, ∀ z ∈ A, Nat.dist (f y) (f z) = Nat.dist y z)
    (hc : ∀ y ∈ A, ∀ z ∈ A, 2*f y ≤ 3*f z)
    (hl : ∀ y ∈ A, 100*((H+1)*X) ≤ f y)
    (he : ∀ y ∈ A, Get S d (f y) ∧ Get S d (f y+X)) :
    Ready S (d+H+3) H G := by
  obtain ⟨h₁,h₂⟩ := hg.transport f hf
  have ha : Family S d H X G 1 (A.image f) := by
    refine ⟨?_,?_,h₂,?_⟩
    · intro y hy z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact hc _ hu _ hv
    · intro y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      exact hl _ hu
    · intro y hy j hj
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      rcases he u hu with ⟨h,h'⟩
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp [h,h']
  exact ha.opening hx (by omega)

structure Distances (S : ℕ → Prop) (d H X M G : ℕ) (T : Finset ℕ) : Prop where
  pos : 0 < X
  large : ∀ u ∈ T, 2048*((H+1)*X) ≤ u
  small : ∀ u ∈ T, u ≤ M*X
  gap : Spaced T X (1024*((H+1)*X)) G
  get : ∀ u ∈ T, Get S d u ∧ Get S d (u-X)
  sub : ∀ u ∈ T, ∀ v ∈ T, v < u → Get S d (u-v)

namespace Distances

variable (a : Distances S d H X M G T)
include a

theorem positive (hy : y ∈ T) : 0 < y :=
  lt_of_lt_of_le (by have := a.pos; positivity) (a.large _ hy)

theorem subfamily (ha : A ⊆ T) : Distances S d H X M G A :=
  ⟨a.pos,fun _ hy => a.large _ (ha hy),fun _ hy => a.small _ (ha hy),a.gap.subset ha,
    fun _ hy => a.get _ (ha hy),fun _ hy _ hz => a.sub _ (ha hy) _ (ha hz)⟩

theorem narrow (hn : familySize H ≤ #T)
    (hh : ∀ x ∈ T, ∀ y ∈ T, 8*x ≤ 9*y) : Ready S (d+H+3) H (M*G) := by
  have hl : X ≤ (H+1)*X := Nat.le_mul_of_pos_left _ (by omega)
  have hm : 0 < M := by
    obtain ⟨y,hy⟩ := card_pos.mp ((familySize_pos _).trans_le hn)
    exact Nat.pos_of_mul_pos_right ((a.positive hy).trans_le (a.small _ hy))
  apply assemble a.pos hn _ (fun y => y-X)
  · intro y hy z hz
    have := a.large _ hy
    have := a.large _ hz
    unfold Nat.dist
    omega
  · intro y hy z hz
    have := a.large _ hz
    have := hh y hy z hz
    omega
  · intro y hy
    have := a.large _ hy
    omega
  · intro y hy
    have := a.large _ hy
    rw [Nat.sub_add_cancel (show X ≤ y by omega)]
    exact (a.get _ hy).symm
  · intro y hy z hz he
    obtain ⟨hs,hg⟩ := a.gap y hy z hz he
    exact ⟨by omega,hg.trans (Nat.le_mul_of_pos_left _ hm)⟩

theorem reflected (hlac : Lacunary T) (hu : u ∈ T) (hv : v ∈ T)
    (hm : 0 < m) (he : u = m*v+b) (hs : A ⊆ T) (hn : familySize H ≤ #A)
    (hb : ∀ y ∈ A, 1024*((H+1)*(m*X)) ≤ y ∧ 4*y ≤ b ∧ b+(m+1)*X < y+v) :
    Ready S (d+1+H+3) H (M*G) := by
  have hx := a.pos
  have hv' := a.positive hv
  have hm' : m ≤ M := by
    apply Nat.le_of_mul_le_mul_right _ hx
    have hl := a.large v hv
    have := Nat.le_mul_of_pos_left X (show 0 < H+1 by omega)
    exact (Nat.mul_le_mul_left m (show X ≤ v by omega)).trans
      (le_trans (by omega : m*v ≤ u) (a.small u hu))
  apply assemble (Nat.mul_pos hm hx) hn _ (fun y => b-y)
  · intro y hy z hz
    have := (hb _ hy).2.1
    have := (hb _ hz).2.1
    unfold Nat.dist
    omega
  · intro y hy z hz
    have := (hb _ hz).2.1
    omega
  · intro y hy
    obtain ⟨h₁,h₂,-⟩ := hb _ hy
    omega
  · intro y hy
    obtain ⟨h₁,h₂,h₃⟩ := hb _ hy
    have : 0 < y := a.positive (hs hy)
    have hget := a.sub _ hu _ (hs hy) (by omega)
    rw [Nat.succ_mul] at h₃
    obtain ⟨h,h'⟩ := a.get _ hv
    have hxv := Nat.le_mul_of_pos_left X (show 0 < m by omega)
    have hxv' : X ≤ v := by
      have := a.large v hv
      have := Nat.le_mul_of_pos_left X (show 0 < H+1 by omega)
      omega
    exact ⟨hget.modulo h m (by omega) (by omega),
      hget.modulo h' m (by rw [Nat.mul_sub]; have := Nat.mul_le_mul_left m hxv'; omega)
        (by omega)⟩
  · intro y hy z hz hne
    have hg := (a.gap _ (hs hy) _ (hs hz) hne).2
    refine ⟨?_,(gcd_scale hx hm hg).trans (Nat.mul_le_mul_right G hm')⟩
    rcases lt_or_gt_of_ne hne with hl|hl
    · have := hlac _ (hs hy) _ (hs hz) hl
      have := (hb y hy).1
      unfold Nat.dist
      omega
    · have := hlac _ (hs hz) _ (hs hy) hl
      have := (hb z hz).1
      unfold Nat.dist
      omega


theorem lacunary (hlac : Lacunary T) (hn : 2*familySize H+1+2 ≤ #T)
    (hw : ∀ y ∈ T, w*(1024*((H+1)*X)) ≤ y ∧ y < w*(w*(1024*((H+1)*X)))) :
    Ready S (d+1+H+3) H (M*G) := by
  obtain ⟨u,hu,v,hv,hv',B,hB,hc,hv''⟩ := hlac.two hn
  have hv₁ := a.positive hv
  let q := u/v
  let r := u%v
  have hq : 128 ≤ q := (Nat.le_div_iff_mul_le hv₁).mpr hv'
  have hq' : q < w := (Nat.div_lt_iff_lt_mul hv₁).mpr
    ((hw u hu).2.trans_le (Nat.mul_le_mul_left w (hw v hv).1))
  have he : u = q*v+r := by rw [mul_comm, Nat.div_add_mod]
  have hr : r < v := Nat.mod_lt _ hv₁
  obtain ⟨A,hA,hc',hside⟩ := (hlac.subset hB).sides
    (fun y hy => a.positive (hB hy)) hc r
  have hs := hA.trans hB
  have hbig : ∀ y ∈ A, ∀ m ≤ w, 1024*((H+1)*(m*X)) ≤ y := by
    intro y hy m hm
    rw [show 1024*((H+1)*(m*X)) = m*(1024*((H+1)*X)) by ring]
    exact (Nat.mul_le_mul_right _ hm).trans (hw y (hs hy)).1
  have hsmall : ∀ y ∈ A, 1024*((q+1)*X) ≤ y := by
    intro y hy
    have := hbig _ hy (q+1) hq'
    have := Nat.le_mul_of_pos_left ((q+1)*X) (show 0 < H+1 by omega)
    omega
  rcases hside with h|h
  · apply a.reflected hlac hu hv (show 0 < q by omega) he hs hc'
    intro y hy
    have := hsmall y hy
    exact ⟨hbig y hy _ hq'.le,(h y hy).le,by omega⟩
  · have he' : u = (q-1)*v+(v+r) := by
      have := Nat.le_mul_of_pos_left v (show 0 < q by omega)
      rw [Nat.sub_mul,one_mul]
      omega
    apply a.reflected hlac hu hv (show 0 < q-1 by omega) he' hs hc'
    intro y hy
    have := hv'' _ (hA hy)
    have := hsmall y hy
    have := h y hy
    have := Nat.mul_le_mul_right X (show q-1+1 ≤ q+1 by omega)
    exact ⟨hbig _ hy _ (by omega),by omega,by omega⟩

def enough (H t : ℕ) := (t+1)*(1024*familySize H*(2*familySize H+1+2))

theorem ready (hc : enough H t ≤ #T) (hm : M ≤ 2^(2^t)) :
    Ready S (d+1+H+3) H (M*G) := by
  have hx := a.pos
  obtain ⟨w,-,A,hA,hc',hw⟩ := scales (t:=t) (b:=1024*((H+1)*X)) (T:=T)
    (fun y hy => ⟨by have := a.large _ hy; omega,by
      have hh : X < 1024*((H+1)*X) := by
        have := Nat.le_mul_of_pos_left X (show 0 < H+1 by omega)
        omega
      exact (a.small _ hy).trans_lt
        ((Nat.mul_le_mul_right X hm).trans_lt (Nat.mul_lt_mul_of_pos_left hh (by positivity)))⟩)
    hc
  rcases ratio_or_narrow (familySize_pos H) (fun y hy => a.positive (hA hy)) hc' with
    ⟨B,hB,hn,hl⟩|⟨B,hB,hn,hl⟩
  · exact ((a.subfamily (hB.trans hA)).narrow hn hl).mono (by omega) le_rfl
  · exact (a.subfamily (hB.trans hA)).lacunary hl hn (fun y hy => hw y (hB hy))

end Distances

end ShortGCD.Acceleration
