module

public import ShortGCD.TailSource

@[expose] public section

/-! # Fixed-width paths over the reals

A path records only the values that need to be retained. Each remainder creates
one more value, and dropping unused values is free. These paths will be related
to the actual finite register program in Section 2 of the fixed-register manuscript.
-/

noncomputable section

namespace ShortGCD.FixedRegister

open Finset TailProgram
open scoped Topology
open Filter

/-- Each charged step requires a spare slot. -/
inductive Path (w : ℕ) : Finset ℝ → ℕ → Finset ℝ → Prop
  | drop {S T} (h : T ⊆ S) : Path w S 0 T
  | rem {S : Finset ℝ} {x y z : ℝ} (hs : #S < w) (hx : x ∈ S) (hy : y ∈ S) (q : ℕ)
      (he : z = x - q*y) (hn : 0 ≤ z) (hl : z < y) :
      Path w S 1 (insert z S)
  | trans {S T U n m} (h : Path w S n T) (g : Path w T m U) : Path w S (n+m) U
  | cost {S T n m} (h : Path w S n T) (l : n ≤ m) : Path w S m T

variable {S T U : Finset ℝ} {w v n m : ℕ}

theorem Path.width (h : Path w S n T) (hw : w ≤ v) : Path v S n T := by
  induction h with
  | drop hs => exact .drop hs
  | rem hs hx hy q he hn hl => exact .rem (lt_of_lt_of_le hs hw) hx hy q he hn hl
  | trans _ _ ih ik => exact ih.trans ik
  | cost _ hl ih => exact ih.cost hl


theorem Path.retain (h : Path w S n T) (V : Finset ℝ) :
    Path (w + #V) (S ∪ V) n (T ∪ V) := by
  induction h with
  | drop hs => exact .drop (union_subset_union hs (Subset.refl _))
  | @rem S x y z hs hx hy q he hn hl =>
    rw [insert_union]
    exact .rem (lt_of_le_of_lt (card_union_le S V) (Nat.add_lt_add_right hs _))
      (mem_union_left _ hx) (mem_union_left _ hy) q he hn hl
  | trans _ _ ih ik => exact ih.trans ik
  | cost _ hl ih => exact ih.cost hl

theorem Path.start (h : Path w T n U) (hs : T ⊆ S) : Path w S n U := by
  simpa using (Path.drop hs).trans h

theorem Path.finish (h : Path w S n T) (hu : U ⊆ T) : Path w S n U := by
  simpa using h.trans (.drop hu)

/-- An exact division identity for real registers encodes one remainder. -/
theorem Path.cast_rem {a b : ℕ} (hs : #S < w) (ha : (a : ℝ) ∈ S)
    (hb : (b : ℝ) ∈ S) (hp : 0 < b) :
    Path w S 1 (insert (↑(a % b)) S) := by
  refine .rem hs ha hb (a / b) ?_ (by positivity) (by exact_mod_cast Nat.mod_lt a hp)
  rw [eq_sub_iff_add_eq, mul_comm]
  exact_mod_cast Nat.mod_add_div a b

theorem Path.scale (h : Path w S n T) {d : ℝ} (hd : 0 < d) :
    Path w (S.image (d * ·)) n (T.image (d * ·)) := by
  induction h with
  | drop hs => exact .drop (image_mono _ hs)
  | @rem S x y z hs hx hy q he hn hl =>
    rw [Finset.image_insert]
    refine .rem (lt_of_le_of_lt card_image_le hs) (mem_image_of_mem _ hx)
      (mem_image_of_mem _ hy) q ?_ (mul_nonneg hd.le hn) (mul_lt_mul_of_pos_left hl hd)
    rw [he]
    ring
  | trans _ _ ih ik => exact ih.trans ik
  | cost _ hl ih => exact ih.cost hl

/-- The values of the live store occur among the registers. -/
def Holds (r : Registers w) (S : Finset ℝ) : Prop :=
  ∀ x ∈ S, ∃ i, (r i : ℝ) = x

theorem casts_rem {a b q : ℕ} {z : ℝ} (he : z = a - (q:ℝ)*b)
    (hn : 0 ≤ z) (hl : z < b) : ((a % b : ℕ) : ℝ) = z := by
  have hq : q * b ≤ a := by
    exact_mod_cast (show (q : ℝ)*b ≤ a by linarith)
  have hz : z = ↑(a - q*b) := by rw [Nat.cast_sub hq, Nat.cast_mul, he]
  have hlt : a - q*b < b := by rw [hz] at hl; exact_mod_cast hl
  have hm := Nat.add_mul_mod_self_right (a-q*b) q b
  rw [Nat.sub_add_cancel hq, Nat.mod_eq_of_lt hlt] at hm
  rw [hm, hz]

theorem Path.exec (h : Path w S n T) {r : Registers w} (hr : Holds r S) :
    ∃ s, Exec r n s ∧ Holds s T := by
  classical
  induction h generalizing r with
  | drop hs => exact ⟨r,.refl r,fun _ hx => hr _ (hs hx)⟩
  | @rem S x y z hs hx hy q he hn hl =>
    choose f hf using (show ∀ a : S, ∃ i, (r i : ℝ) = (a : ℝ) from
      fun a => hr _ a.property)
    have hc : #(univ.image f) < #(univ : Finset (Fin w)) := by
      refine lt_of_le_of_lt card_image_le ?_
      simpa using hs
    obtain ⟨d, _, hd⟩ := exists_mem_notMem_of_card_lt_card hc
    let i := f ⟨x,hx⟩
    let j := f ⟨y,hy⟩
    have hi : (r i : ℝ) = x := hf _
    have hj : (r j : ℝ) = y := hf _
    have hy' : 0 < r j := by
      exact_mod_cast (show (0 : ℝ) < r j by rw [hj]; exact lt_of_le_of_lt hn hl)
    refine ⟨_, .mod r i j d hy', ?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl | h
    · refine ⟨d, ?_⟩
      rw [Function.update_self]
      apply casts_rem (q := q) _ hn
      · rwa [hj]
      · rwa [hi, hj]
    · have hne : f ⟨a,h⟩ ≠ d := fun e =>
        hd (mem_image.mpr ⟨⟨a,h⟩,mem_univ _,e⟩)
      exact ⟨f ⟨a,h⟩, by rw [Function.update_of_ne hne]; exact hf ⟨a,h⟩⟩
  | trans _ _ ih ik =>
    obtain ⟨s, hs, hs'⟩ := ih hr
    obtain ⟨t, ht, ht'⟩ := ik hs'
    exact ⟨t,hs.trans ht,ht'⟩
  | cost _ hle ih =>
    obtain ⟨s, hs, hs'⟩ := ih hr
    exact ⟨s,hs.mono hle,hs'⟩


/-- The numerical path is implemented by the register generator with the same budget. -/
theorem Path.compute {a b : ℕ} {z : ℝ} (hw : 2 ≤ w)
    (h : Path w {(a : ℝ), (b : ℝ)} n {z}) :
    ∃ g : ℕ, (g : ℝ) = z ∧ Computes (inputs w a b) n g := by
  have hr : Holds (inputs w a b) {(a:ℝ),(b:ℝ)} := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨⟨0,by omega⟩,by simp [inputs]⟩
    · exact ⟨⟨1,by omega⟩,by simp [inputs]⟩
  obtain ⟨s, hs, hs'⟩ := h.exec hr
  obtain ⟨i, hi⟩ := hs' z (mem_singleton_self _)
  exact ⟨s i, hi, hs.finish i⟩

/-- A convenient arithmetic interface for one call, allowing inputs not retained. -/
theorem Path.one {a b z : ℝ} (hw : #S < w) (ha : a ∈ S) (hb : b ∈ S)
    (q : ℕ) (he : z = a - q*b) (hn : 0 ≤ z) (hl : z < b) (ht : T ⊆ insert z S) :
    Path w S 1 T :=
  (Path.rem hw ha hb q he hn hl).finish ht

/-- A path that can produce a small positive value at a prescribed rate. -/
def Efficient (w p : ℕ) (t : ℝ) : Prop :=
  ∃ (k : ℕ) (z : ℝ), Path w {1,t} k {z} ∧ 0 < z ∧ z * 2^(p*(k+1)) < 1

def UnboundedRate (w : ℕ) (t : ℝ) : Prop := ∀ p : ℕ, Efficient w p t


theorem Efficient.width {p : ℕ} {t : ℝ} (h : Efficient w p t) (hw : w ≤ v) :
    Efficient v p t := by
  obtain ⟨k,z,hk,hz,hs⟩ := h
  exact ⟨k,z,hk.width hw,hz,hs⟩

/-! ## Local stability at an irrational input -/

/-- The additive group generated by the two inputs. -/
def Row (t x : ℝ) : Prop := ∃ i j : ℤ, x = i + j*t

theorem Row.sub_mul {t x y : ℝ} (hx : Row t x) (hy : Row t y) (q : ℕ) :
    Row t (x-q*y) := by
  obtain ⟨i,j,rfl⟩ := hx
  obtain ⟨k,l,rfl⟩ := hy
  refine ⟨i-(q:ℤ)*k,j-(q:ℤ)*l,?_⟩
  push_cast
  ring

/-- A continuation of a value using its row at t. -/
def vary (t x : ℝ) (s : ℝ) : ℝ := by
  classical
  exact if h : Row t x then h.choose + (h.choose_spec.choose : ℤ)*s else x

theorem vary_eq {t : ℝ} (ht : Irrational t) (i j : ℤ) (s : ℝ) :
    vary t (i + j*t) s = i+j*s := by
  have h : Row t (i + j*t) := ⟨i,j,rfl⟩
  rw [vary, dite_eq_left h]
  let k := h.choose
  let l := h.choose_spec.choose
  change (k : ℝ) + (l : ℝ)*s = _
  have he : (i:ℝ)+j*t = k+l*t := h.choose_spec.choose_spec
  by_cases hj : j = l
  · rw [hj] at he ⊢
    linarith
  · exfalso
    apply ht.ne_rational (k-i) (j-l)
    rw [eq_div_iff (by exact_mod_cast sub_ne_zero.mpr hj)]
    push_cast
    linarith

@[simp] theorem vary_self (t x : ℝ) : vary t x t = x := by
  unfold vary
  split
  · exact (Exists.choose_spec (Exists.choose_spec ‹Row t x›)).symm
  · rfl

theorem continuous_vary (t x : ℝ) : Continuous (vary t x) := by
  classical
  by_cases h : Row t x
  · simp only [funext (fun s => show vary t x s = _ from dite_eq_left h)]
    fun_prop
  · have : vary t x = fun _ => x := funext (fun _ => dite_eq_right h)
    rw [this]
    exact continuous_const

theorem vary_sub_mul {t x y : ℝ} (ht : Irrational t) (hx : Row t x) (hy : Row t y)
    (q : ℕ) (s : ℝ) :
    vary t (x-q*y) s = vary t x s - q * vary t y s := by
  obtain ⟨i,j,rfl⟩ := hx
  obtain ⟨k,l,rfl⟩ := hy
  rw [vary_eq ht, vary_eq ht,
    show (i:ℝ)+j*t - q*(k+l*t) = (↑(i-(q:ℤ)*k) : ℝ) + ↑(j-(q:ℤ)*l)*t by push_cast; ring,
    vary_eq ht]
  push_cast
  ring


theorem vary_zero (t s : ℝ) (ht : Irrational t) : vary t 0 s = 0 := by
  simpa using vary_eq ht 0 0 s

theorem vary_one (t s : ℝ) (ht : Irrational t) : vary t 1 s = 1 := by
  simpa using vary_eq ht 1 0 s

theorem vary_input (t s : ℝ) (ht : Irrational t) : vary t t s = s := by
  simpa using vary_eq ht 0 1 s

theorem Path.stable {t : ℝ} (ht : Irrational t) (h : Path w S n T)
    (hs : ∀ x ∈ S, Row t x) :
    (∀ x ∈ T, Row t x) ∧
      ∀ᶠ s in 𝓝 t, Path w (S.image (vary t · s)) n (T.image (vary t · s)) := by
  induction h with
  | drop hst =>
    exact ⟨fun _ hx => hs _ (hst hx), Eventually.of_forall fun _ =>
      .drop (image_mono _ hst)⟩
  | @rem S x y z hw hx hy q he hn hl =>
    constructor
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · rw [he]
        exact (hs _ hx).sub_mul (hs _ hy) q
      · exact hs _ hu
    · have hz : ∀ᶠ s in 𝓝 t, 0 ≤ vary t z s := by
        rcases hn.eq_or_lt with h0|hpos
        · rw [← h0]
          exact Eventually.of_forall (fun s => (vary_zero t s ht).ge)
        · exact ((continuous_vary t z).continuousAt.eventually
            (lt_mem_nhds (by simpa : 0 < vary t z t))).mono (fun _ h' => le_of_lt h')
      have hlt : ∀ᶠ s in 𝓝 t, vary t z s < vary t y s :=
        (continuous_vary t z).continuousAt.eventually_lt (continuous_vary t y).continuousAt
          (by simpa)
      filter_upwards [hz,hlt] with s h1 h2
      rw [image_insert]
      refine .rem (lt_of_le_of_lt card_image_le hw) (mem_image_of_mem _ hx)
        (mem_image_of_mem _ hy) q ?_ h1 h2
      rw [he, vary_sub_mul ht (hs _ hx) (hs _ hy)]
  | trans _ _ ih ik =>
    obtain ⟨hv, h⟩ := ih hs
    obtain ⟨hu, g⟩ := ik hv
    refine ⟨hu, ?_⟩
    filter_upwards [h,g] with s h1 h2
    exact h1.trans h2
  | cost _ hl ih =>
    obtain ⟨hv, h⟩ := ih hs
    exact ⟨hv, h.mono fun _ h' => h'.cost hl⟩

theorem Efficient.interior {t : ℝ} {p : ℕ} (ht : Irrational t)
    (h : Efficient w p t) : ∀ᶠ s in 𝓝 t, Efficient w p s := by
  obtain ⟨k,z,hk,hz,hb⟩ := h
  have hs : ∀ x ∈ ({1,t} : Finset ℝ), Row t x := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨1,0,by simp⟩
    · exact ⟨0,1,by simp⟩
  have h₁ : ∀ᶠ s in 𝓝 t, 0 < vary t z s :=
    continuousAt_const.eventually_lt (continuous_vary t z).continuousAt (by simpa)
  have h₂ : ∀ᶠ s in 𝓝 t, vary t z s * 2^(p*(k+1)) < 1 :=
    ((continuous_vary t z).continuousAt.mul_const _).eventually_lt continuousAt_const (by simpa)
  filter_upwards [(hk.stable ht hs).2,h₁,h₂] with s he hs₁ hs₂
  refine ⟨k,vary t z s,?_,hs₁,hs₂⟩
  simpa only [image_insert, image_singleton, vary_one t s ht, vary_input t s ht] using he

end ShortGCD.FixedRegister
