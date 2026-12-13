module

public import ShortGCD.Streaming.Forms

@[expose] public section

/-! # A common region of linearity for all expressions of bounded depth

A remainder in the next round has bounded quotient at the new center.
Separation makes both inequalities defining that quotient stable on
the whole new box, including the case of an exact division.
-/

namespace ShortGCD.Streaming.Lower

open Finset

variable {m k n B H d : ℕ}

variable {u v x : Point m} {f g : Point m → ℕ}

def LinearAt (u : Point m) (B : ℕ) (f : Point m → ℕ) : Prop :=
  ∃ c : Row m, Small B c ∧ ∀ x d, Near u x d →
    (f x:ℤ) = dot c x ∧ (f x = 0 ↔ f u = 0)

lemma LinearAt.mono (h : LinearAt u B f) (hb : B ≤ H) : LinearAt u H f := by
  obtain ⟨c,hc,hf⟩ := h
  exact ⟨c,hc.mono hb,hf⟩

lemma LinearAt.restrict {D : ℕ} (h : LinearAt u B f)
    (hnear : ∀ x d, Near v x d → Near u x (d*D)) : LinearAt v B f := by
  obtain ⟨c,hc,hf⟩ := h
  refine ⟨c,hc,fun x d hx => ?_⟩
  have h₁ := hf x _ (hnear x d hx)
  exact ⟨h₁.1,h₁.2.trans (hf v _ (hnear v 1 (near_self v))).2.symm⟩

lemma LinearAt.rem (hf : LinearAt v B f) (hg : LinearAt v B g)
    (hsep : Separated H v) (hq : (f v / g v + 2)*B ≤ H) :
    LinearAt v H (fun x => f x % g x) := by
  by_cases hz : g v = 0
  · obtain ⟨c,hc,hf⟩ := hf
    obtain ⟨_,_,hg⟩ := hg
    have hB : B ≤ H := (Nat.le_mul_of_pos_left B (by positivity : 0 < f v / g v + 2)).trans hq
    refine ⟨c,hc.mono hB,fun x d hx => ?_⟩
    simpa [hz,(hg x d hx).2.mpr hz] using hf x d hx
  obtain ⟨c,hc,hf⟩ := hf
  obtain ⟨r,hr,hg⟩ := hg
  let q := f v / g v
  let a := difference c r q
  let b := difference r a 1
  have ha : Small H a := (hc.difference hr).mono
    ((Nat.mul_le_mul_right B (Nat.le_succ _)).trans hq)
  have hb : Small H b := by
    intro i
    change |r i - (1:ℕ) * (c i - q * r i)| ≤ (H:ℤ)
    simp only [Nat.cast_one,one_mul]
    apply (abs_sub _ _).trans
    have ht : |c i - (q:ℤ)*r i| ≤ ((q+1:ℕ):ℤ)*B := by
      exact_mod_cast (hc.difference (q:=q) hr) i
    have hu : (((q+2:ℕ):ℤ)*B) ≤ H := by exact_mod_cast hq
    push_cast at ht hu
    nlinarith only [ht,hu,hr i]
  have he (x : Point m) {d} (hx : Near v x d) : dot a x = (f x:ℤ) - q * (g x : ℤ) := by
    unfold a
    rw [dot_difference,← (hf x d hx).1,← (hg x d hx).1]
  have h₀ : dot a v = (f v % g v:ℕ) := by
    rw [he v (near_self v)]
    have hd : ((f v % g v:ℕ):ℤ) + (g v:ℤ)*q = (f v:ℤ) := by
      exact_mod_cast Nat.mod_add_div (f v) (g v)
    linarith
  have h₁ : dot a v < dot r v := by
    rw [h₀,← (hg v 1 (near_self v)).1]
    exact_mod_cast Nat.mod_lt (f v) (Nat.pos_of_ne_zero hz)
  have hpos : 0 < dot b v := by simpa [b,dot_difference] using sub_pos.mpr h₁
  refine ⟨a,ha,fun x d hx => ?_⟩
  obtain ⟨hx₀,heq⟩ := hsep.nonneg hx ha (show 0 ≤ dot a v by rw [h₀]; positivity)
  obtain ⟨hx₁,hne⟩ := hsep.nonneg hx hb hpos.le
  have hlt : dot a x < (g x:ℤ) := by
    have hv := lt_of_le_of_ne hx₁ (Ne.symm (mt hne.mp hpos.ne'))
    simpa [b,dot_difference,← (hg x d hx).1] using hv
  have hval : ((f x % g x:ℕ):ℤ) = dot a x := by
    have hdiv : f x = (dot a x).toNat + g x*q := by
      have := he x hx
      have he' : (f x:ℤ) = ((dot a x).toNat:ℤ) + (g x:ℤ)*q := by
        rw [Int.toNat_of_nonneg hx₀]
        linarith
      exact_mod_cast he'
    rw [hdiv,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),Int.toNat_of_nonneg hx₀]
  refine ⟨hval,?_⟩
  rw [← hval,h₀] at heq
  exact_mod_cast heq

/-- The smaller box at v is contained in the original box at u. -/
lemma inside {D R : ℕ} (h : ∀ i, |(v i:ℤ) - D * (u i:ℤ)| ≤ R) (hr : R < D)
    (hn : Near v x d) : Near u x (d*D) := by
  have hd := hn.1
  refine ⟨Nat.mul_pos hd (by omega),fun i => ?_⟩
  push_cast
  rw [show (x i:ℤ) - d*D*(u i:ℤ) =
    ((x i:ℤ) - d*(v i:ℤ)) + d*((v i:ℤ) - D*(u i:ℤ)) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg d)]
  apply (add_le_add (hn.2 i) (mul_le_mul_of_nonneg_left (h i) (Int.natCast_nonneg d))).trans
  have h₁ : (1:ℤ)+R ≤ D := by omega
  linarith only [mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg d)]

lemma LinearAt.large {D R : ℕ} (hf : LinearAt u B f)
    (h : ∀ i, |(v i:ℤ) - D * (u i:ℤ)| ≤ R) (hr : R < D)
    (hm : 2*m*B*R ≤ D) (hz : f v ≠ 0) : D ≤ 2*f v := by
  obtain ⟨c,hc,hf⟩ := hf
  have hv : Near u v D := ⟨by omega,fun i => (h i).trans (by omega)⟩
  have hp : 1 ≤ f u := Nat.pos_of_ne_zero (mt (hf v _ hv).2.mpr hz)
  have ht := (abs_le.mp (dot_error hc h)).1
  rw [← (hf v _ hv).1,← (hf u _ (near_self u)).1] at ht
  have h₀ : (2:ℤ)*m*B*R ≤ D := by exact_mod_cast hm
  have h₁ : (D:ℤ) ≤ (D:ℤ)*f u := by exact_mod_cast Nat.le_mul_of_pos_right D hp
  zify
  linarith only [ht,h₀,h₁]

structure Box (n B : ℕ) (u : Point m) : Prop where
  size : ∀ i, 2 ≤ u i ∧ u i ≤ B
  linear : ∀ f, Term n f → LinearAt u B f

theorem Box.start (hb : 2 ≤ B) : Box 0 B (fun _ : Fin m => 2) := by
  refine ⟨fun _ => ⟨le_rfl,hb⟩,?_⟩
  intro f hf
  cases hf with
  | input i =>
    refine ⟨fun j => if j = i then 1 else 0,?_,?_⟩
    · intro j
      by_cases hj : j = i <;> simp [hj]
      omega
    · intro x d hd
      have h₀ := (abs_le.mp (hd.2 i)).1
      have h₁ := hd.1
      have hn : 0 < x i := by norm_num at h₀; omega
      simp [dot,hn.ne']
  | zero =>
    refine ⟨0,fun _ => by simp,?_⟩
    intro x d hd
    simp [dot]

theorem Box.extend {D R : ℕ} (hu : Box n B u) (hb : 8 ≤ B)
    (h : ∀ i, |(v i:ℤ) - D * (u i:ℤ)| ≤ R) (hr : R < D)
    (hm : 2*m*B*R ≤ D) (hsep : Separated (B^3) v)
    (hsize : ∀ i, 2 ≤ v i ∧ v i ≤ H) (hl : B^3 ≤ H) : Box (n+1) H v := by
  have hpos : 0 < D := by omega
  have hB : B ≤ B^3 := Nat.le_self_pow (by decide) _
  have h₀ (f : Point m → ℕ) (hf : Term n f) : LinearAt v B f :=
    (hu.linear _ hf).restrict (D:=D) (fun _ _ => inside h hr)
  refine ⟨hsize,?_⟩
  intro f hf
  cases hf with
  | keep hf => exact (h₀ _ hf).mono (hB.trans hl)
  | @rem _ f g hf hg =>
    apply LinearAt.mono _ hl
    apply (h₀ _ hf).rem (h₀ _ hg) hsep
    have he : f v ≤ D * (B+1) := by
      apply hf.bound
      intro i
      have hi := (abs_le.mp (h i)).2
      have ht := Nat.mul_le_mul_left D (hu.size i).2
      rw [Nat.mul_add,Nat.mul_one]
      omega
    have hq : f v / g v ≤ 2*(B+1) := by
      by_cases hz : g v = 0
      · simp [hz]
      have hv := (hu.linear _ hg).large h hr hm hz
      apply le_of_mul_le_mul_left _ hpos
      calc
        D * (f v / g v) ≤ 2 * g v * (f v / g v) := Nat.mul_le_mul_right _ hv
        _ ≤ 2 * (D * (B+1)) := by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left 2 ((Nat.mul_div_le _ _).trans he)
        _ = D * (2*(B+1)) := by ring
    rw [pow_succ]
    exact Nat.mul_le_mul_right B ((Nat.add_le_add_right hq 2).trans (by nlinarith))

/-- One refinement raises the coordinate bound to a fixed power. -/
theorem Box.step (hu : Box n B u) (hb : 8 ≤ B) (hm : m ≤ B) :
    Box (n+1) (B^(12+4*m)) (lift u (B^4) (B^5)) := by
  let p := B^4
  let W := B^5
  let R := W*p^m
  let D := 2*W*R
  have hp : 0 < p := by unfold p; positivity
  have hw : 0 < W := by unfold W; positivity
  have hr : 0 < R := Nat.mul_pos hw (pow_pos hp _)
  have hd : 0 < D := by unfold D; positivity
  have hr' : R < D := by
    unfold D
    exact lt_mul_of_one_lt_left hr (by omega)
  have hh (i : Fin m) : lift u p W i = D*u i + W*p^i.val := by
    unfold lift D R
    ring
  have hl (i : Fin m) : W*p^i.val ≤ R :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp i.isLt.le)
  have hW : m*B^3 < W := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hm)
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right (by omega) (by decide : 4 < 5)
  apply hu.extend (D:=D) (R:=R) hb _ hr' _ _ _ _
  · intro i
    rw [hh]
    push_cast
    rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
    exact_mod_cast hl i
  · have hB : B ≤ B^3 := Nat.le_self_pow (by decide) _
    rw [Nat.mul_assoc 2 m B]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_left m hB).trans hW.le))
  · exact separate_lift (Nat.pow_lt_pow_right (by omega) (by decide)) hW u
  · intro i
    rw [hh]
    constructor
    · exact le_trans ((hu.size i).1.trans (Nat.le_mul_of_pos_left _ hd)) (Nat.le_add_right _ _)
    · apply (Nat.add_le_add (Nat.mul_le_mul_left D (hu.size i).2) ((hl i).trans hr'.le)).trans
      have he : D = 2 * B^(10+4*m) := by
        unfold D R p W
        rw [pow_add B 10, pow_mul B 4]
        ring
      rw [he]
      calc
        _ = B^(10+4*m)*(2*B+2) := by ring
        _ ≤ B^(10+4*m)*B^2 := Nat.mul_le_mul_left _ (by nlinarith)
        _ = B^(12+4*m) := by rw [← pow_add,show 10+4*m+2=12+4*m by omega]
  · exact Nat.pow_le_pow_right (by omega) (by omega)

def bound (m n : ℕ) := (m+8)^((12+4*m)^n)

theorem bound_large (m n : ℕ) : m+8 ≤ bound m n :=
  Nat.le_self_pow (by positivity) _

theorem box_exists (m n : ℕ) : ∃ u : Point m, Box n (bound m n) u := by
  induction n with
  | zero => exact ⟨_,Box.start (le_trans (by omega) (bound_large _ _))⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    have h := bound_large m n
    rw [show bound m (n+1) = bound m n ^ (12+4*m) by unfold bound; rw [pow_succ _ n,pow_mul]]
    exact ⟨_,hu.step (by omega) (by omega)⟩

end ShortGCD.Streaming.Lower
