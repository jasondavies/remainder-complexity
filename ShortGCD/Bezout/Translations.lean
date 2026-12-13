module

public import ShortGCD.Bezout.Combinations
public import ShortGCD.Bezout.Sampling

@[expose] public section

/-! # Lifting a dense set of scalars to a dense set of rows
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

variable {m b L D y : ℕ} {x u v : Row m} {S : Finset ℕ}

def box (m L : ℕ) := draws (range L) m

lemma mem_box {v : Row m} : v ∈ box m L ↔ ∀ i, v i < L := by
  simp only [box,mem_draws,mem_range]

lemma card_box (m L : ℕ) : #(box m L) = L^m := by
  rw [box,card_draws,card_range]

def hits (L b : ℕ) (x : Row m) (S : Finset ℕ) :=
  (box m L).filter fun v => form x v %b ∈ S

/-- Removing the top b rows in each coordinate loses at most half the box. -/
lemma boundary (h : 2*m*b ≤ L) : L^m ≤ 2*(L-b)^m := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hb : b = 0
  · simp [hb]; omega
  have hp : 0 < L := lt_of_lt_of_le (by positivity) h
  have hb' : b ≤ L := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*m)).trans h
  have he (j : ℕ) : L*L^j ≤ L*(L-b)^j+j*b*L^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hu : b*(L-b)^j ≤ b*L^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.sub_le ..) _)
      rw [pow_succ,pow_succ]
      have h₁ := Nat.mul_le_mul_right L ih
      have hh : (L-b)^j*(L-b) + (L-b)^j*b = (L-b)^j*L := by
        rw [← mul_add,Nat.sub_add_cancel hb']
      nlinarith [Nat.mul_le_mul_left L hu,congrArg (L*·) hh]
  apply Nat.le_of_mul_le_mul_left _ hp
  nlinarith [he m,Nat.mul_le_mul_right (L^m) h]

def offset (b z : ℕ) (x v : Row m) := (z+(b-form x v %b))%b

lemma offset_mod (hb : 0 < b) (x v : Row m) (z : ℕ) :
    form x v + offset b z x v ≡ z [MOD b] := by
  refine ((Nat.mod_modEq _ b).symm.add (Nat.mod_modEq _ b)).trans ?_
  rw [add_left_comm,Nat.add_sub_of_le (Nat.mod_lt _ hb).le]
  exact Nat.add_mod_right ..

def shift (b h : ℕ) (u v : Row m) : Row m := fun i => v i + (h*u i)%b

lemma shift_mod (hu : form x u ≡ 1 [MOD b]) (v : Row m) (h : ℕ) :
    form x (shift b h u v) ≡ form x v + h [MOD b] := by
  unfold shift
  rw [plus]
  refine (Nat.ModEq.refl _).add ((reduce x (fun i => h*u i) b).trans ?_)
  rw [factor]
  simpa only [mul_one] using hu.mul_left h

lemma shift_mem (hb : 0 < b) (hv : v ∈ box m (L-b)) (u : Row m) (h : ℕ) :
    shift b h u v ∈ box m L := by
  refine mem_box.mpr fun i => ?_
  have := mem_box.mp hv i
  have := Nat.mod_lt (h*u i) hb
  unfold shift
  omega

lemma shifted_count (hb : 0 < b) (hs : S ⊆ range b) (hu : form x u ≡ 1 [MOD b]) :
    (L-b)^m * #S ≤ #(hits L b x S)*b := by
  let h := fun p : Row m × ℕ => offset b p.2 x p.1
  let f := fun p : Row m × ℕ => (shift b (h p) u p.1,h p)
  have hz (p) (hp : p ∈ box m (L-b) ×ˢ S) : form x (f p).1 % b = p.2 := by
    have hm := (shift_mod hu p.1 (h p)).trans (offset_mod hb x p.1 p.2)
    exact Eq.trans hm (Nat.mod_eq_of_lt (mem_range.mp (hs (mem_product.mp hp).2)))
  rw [← card_box m,← card_product,show #(hits L b x S)*b =
    #(hits L b x S ×ˢ range b) by rw [card_product,card_range]]
  apply card_le_card_of_injOn f
  · intro p hp
    have h₁ : (f p).1 ∈ box m L := shift_mem hb (mem_product.mp hp).1 u (h p)
    have h₂ : (f p).2 < b := Nat.mod_lt (p.2+(b-form x p.1 %b)) hb
    have h₃ : form x (f p).1 % b ∈ S := by rw [hz p hp]; exact (mem_product.mp hp).2
    apply mem_product.mpr
    exact ⟨mem_filter.mpr ⟨h₁,h₃⟩,mem_range.mpr h₂⟩
  · intro p hp q hq he
    have ht : h p = h q := congrArg Prod.snd he
    refine Prod.ext (funext fun i => ?_) ?_
    · have hh : p.1 i + (h p*u i)%b = q.1 i + (h q*u i)%b :=
        congrArg (fun v : Row m × ℕ => v.1 i) he
      rw [ht] at hh
      exact Nat.add_right_cancel hh
    · rw [← hz p hp,← hz q hq,he]

/-- A row of independently drawn binary words is sufficiently uniform
after applying any linear form which represents one modulo b. -/
theorem hit_density (hb : 0 < b) (hs : S ⊆ range b) (hu : form x u ≡ 1 [MOD b])
    (hd : b ≤ D * #S) (hL : 2*m*b ≤ L) :
    #(box m L) ≤ 2*D * #(hits L b x S) := by
  apply Nat.le_of_mul_le_mul_right _ hb
  rw [card_box]
  calc
    _ ≤ 2*(L-b)^m * (D * #S) := Nat.mul_le_mul (boundary hL) hd
    _ = 2*D*((L-b)^m * #S) := by ring
    _ ≤ 2*D*(#(hits L b x S)*b) := Nat.mul_le_mul_left _ (shifted_count hb hs hu)
    _ = _ := by ring

end ShortGCD.Bezout
