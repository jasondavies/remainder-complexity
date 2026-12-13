module

public import ShortGCD.RegisterProgram

@[expose] public section

/-! # Singly exponential time and storage

The two estimates use the same parameter. The first bounds a
number of operations or a loop count. The second bounds the
number of bits needed to represent an integer.
-/

noncomputable section

namespace ShortGCD.Acceleration

open scoped Classical

variable {X Y : Type} {d f g : X → ℕ} {e : Y → ℕ}

def Bound (d f : X → ℕ) := ∃ C : ℕ, ∀ x, f x ≤ 2^(C*(d x+1))
def Wide (d f : X → ℕ) := ∃ b, Bound d b ∧ ∀ x, f x ≤ 2^b x

namespace Bound

theorem of_le (h : Bound d f) (hl : ∀ x, g x ≤ f x) : Bound d g := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun x => (hl x).trans (hC x)⟩

theorem pull (h : Bound d f) {u : Y → X} (he : ∀ y, d (u y) ≤ e y) :
    Bound e (fun y => f (u y)) := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun y => (hC _).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left C (Nat.succ_le_succ (he y))))⟩

theorem scale (d : X → ℕ) (C : ℕ) : Bound d (fun x => 2^(C*(d x+1))) :=
  ⟨C,fun _ => le_rfl⟩

theorem const (d : X → ℕ) (n : ℕ) : Bound d (fun _ => n) :=
  ⟨n,fun x => Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))⟩

theorem self (d : X → ℕ) : Bound d d :=
  ⟨1,fun x => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by simp))⟩

theorem mul (h : Bound d f) (k : Bound d g) : Bound d (fun x => f x*g x) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := k
  refine ⟨C+D,fun x => ?_⟩
  rw [Nat.add_mul,pow_add]
  exact Nat.mul_le_mul (hC x) (hD x)

theorem add (h : Bound d f) (k : Bound d g) : Bound d (fun x => f x+g x) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := k
  refine ((const d 2).mul (scale d (C+D))).of_le fun x => ?_
  rw [two_mul]
  exact Nat.add_le_add ((hC x).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.le_add_right C D))))
    ((hD x).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.le_add_left D C))))

theorem pow (h : Bound d f) (n : ℕ) : Bound d (fun x => f x^n) := by
  induction n with
  | zero => simpa using const d 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem wide (h : Bound d f) : Wide d f :=
  ⟨_,h,fun _ => Nat.lt_two_pow_self.le⟩

theorem sup {I : Type} [Fintype I] {s : I → X → ℕ} (h : ∀ i, Bound d (s i)) :
    Bound d (fun x => Finset.univ.sup fun i => s i x) := by
  unfold Bound at h
  choose C hC using h
  refine ⟨Finset.univ.sup C,fun x => Finset.sup_le fun i hi => ?_⟩
  exact (hC i x).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Finset.le_sup hi)))

end Bound

namespace Wide

theorem of_le (h : Wide d f) (hl : ∀ x, g x ≤ f x) : Wide d g := by
  obtain ⟨b,hb,he⟩ := h
  exact ⟨b,hb,fun x => (hl x).trans (he x)⟩

theorem pull (h : Wide d f) {u : Y → X} (he : ∀ y, d (u y) ≤ e y) :
    Wide e (fun y => f (u y)) := by
  obtain ⟨b,hb,hb'⟩ := h
  exact ⟨_,hb.pull he,fun y => hb' _⟩

theorem const (d : X → ℕ) (n : ℕ) : Wide d (fun _ => n) := (Bound.const d n).wide

theorem mul (h : Wide d f) (k : Wide d g) : Wide d (fun x => f x*g x) := by
  obtain ⟨a,ha,h₁⟩ := h
  obtain ⟨b,hb,h₂⟩ := k
  exact ⟨_,ha.add hb,fun x => by rw [pow_add]; exact Nat.mul_le_mul (h₁ x) (h₂ x)⟩

theorem add (h : Wide d f) (k : Wide d g) : Wide d (fun x => f x+g x) := by
  obtain ⟨a,ha,h₁⟩ := h
  obtain ⟨b,hb,h₂⟩ := k
  refine ⟨_,(ha.add hb).add (.const d 1),fun x => ?_⟩
  rw [pow_succ,mul_two]
  exact Nat.add_le_add ((h₁ x).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))
    ((h₂ x).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))

theorem pow (h : Wide d f) (k : Bound d g) : Wide d (fun x => f x^g x) := by
  obtain ⟨b,hb,he⟩ := h
  exact ⟨_,hb.mul k,fun x => by rw [pow_mul]; exact Nat.pow_le_pow_left (he x) _⟩

theorem limit (h : Wide d f) : ∃ C : ℕ, ∀ x, f x < 2^(2^(C*(d x+1))) := by
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨C,hC⟩ := hb.add (.const d 1)
  exact ⟨C,fun x => (he x).trans_lt (Nat.pow_lt_pow_right (by decide) (hC x))⟩

end Wide

end ShortGCD.Acceleration
