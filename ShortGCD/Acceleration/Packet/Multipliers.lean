module

public import ShortGCD.Acceleration.Packet.Pair

@[expose] public section

/-! # Signed offsets on the common multiplier

The multiplier of every component of a packet encodes the same
integer. Two differences at neighboring multipliers produce both
signs of that integer about a fresh center.
-/

noncomputable section

namespace ShortGCD.Acceleration.Packet

open Deterministic
open scoped Classical

variable {L n : ℕ} {X : Type} {A : Encoding X} {p : X → Pair} {a b c f g : X → ℕ}

theorem Present.congr (h : Present L A p a) (he : ∀ x, a x = b x) : Present L A p b :=
  (funext he : a = b) ▸ h

theorem Present.choose {q : X → Prop} [DecidablePred q] (ht : Test A q)
    (h : Present L A p a) (k : Present L A p b) :
    Present L A p (fun x => if q x then a x else b x) := by
  intro i
  exact (ht.choose (h i) (k i)).congr fun x => by dsimp only; split <;> rfl

theorem Present.zero (L : ℕ) (A : Encoding X) (p : X → Pair) :
    Present L A p (fun _ => 0) := by
  intro i
  simpa using Natural.zero A

theorem Present.le (h : Present L A p a) (k : Present L A p b) : Test A (fun x => a x ≤ b x) :=
  (Natural.le (h none) (k none)).congr fun x => mul_le_mul_iff_left₀ ((p x).item_pos L none)

theorem Present.diff (h : Present L A p a) (k : Present L A p b)
    (hl : ∀ x, b x ≤ a x) (hu : ∀ x, a x-b x < b x) :
    Present L A p (fun x => a x-b x) := by
  intro i
  refine (Natural.mod (h i) (k i)).congr fun x => ?_
  dsimp only
  rw [Nat.mul_mod_mul_right,Nat.mod_eq_sub_mod (hl x),Nat.mod_eq_of_lt (hu x)]

theorem Expanded.one (h : Expanded L A p a) (hl : 0 < L) : Present L A p a :=
  (h 1 hl).congr fun _ => one_mul _

theorem Expanded.visible (h : Expanded L A p (fun _ => 1)) (hl : 0 < L) : Visible L A p :=
  fun i => (h.one hl i).congr fun _ => by simp

structure Centered (L : ℕ) (A : Encoding X) (p : X → Pair)
    (c f : X → ℕ) : Prop where
  plus : Present L A p (fun x => c x+f x)
  minus : Present L A p (fun x => c x-f x)

theorem Centered.choose {q : X → Prop} [DecidablePred q] (ht : Test A q)
    (h : Centered L A p c f) (k : Centered L A p c g) :
    Centered L A p c (fun x => if q x then f x else g x) :=
  ⟨(Present.choose ht h.plus k.plus).congr fun x => by split <;> rfl,
    (Present.choose ht h.minus k.minus).congr fun x => by split <;> rfl⟩

theorem Centered.le (h : Centered L A p c f) (k : Centered L A p c g) :
    Test A (fun x => f x ≤ g x) :=
  (h.plus.le k.plus).congr fun _ => Nat.add_le_add_iff_left

theorem Centered.zero (h : Present L A p c) :
    Centered L A p c (fun _ => 0) := ⟨h,h⟩

theorem Centered.read (h : Centered L A p c f) (hc : Present L A p c)
    (hs : ∀ x, f x < c x) : Present L A p f := by
  have ht := h.plus.diff hc (fun x => Nat.le_add_right ..) (fun x => by simpa using hs x)
  exact ht.congr fun x => Nat.add_sub_cancel_left _ _

theorem Centered.start (hc : Expanded L A p c) (hf : Expanded L A p (fun x => c x+f x))
    (hp : ∀ x, 0 < c x) (hs : ∀ x, 64*f x ≤ c x) (hn : 0 < n) (hl : 8*n ≤ L) :
    Centered L A p (fun x => n*c x) f := by
  have bound (x : X) : 64*(n*f x) ≤ n*c x ∧ f x ≤ n*f x ∧ 0 < n*c x :=
    ⟨by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (hs _),
      Nat.le_mul_of_pos_left _ hn,Nat.mul_pos hn (hp _)⟩
  have du (r s : ℕ) (hr : 2*n ≤ r ∧ r ≤ 3*n) (ht : 4*n ≤ s ∧ s ≤ 4*n+1) :
      Present L A p (fun x => r*c x-s*f x) := by
    have hh (x : X) : 2*(n*c x) ≤ r*c x ∧ r*c x ≤ 3*(n*c x) ∧
        4*(n*c x) ≤ s*c x ∧ s*f x ≤ 4*(n*f x)+f x := by
      obtain ⟨h₁,h₂⟩ := hr
      obtain ⟨h₃,h₄⟩ := ht
      rw [← mul_assoc,← mul_assoc,← mul_assoc 4 n (c x),← mul_assoc 4 n (f x),← Nat.succ_mul]
      exact ⟨Nat.mul_le_mul_right _ h₁,Nat.mul_le_mul_right _ h₂,Nat.mul_le_mul_right _ h₃,
        Nat.mul_le_mul_right _ h₄⟩
    refine ((hc (r+s) (by omega)).diff (hf s (by omega)) ?_ ?_).congr ?_
    all_goals
      intro x
      have := hh x
      have := bound x
      simp only [add_mul,mul_add]
      omega
  have h₁ := du (3*n) (4*n) (by omega) (by omega)
  have h₂ := du (3*n) (4*n+1) (by omega) (by omega)
  have h₃ := du (2*n) (4*n) (by omega) (by omega)
  have h₄ := du (2*n) (4*n+1) (by omega) (by omega)
  refine ⟨(h₁.diff h₄ ?_ ?_).congr ?_,(h₂.diff h₃ ?_ ?_).congr ?_⟩
  all_goals
    intro x
    have := bound x
    simp only [add_mul,one_mul,mul_assoc]
    omega


theorem Centered.add (h : Centered L A p (fun x => 3*c x) f)
    (k : Centered L A p (fun x => 2*c x) g)
    (hp : ∀ x, 0 < c x) (hs : ∀ x, 64*(f x+g x) ≤ c x) :
    Centered L A p c (fun x => f x+g x) := by
  refine ⟨(h.plus.diff k.minus ?_ ?_).congr ?_,(h.minus.diff k.plus ?_ ?_).congr ?_⟩
  all_goals
    intro x
    have := hs x
    have := hp x
    omega

theorem Centered.sub (h : Centered L A p (fun x => 3*c x) f)
    (k : Centered L A p (fun x => 2*c x) g)
    (hp : ∀ x, 0 < c x) (hs : ∀ x, 64*(f x+g x) ≤ c x)
    (ht : Test A (fun x => f x ≤ g x)) (hc : Present L A p c) :
    Centered L A p c (fun x => f x-g x) := by
  refine ⟨(Present.choose ht hc (h.plus.diff k.plus ?_ ?_)).congr ?_,
    (Present.choose ht hc (h.minus.diff k.minus ?_ ?_)).congr ?_⟩
  all_goals
    intro x
    have := hs x
    have := hp x
    try split
    all_goals omega

end ShortGCD.Acceleration.Packet
