module

public import ShortGCD.Acceleration.Packet.Parameters

@[expose] public section

/-! # Three remainders for one digit

Signed displacements are interpreted over the reals. All operands
of the register circuit will be nonnegative integer values. Changing
the center allows one fixed small multiplier on a displacement.
-/

noncomputable section

namespace ShortGCD.Acceleration.Packet

open Deterministic
open scoped Classical

variable {L t t' m n j : ℕ} {X Y : Type} {A : Encoding X} {x y : X → ℕ} {u v : X → ℝ}

structure Source (L : ℕ) (A : Encoding X) (x : X → ℕ) : Prop where
  pos : ∀ a, 0 < x a
  pure : ∀ j ≤ size L, Natural A (fun a => j*x a)

def Small (L : ℕ) (x : X → ℕ) (u : X → ℝ) :=
  ∀ a, |u a| ≤ (width L:ℝ)*x a

structure Shift (L : ℕ) (A : Encoding X) (x : X → ℕ) (t : ℕ) (u : X → ℝ) : Prop where
  small : Small L x u
  plus : Datum A (fun a => (center L t:ℝ)*x a+u a)
  minus : Datum A (fun a => (center L t:ℝ)*x a-u a)

theorem Source.base (h : Source L A x) (hj : j ≤ size L) :
    Datum A (fun a => (j:ℝ)*x a) :=
  (h.pure j hj).congr fun _ => Nat.cast_mul ..

theorem Source.mid (h : Source L A x) (t : ℕ) :
    Datum A (fun a => (center L t:ℝ)*x a) :=
  h.base ((center_le _ _).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (opening _)))

theorem Source.slack (h : Source L A x) (ht : t ≤ 24) (a : X) :
    0 < (width L:ℝ)*x a ∧ 16*((width L:ℝ)*x a) ≤ (center L t:ℝ)*x a := by
  constructor
  · exact mul_pos (by exact_mod_cast width_pos L) (by exact_mod_cast h.pos a)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast center_room ht) (by positivity)

theorem Small.neg (h : Small L x u) : Small L x (fun a => -u a) :=
  fun a => by rw [abs_neg]; exact h a

theorem Shift.neg (h : Shift L A x t u) : Shift L A x t (fun a => -u a) :=
  ⟨h.small.neg,h.minus.congr fun _ => sub_eq_add_neg ..,h.plus.congr fun _ => by simp⟩

theorem Shift.congr (h : Shift L A x t u) (he : ∀ a, u a = v a) : Shift L A x t v :=
  (funext he : u = v) ▸ h

theorem Source.zero (h : Source L A x) (t : ℕ) : Shift L A x t (fun _ => 0) :=
  ⟨fun a => by simp; positivity, (h.mid t).congr fun _ => by simp, (h.mid t).congr fun _ => by simp⟩

theorem Shift.bare (h : Shift L A x t u) (hx : Source L A x)
    (ht : t ≤ 24) (hu : ∀ a, 0 ≤ u a) : Datum A u := by
  refine h.plus.diff (hx.mid t) (fun a => by ring) hu (fun a => ?_)
  have hh := (abs_le.mp (h.small a)).2
  obtain ⟨hp,hs⟩ := hx.slack ht a
  linarith

theorem Shift.mixed (h : Shift L A x t u) (k : Shift L A x t v) (hx : Source L A x)
    (ht : t < 24) (hm : m ≤ radix L) (hs : Small L x (fun a => (m:ℝ)*u a)) :
    Datum A (fun a => (center L (t+1):ℝ)*x a + ((m:ℝ)*u a+v a)) := by
  let d := center L (t+1)
  have hd : center L t = 16*d := shrink ht
  have h₁ : m*center L t+5*d ≤ size L := by
    apply le_trans _ (fresh L)
    rw [add_mul,one_mul]
    apply Nat.add_le_add (Nat.mul_le_mul hm (center_le ..))
    exact le_trans (by rw [hd]; omega : 5*d ≤ center L t) (center_le ..)
  have h₂ : 12*d ≤ size L :=
    (show 12*d ≤ center L t by omega).trans
      ((center_le ..).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (opening _)))
  have ha : Datum A (fun a => 5*((d:ℝ)*x a)+m*u a) := by
    refine (hx.base h₁).rem h.minus (fun _ => m) (fun a => ?_) (fun a => ?_) (fun a => ?_)
    · push_cast
      ring
    · obtain ⟨hp,hr⟩ := hx.slack ht a
      change _ ≤ (d:ℝ)*x a at hr
      linarith [(abs_le.mp (hs a)).1]
    · obtain ⟨hp,hr⟩ := hx.slack ht a
      change _ ≤ (d:ℝ)*x a at hr
      rw [hd]
      push_cast
      linarith [(abs_le.mp (h.small a)).2,(abs_le.mp (hs a)).2]
  have hb : Datum A (fun a => 4*((d:ℝ)*x a)-v a) := by
    refine k.minus.diff (hx.base h₂) (fun a => ?_) (fun a => ?_) (fun a => ?_)
    · rw [hd]
      push_cast
      ring
    · obtain ⟨hp,hr⟩ := hx.slack ht a
      change _ ≤ (d:ℝ)*x a at hr
      linarith [(abs_le.mp (k.small a)).2]
    · obtain ⟨hp,hr⟩ := hx.slack ht a
      change _ ≤ (d:ℝ)*x a at hr
      push_cast
      linarith [(abs_le.mp (k.small a)).1]
  refine ha.diff hb (fun a => by unfold d; ring) (fun a => ?_) (fun a => ?_)
  · obtain ⟨hp,hr⟩ := hx.slack ht a
    linarith [(abs_le.mp (hs a)).1,(abs_le.mp (k.small a)).1]
  · obtain ⟨hp,hr⟩ := hx.slack ht a
    unfold d
    linarith [(abs_le.mp (hs a)).2,(abs_le.mp (k.small a)).2]

theorem Shift.step (h : Shift L A x t u) (k : Shift L A x t v) (hx : Source L A x)
    (ht : t < 24) (hm : m ≤ radix L) (hs : Small L x (fun a => (m:ℝ)*u a))
    (hb : Small L x (fun a => (m:ℝ)*u a+v a)) :
    Shift L A x (t+1) (fun a => (m:ℝ)*u a+v a) := by
  have hs' : Small L x (fun a => (m:ℝ)* -u a) := fun a => by
    simp only [mul_neg,abs_neg]
    exact hs a
  exact ⟨hb,h.mixed k hx ht hm hs,(h.neg.mixed k.neg hx ht hm hs').congr fun _ => by ring⟩

end ShortGCD.Acceleration.Packet
