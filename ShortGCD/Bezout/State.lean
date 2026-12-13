module

public import ShortGCD.Bezout.Combinations
public import ShortGCD.Bezout.Cancellation

@[expose] public section

/-! # Recovering signed Bézout coefficients with one fixed positive input
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

variable {n m k L b d D T r s g H a : ℕ} {x u v : Row m}

structure State (m : ℕ) where
  w : ℕ
  u : Row m

namespace State

variable {z z' : State m}

def start (a : ℕ) : State m := ⟨a,fun _ => 0⟩

/-- The common divisor is used only in the invariant. -/
structure Valid (a : ℕ) (x : Row m) (z : State m) : Prop where
  pos : 0 < z.w
  bounded : z.w ≤ a
  coeffs : ∀ i, z.u i < a
  multiple : gcd x ∣ z.w
  relation : form x z.u ≡ z.w [MOD a]

theorem begin_run {i : Fin m} (ha : 0 < x i) : Valid (x i) x (start (x i)) :=
  ⟨ha,le_rfl,fun _ => ha,common _ i,by simp [start,form,Nat.ModEq]⟩

def tryRow (T a : ℕ) (x v : Row m) (z : State m) : State m :=
  let q := coeff T z.w (form x v)
  ⟨cut T z.w (form x v),adjust a q (q*form x v / z.w) v z.u⟩

lemma scaled (hd : ∀ i, g ∣ x i) (hg : 0 < g) (T : ℕ) (v : Row m) (b : ℕ) :
    cut T (g*b) (form x v) = g*cut T b (form (fun i => x i/g) v) := by
  rw [← scaling hg,← scale]
  simp only [Nat.mul_div_cancel' (hd _)]

theorem update (h : Valid a x z) (v : Row m) (T : ℕ)
    (hp : 0 < (tryRow T a x v z).w) : Valid a x (tryRow T a x v z) := by
  have ha := h.pos.trans_le h.bounded
  refine ⟨hp,(Nat.mod_lt _ h.pos).le.trans h.bounded,fun _ => Nat.mod_lt _ ha,?_,?_⟩
  · exact (Nat.dvd_mod_iff h.multiple).mpr (dvd_mul_of_dvd_right
      (dvd_sum fun i _ => dvd_mul_of_dvd_left (common x i) _) _)
  · exact remainder_form ha h.relation _ v

/-- One computable test suffices even for a completely adversarial table. -/
def accepts (x : Row m) (z : State m) := ∀ i, x i % z.w = 0

theorem accepts_iff (h : Valid a x z) : accepts x z ↔ z.w = gcd x := by
  constructor
  · intro ha
    exact Nat.dvd_antisymm (divides.mpr (fun i => Nat.dvd_of_mod_eq_zero (ha i)))
      h.multiple
  intro he i
  rw [he]
  exact Nat.mod_eq_zero_of_dvd (common _ _)

def correction (a : ℕ) (x : Row m) (z : State m) := (a+form x z.u-z.w)/a

theorem identity (h : Valid a x z) :
    a+form x z.u = z.w+a*correction a x z := by
  have hb : z.w ≤ a+form x z.u := h.bounded.trans (Nat.le_add_right ..)
  have hm : z.w ≡ a+form x z.u [MOD a] :=
    h.relation.symm.trans (by rw [add_comm]; exact (Nat.add_mod_right ..).symm)
  rw [correction,Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hb).mp hm),Nat.add_sub_of_le hb]

theorem size (h : Valid a x z) (hx : ∀ i, x i < 2^n) :
    correction a x z ≤ 1+m*2^n := by
  have hl : form x z.u ≤ m*(2^n*a) := by
    have he := sum_le_sum (s:=univ) fun i _ => Nat.mul_le_mul (hx i).le (h.coeffs i).le
    rwa [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at he
  apply Nat.div_le_of_le_mul
  calc
    _ ≤ a+form x z.u := Nat.sub_le ..
    _ ≤ a+m*(2^n*a) := Nat.add_le_add_left hl _
    _ = _ := by ring

end State

end ShortGCD.Bezout
