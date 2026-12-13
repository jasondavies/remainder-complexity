module

public import ShortGCD.Deterministic.Expr
public import ShortGCD.Acceleration.Packet.Offsets

@[expose] public section

/-! # Multiplying a bounded displacement

With two layers per digit, a fixed number of layers suffices for
every multiplier needed in a change of scale.
-/

noncomputable section

namespace ShortGCD.Acceleration.Packet

open Deterministic
open scoped Classical

variable {L t t' m n j : ℕ} {X Y : Type} {A : Encoding X} {x y : X → ℕ} {u v : X → ℝ}

theorem Small.coefficient (h : Small L x (fun a => (n:ℝ)*u a)) (hm : m ≤ n) :
    Small L x (fun a => (m:ℝ)*u a) := by
  intro a
  have hh := h a
  simp only [abs_mul,Nat.abs_cast] at hh ⊢
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (abs_nonneg _)).trans hh

theorem Shift.digit (h : Shift L A x t u) (hx : Source L A x)
    (ht : t < 24) (hm : m ≤ radix L) (hs : Small L x (fun a => (m:ℝ)*u a)) :
    Shift L A x (t+1) (fun a => (m:ℝ)*u a) := by
  have hb : Small L x (fun a => (m:ℝ)*u a+0) := by simpa using hs
  exact (h.step (hx.zero t) hx ht hm hs hb).congr fun _ => add_zero _

theorem Shift.lift (h : Shift L A x t u) (hx : Source L A x)
    (ht : t ≤ t') (hl : t' ≤ 24) : Shift L A x t' u := by
  induction t',ht using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    have hk := ih (by omega)
    exact (hk.digit hx hl (show 1 ≤ radix L from positive L) (by simpa using hk.small)).congr
      fun _ => by simp

theorem Shift.add (h : Shift L A x t u) (k : Shift L A x t v) (hx : Source L A x)
    (ht : t < 24) (hb : Small L x (fun a => u a+v a)) :
    Shift L A x (t+1) (fun a => u a+v a) := by
  exact (h.step k hx ht (show 1 ≤ radix L from positive L)
    (by simpa using h.small) (by simpa using hb)).congr fun _ => by simp

theorem Shift.scale (h : Shift L A x t u) (hx : Source L A x)
    (ht : t+2*n ≤ 24) (hm : m < radix L^n)
    (hs : Small L x (fun a => (m:ℝ)*u a)) :
    Shift L A x (t+2*n) (fun a => (m:ℝ)*u a) := by
  induction n generalizing m with
  | zero =>
    rw [pow_zero] at hm
    exact (hx.zero _).congr fun _ => by simp [show m = 0 by omega]
  | succ n ih =>
    rw [pow_succ] at hm
    have hp := positive L
    have hq := (Nat.div_lt_iff_lt_mul hp).mpr hm
    have hd := Nat.mod_lt m hp
    have he := Nat.div_add_mod m (radix L)
    have hk := ih (by omega) hq (hs.coefficient (Nat.div_le_self ..))
    have hl := h.lift hx (t':=t+2*n) (by omega) (by omega)
    have hb : Small L x (fun a => (radix L:ℝ)*((m/radix L:ℕ)*u a)) := by
      have h' := hs.coefficient (Nat.mul_div_le m (radix L))
      simpa only [Nat.cast_mul,mul_assoc] using h'
    have h₁ := hk.digit hx (by omega) le_rfl hb
    have h₂ := hl.digit hx (by omega) hd.le (hs.coefficient (Nat.mod_le ..))
    have eq (a : X) : (radix L:ℝ)*((m/radix L:ℕ)*u a)+(m%radix L:ℕ)*u a = m*u a := by
      rw [← mul_assoc,← add_mul,← Nat.cast_mul,← Nat.cast_add,he]
    rw [show t+2*(n+1) = t+2*n+1+1 by omega]
    exact (h₁.add h₂ hx (by omega) (fun a => by simp only [eq]; exact hs a)).congr eq

theorem Shift.abs (h : Shift L A x t u) (hx : Source L A x) :
    Shift L A x t (fun a => |u a|) := by
  have ht : Test A (fun a => 0 ≤ u a) :=
    ((hx.mid t).le h.plus).congr fun a => by simp
  refine ⟨fun a => by simp only [abs_abs]; exact h.small a,
    (ht.choose h.plus h.minus).congr fun a => ?_,
    (ht.choose h.minus h.plus).congr fun a => ?_⟩
  · by_cases e : 0 ≤ u a
    · simp [e,abs_of_nonneg e]
    · simp [e,abs_of_neg (not_le.mp e),sub_eq_add_neg]
  · by_cases e : 0 ≤ u a
    · simp [e,abs_of_nonneg e]
    · simp [e,abs_of_neg (not_le.mp e)]

theorem dist_cast (i j : ℕ) : (Nat.dist i j : ℝ) = |(i:ℝ)-j| := by
  rcases le_total i j with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

def Input (L : ℕ) (A : Encoding X) (x y : X → ℕ) :=
  Source L A x ∧ (∀ a, y a < x a) ∧ Natural A (fun a => tag L*x a+y a)

theorem Source.start (h : Source L A x) :
    Shift L A x 0 (fun a => (x a:ℝ)) := by
  have hc := center_pos L 0
  have hf := opening L
  refine ⟨?_,(h.base (j:=center L 0+1) (by omega)).congr ?_,
    (h.base (j:=center L 0-1) (by omega)).congr ?_⟩
  · intro a
    simp only [Nat.abs_cast]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast width_pos L)
  · intro a
    push_cast
    ring
  · intro a
    rw [Nat.cast_sub hc]
    push_cast
    ring

theorem Input.start (h : Input L A x y) :
    Shift L A x 0 (fun a => (y a:ℝ)) := by
  have hd := h.1.start.small
  have hf := opening L
  have hu : Small L x (fun a => (y a:ℝ)) := by
    intro a
    exact le_trans (b:=|(x a:ℝ)|) (by simp only [Nat.abs_cast]; exact_mod_cast (h.2.1 a).le) (hd a)
  refine ⟨hu,h.2.2.diff (h.1.base (j:=2*center L 0) (by omega)) ?_ ?_ ?_,
    (h.1.base hf).diff h.2.2 ?_ ?_ ?_⟩
  all_goals
    intro a
    have ha := (abs_le.mp (hu a)).2
    obtain ⟨hp,hs⟩ := h.1.slack (t:=0) (by decide) a
    try unfold tag
    push_cast
    linarith

end ShortGCD.Acceleration.Packet
