module

public import ShortGCD.Acceleration.Packet.Multipliers
public import ShortGCD.Acceleration.Binary.Expr

@[expose] public section

/-! # Simulating a fixed integer circuit

The cost is a finite upper bound for both the size of a circuit's
values relative to the input scale and the amplification needed to
make its output available at a larger scale.
-/

noncomputable section

namespace ShortGCD.Acceleration.Packet

open Deterministic
open scoped Classical

variable {L n : ℕ} {X : Type} {A : Encoding X} {p : X → Pair} {a b c f g : X → ℕ}

variable {S : Binary.Shape} {e : X → Binary.Env S}

def cost : Binary.Expr S → ℕ
  | .get _ | .zero | .one => 8
  | .add u v | .sub u v => 3*(cost u+cost v)
  | .mux t u v => 3*(cost t+cost u+cost v)

theorem cost_min (q : Binary.Expr S) : 8 ≤ cost q := by
  induction q <;> rw [cost] <;> omega

structure Fits (c : X → ℕ) (e : X → Binary.Env S) : Prop where
  large : ∀ x, 64 ≤ c x
  small : ∀ i x, 64*e x i ≤ c x

theorem Fits.bound (h : Fits c e) (q : Binary.Expr S) (x : X) :
    64*q.eval (e x) ≤ cost q*c x := by
  induction q with
  | get i => rw [Binary.Expr.eval,cost]; have := h.small i x; omega
  | zero => rw [Binary.Expr.eval]; simp
  | one => rw [Binary.Expr.eval,cost]; have := h.large x; omega
  | add _ _ _ _ | sub _ _ _ _ =>
    rw [Binary.Expr.eval,cost,mul_assoc,add_mul]
    omega
  | mux _ _ _ _ _ _ =>
    rw [Binary.Expr.eval,cost,mul_assoc,add_mul,add_mul]
    split <;> omega

structure Loaded (L : ℕ) (A : Encoding X) (p : X → Pair)
    (c : X → ℕ) (e : X → Binary.Env S) : Prop extends Fits c e where
  base : Expanded L A p c
  unit : Expanded L A p (fun x => c x+1)
  reg : ∀ i, Expanded L A p (fun x => c x+e x i)

theorem Centered.change {f' c' : X → ℕ} (h : Centered L A p c f)
    (hc : ∀ x, c x = c' x) (hf : ∀ x, f x = f' x) : Centered L A p c' f' := by
  rwa [← funext hc,← funext hf]

theorem Loaded.pos (h : Loaded L A p c e) (x : X) : 0 < c x :=
  Nat.zero_lt_of_lt (h.large x)

theorem Loaded.eval (h : Loaded L A p c e) (q : Binary.Expr S) (hn : cost q ≤ n)
    (hl : cost q*n ≤ L) :
    Centered L A p (fun x => n*c x) (fun x => q.eval (e x)) := by
  have hb := cost_min q
  have hp : 0 < n := by omega
  have hf : n ≤ L := (Nat.le_mul_of_pos_left _ (by omega : 0 < cost q)).trans hl
  induction q generalizing n with
  | get i =>
    exact Centered.start h.base (h.reg i) h.pos (h.small i) hp hl
  | zero => exact Centered.zero (h.base n hf)
  | one =>
    exact Centered.start h.base h.unit h.pos (fun x => by simpa [Binary.Expr.eval] using h.large x) hp hl
  | add u v hu hv | sub u v hu hv =>
    rw [cost] at hn hl
    rw [mul_assoc,add_mul] at hl
    have h₁ : cost u*(3*n) ≤ L := by rw [mul_left_comm]; omega
    have h₂ : cost v*(2*n) ≤ L := by rw [mul_left_comm]; omega
    have a := hu (n:=3*n) (by omega) h₁ (cost_min _) (by omega)
      ((Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt (cost_min u))).trans h₁)
    have b := hv (n:=2*n) (by omega) h₂ (cost_min _) (by omega)
      ((Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt (cost_min v))).trans h₂)
    have ha := a.change (c':=fun x => 3*(n*c x)) (f':=fun x => u.eval (e x))
      (fun _ => mul_assoc ..) (fun _ => rfl)
    have hk := b.change (c':=fun x => 2*(n*c x)) (f':=fun x => v.eval (e x))
      (fun _ => mul_assoc ..) (fun _ => rfl)
    have hc (x : X) := Nat.mul_pos hp (h.pos x)
    have hs (x : X) : 64*(u.eval (e x)+v.eval (e x)) ≤ n*c x := by
      rw [mul_add]
      apply (Nat.add_le_add (h.toFits.bound u x) (h.toFits.bound v x)).trans
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    first
    | exact ha.add hk hc hs
    | have ha' := hu (n:=n) (by omega) (by omega) (cost_min _) hp hf
      have hk' := hv (n:=n) (by omega) (by omega) (cost_min _) hp hf
      exact ha.sub hk hc hs (ha'.le hk') (h.base _ hf)
  | mux t u v ht hu hv =>
    rw [cost] at hn hl
    rw [mul_assoc,add_mul,add_mul] at hl
    have q := ht (n:=n) (by omega) (by omega) (cost_min _) hp hf
    have a := hu (n:=n) (by omega) (by omega) (cost_min _) hp hf
    have b := hv (n:=n) (by omega) (by omega) (cost_min _) hp hf
    have test := (q.le (Centered.zero (h.base n hf))).congr
      (q:=fun x => t.eval (e x) = 0) (fun x => by omega)
    exact Centered.choose test a b

end ShortGCD.Acceleration.Packet
