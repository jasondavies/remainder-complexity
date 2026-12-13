module

public import ShortGCD.Unimodular
public import ShortGCD.Acceleration.Packet.Digits

@[expose] public section

/-! # A finite family of exact gcd reductions

Each candidate has determinant of absolute value one. A rational
approximation guarantees a candidate whose first row contracts by
the fixed factor required by the arithmetic circuit.
-/

noncomputable section

namespace ShortGCD.Acceleration.Packet

open FixedRegister.Pulses
open scoped Classical

variable {L : ℕ}

theorem row_dist (p q x y : ℕ) : Grid.row p q x y = Nat.dist (p*x) (q*y) := by
  apply Nat.cast_injective (R:=ℝ)
  rw [dist_cast,abs_sub_comm]
  push_cast
  simpa using (Grid.row_scaled p q x y (a:=1) (by norm_num : (0:ℝ) < 1)).symm

theorem row_bound {p q x y : ℕ} (hp : p ≤ cut L+1) (hq : q ≤ cut L+1) (hy : y ≤ x) :
    Grid.row p q x y ≤ (cut L+1)*x := by
  have := Nat.mul_le_mul_right x hp
  have := Nat.mul_le_mul hq hy
  rw [row_dist,Nat.dist]
  omega

theorem row_mul (p q x y a : ℕ) :
    Grid.row p q (a*x) (a*y) = a*Grid.row p q x y := by
  rw [row_dist,row_dist,mul_left_comm p,mul_left_comm q,Nat.dist_mul_left]

structure Choice (L : ℕ) where
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ
  hp : p ≤ cut L+1
  hq : q ≤ cut L+1
  hr : r ≤ cut L+1
  hs : s ≤ cut L+1
  frame : Grid.Frame p q r s

namespace Choice

instance (L : ℕ) : Finite (Choice L) := by
  let f : Choice L → Fin (cut L+2) × Fin (cut L+2) × Fin (cut L+2) × Fin (cut L+2) :=
    fun c => (⟨c.p,Nat.lt_succ_of_le c.hp⟩,⟨c.q,Nat.lt_succ_of_le c.hq⟩,
      ⟨c.r,Nat.lt_succ_of_le c.hr⟩,⟨c.s,Nat.lt_succ_of_le c.hs⟩)
  refine Finite.of_injective f ?_
  rintro ⟨a,b,c,d,h,h',h'',h''',e⟩ ⟨a',b',c',d',_,_,_,_,_⟩
  simp only [f,Prod.mk.injEq,Fin.mk.injEq]
  rintro ⟨rfl,rfl,rfl,rfl⟩
  rfl

variable (c : Choice L)

def first (x y : ℕ) := Grid.row c.p c.q x y
def second (x y : ℕ) := Grid.row c.r c.s x y
def good (x y : ℕ) := cut L*c.first x y ≤ x

theorem preserve (x y : ℕ) :
    Nat.gcd (c.first x y) (c.second x y) = Nat.gcd x y := c.frame.preserve x y

theorem good_mul {x y : ℕ} (h : c.good x y) (a : ℕ) : c.good (a*x) (a*y) := by
  unfold good first
  rw [row_mul,mul_left_comm]
  exact Nat.mul_le_mul_left _ h

theorem exists_good (L : ℕ) {x y : ℕ} (hy : y < x) :
    ∃ c : Choice L, c.good x y := by
  have hx : (0:ℝ) < x := by exact_mod_cast Nat.zero_lt_of_lt hy
  obtain ⟨t,ht,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le ((y:ℝ)/x) (cut_pos L)
  have hd : (0:ℝ) < t.den := by exact_mod_cast t.pos
  have hm := (le_div_iff₀ (by positivity : 0 < (((cut L:ℕ):ℝ)+1)*t.den)).mp ht
  rw [Rat.cast_def] at hm
  let e := (t.den:ℝ)*y-t.num*x
  have h : |e| * ((cut L:ℝ)+1) ≤ x := by
    have he : e = ((y:ℝ)/x-(t.num:ℝ)/t.den)*t.den*x := by unfold e; field_simp
    rw [he,abs_mul,abs_mul,abs_of_pos hd,abs_of_pos hx]
    nlinarith only [mul_le_mul_of_nonneg_right hm hx.le]
  have hsmall : |e| < x := by
    have hc : (0:ℝ) < cut L := by exact_mod_cast cut_pos L
    by_contra! hf
    nlinarith [mul_pos (hx.trans_le hf) hc]
  have hlo : 0 ≤ t.num := by
    by_contra! hf
    have hl : (t.num:ℝ) ≤ -1 := by exact_mod_cast (show t.num ≤ -1 by omega)
    unfold e at hsmall
    linarith [abs_lt.mp hsmall, mul_le_mul_of_nonneg_right hl hx.le,
      mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) y)]
  have hhi : t.num ≤ t.den := by
    by_contra! hf
    have hu : (t.den:ℝ)+1 ≤ t.num := by exact_mod_cast hf
    unfold e at hsmall
    linarith [abs_lt.mp hsmall,mul_le_mul_of_nonneg_right hu hx.le,
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy.le) hd.le]
  obtain ⟨r,s,H⟩ := Grid.frame_of_coprime t.reduced t.pos
  have := H.bound
  have := H.companion
  refine ⟨⟨t.num.natAbs,t.den,r,s,by omega,by omega,by omega,by omega,H⟩,?_⟩
  change cut L * Grid.row t.num.natAbs t.den x y ≤ x
  have he : (t.num.natAbs:ℝ) = t.num := by
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg (by exact_mod_cast hlo)]
  have hz : (Grid.row t.num.natAbs t.den x y:ℝ) = |e| := by
    rw [row_dist,dist_cast,abs_sub_comm,Nat.cast_mul,Nat.cast_mul,he]
  have hf : (cut L:ℝ) * Grid.row t.num.natAbs t.den x y ≤ x := by
    rw [hz]
    linarith [abs_nonneg e]
  exact_mod_cast hf

end Choice

open Deterministic

variable {t t' m n j : ℕ} {X Y : Type} {A : Encoding X} {x y : X → ℕ} {u v : X → ℝ}

abbrev Encoded (L : ℕ) (A : Encoding X) (x : X → ℕ) (t : ℕ) (z : X → ℕ) :=
  Shift L A x t (fun a => (z a:ℝ))

variable {z w : X → ℕ}

theorem Encoded.raw (h : Encoded L A x t z) (hx : Source L A x) (ht : t ≤ 24) :
    Natural A z := h.bare hx ht (fun _ => Nat.cast_nonneg _)

theorem small_nat (h : ∀ a, z a ≤ width L*x a) : Small L x (fun a => (z a:ℝ)) := by
  intro a
  simp only [Nat.abs_cast]
  exact_mod_cast h a

theorem Encoded.times (h : Encoded L A x t z) (hx : Source L A x)
    (ht : t+2*n ≤ 24) (hm : m < radix L^n)
    (hs : ∀ a, m*z a ≤ width L*x a) : Encoded L A x (t+2*n) (fun a => m*z a) := by
  refine (h.scale hx ht hm ?_).congr (fun _ => (Nat.cast_mul ..).symm)
  simpa only [Nat.cast_mul] using small_nat hs

theorem Encoded.plus_num (h : Encoded L A x t z) (g : Encoded L A x t w) (hx : Source L A x)
    (ht : t < 24) (hs : ∀ a, z a+w a ≤ width L*x a) :
    Encoded L A x (t+1) (fun a => z a+w a) := by
  refine (h.add g hx ht ?_).congr (fun _ => (Nat.cast_add ..).symm)
  simpa only [Nat.cast_add] using small_nat hs

theorem Encoded.gap (h : Encoded L A x t z) (k : Encoded L A x t w)
    (hx : Source L A x) (ht : t < 24) :
    Encoded L A x (t+1) (fun a => Nat.dist (z a) (w a)) := by
  have hs : Small L x (fun a => (z a:ℝ)+ -(w a:ℝ)) := by
    intro a
    have h₁ := (abs_le.mp (h.small a)).2
    have h₂ := (abs_le.mp (k.small a)).2
    apply abs_le.mpr
    dsimp only
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (z a),Nat.cast_nonneg (α:=ℝ) (w a)]
  exact ((h.add k.neg hx ht hs).abs hx).congr
    fun a => (by rw [dist_cast,sub_eq_add_neg])

theorem Input.row (h : Input L A x y) {p q : ℕ} (hp : p ≤ cut L+1) (hq : q ≤ cut L+1) :
    Encoded L A x 7 (fun a => Grid.row p q (x a) (y a)) := by
  have hx : Encoded L A x 0 x := h.1.start
  have hy : Encoded L A x 0 y := h.start
  have h₁ := hx.times h.1 (n:=3) (by decide) (hp.trans_lt (high L))
    (fun a => Nat.mul_le_mul_right _ (hp.trans (digit_bound _)))
  have h₂ := hy.times h.1 (n:=3) (by decide) (hq.trans_lt (high L))
    (fun a => Nat.mul_le_mul (hq.trans (digit_bound _)) (h.2.1 a).le)
  exact (h₁.gap h₂ h.1 (by decide)).congr fun a => by simp only [row_dist]

theorem Input.test (h : Input L A x y) (c : Choice L) :
    Test A (fun a => c.good (x a) (y a)) := by
  have h₁ := h.row c.hp c.hq
  have h₂ := h₁.times h.1 (n:=3) (m:=cut L) (by decide) (by have := high L; omega)
    (fun a => (Nat.mul_le_mul_left _ (row_bound c.hp c.hq (h.2.1 a).le)).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (square L)))
  have hx : Encoded L A x 0 x := h.1.start
  exact Natural.le (h₂.raw h.1 (by decide)) (hx.raw h.1 (by decide))

end ShortGCD.Acceleration.Packet
