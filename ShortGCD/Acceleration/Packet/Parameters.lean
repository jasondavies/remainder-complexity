module

public import ShortGCD.Deterministic.Expr

@[expose] public section

/-! # Fixed scales for a remainder circuit

The amplification L and all the scales defined here are fixed
before receiving the inputs. There are 24 layers of arithmetic
on displacements within one circuit.
-/

noncomputable section

namespace ShortGCD.Acceleration.Packet

open scoped Classical

variable {L t : ℕ}

def radix (L : ℕ) := 16^27*(L+4)
def cut (L : ℕ) := radix L^2
def width (L : ℕ) := (L+4)*radix L^4
def size (L : ℕ) := radix L^6
def center (L t : ℕ) := 16^(25-t)*width L
def tag (L : ℕ) := 3*center L 0

theorem room (L : ℕ) : L+4 ≤ radix L :=
  Nat.le_mul_of_pos_left _ (by decide)

theorem tall (L : ℕ) : 16^27 ≤ radix L :=
  Nat.le_mul_of_pos_right _ (by omega)

theorem big (L : ℕ) : 64 ≤ radix L := le_trans (by decide) (tall L)
theorem positive (L : ℕ) : 0 < radix L := Nat.zero_lt_of_lt (big L)
theorem cut_pos (L : ℕ) : 0 < cut L := pow_pos (positive L) _
theorem width_pos (L : ℕ) : 0 < width L := Nat.mul_pos (by omega) (pow_pos (positive L) _)

theorem center_pos (L t : ℕ) : 0 < center L t := Nat.mul_pos (by positivity) (width_pos L)

theorem center_room (ht : t ≤ 24) : 16*width L ≤ center L t :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n:=16) (i:=1) (by decide) (by omega))

theorem center_le (L t : ℕ) : center L t ≤ center L 0 :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem shrink (ht : t < 24) : center L t = 16*center L (t+1) := by
  unfold center
  rw [show 25-t = 25-(t+1)+1 by omega,pow_succ',mul_assoc]

theorem fresh (L : ℕ) : (radix L+1)*center L 0 ≤ size L := by
  have hb : 2*16^25*(L+4) ≤ radix L :=
    Nat.mul_le_mul_right _ (by decide)
  have h := positive L
  dsimp only [center,width,Nat.sub_zero,size]
  calc
    _ ≤ 2*radix L*(16^25*((L+4)*radix L^4)) := Nat.mul_le_mul_right _ (by omega)
    _ = 2*16^25*(L+4)*(radix L*radix L^4) := by ring
    _ ≤ radix L*(radix L*radix L^4) := Nat.mul_le_mul_right _ hb
    _ = _ := by ring

theorem opening (L : ℕ) : 4*center L 0 ≤ size L :=
  (Nat.mul_le_mul_right _ (by have := big L; omega : 4 ≤ radix L+1)).trans (fresh L)

theorem tag_lt (L : ℕ) : tag L < size L := by
  have := opening L
  have := center_pos L 0
  unfold tag
  omega

theorem tag_large (L : ℕ) : 64 ≤ tag L := by
  have := center_room (L:=L) (t:=0) (by decide)
  have := center_pos L 0
  have h : 4 ≤ width L := (show 4 ≤ L+4 by omega).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (positive L) _))
  unfold tag
  omega

theorem high (L : ℕ) : cut L+1 < radix L^3 := by
  have := big L
  have ht := Nat.pow_le_pow_left this 2
  unfold cut
  rw [pow_succ _ 2]
  nlinarith

theorem range_lt (L : ℕ) : L*size L < radix L^7 := by
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_right (by have := room L; omega) (pow_pos (positive L) _)

theorem digit_bound (L : ℕ) : cut L+1 ≤ width L := by
  have h : radix L^3 ≤ radix L^4 := Nat.pow_le_pow_right (positive L) (by decide)
  exact (high L).le.trans (h.trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem square (L : ℕ) : cut L*(cut L+1) ≤ width L := by
  have h : 0 < radix L^2 := cut_pos L
  have h₁ := Nat.mul_le_mul_left (radix L^2) (show radix L^2+1 ≤ 2*radix L^2 by omega)
  unfold cut width
  exact h₁.trans ((le_of_eq (by ring : radix L^2*(2*radix L^2) = 2*radix L^4)).trans
    (Nat.mul_le_mul_right _ (by omega)))

theorem scaled (L : ℕ) : L*(cut L+1) ≤ radix L^4 := by
  rw [show radix L^4 = radix L * radix L^3 by ring]
  exact Nat.mul_le_mul (by have := room L; omega) (high L).le

theorem spread {w x : ℕ} (hs : cut L*w ≤ x) :
    L*size L*w ≤ L*radix L^4*x := by
  have ht := Nat.mul_le_mul_left (L*radix L^4) hs
  exact le_trans (le_of_eq (by unfold cut size; ring)) ht

end ShortGCD.Acceleration.Packet
