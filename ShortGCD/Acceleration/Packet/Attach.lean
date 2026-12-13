module

public import ShortGCD.Acceleration.Packet.Bank
public import ShortGCD.Acceleration.Binary.Setup

@[expose] public section

/-! # Attaching the small coordinate to an unbounded multiple

All large multipliers come from the integer program. Four of its
outputs provide the two remainders whose difference restores an
unscaled copy of the small coordinate.
-/

noncomputable section

namespace ShortGCD.Acceleration.Packet

open Deterministic Deterministic.Words
open scoped Classical

theorem quotient_one {a b r : ℕ} (he : a = b+r) (hl : r < b) : a%b = r := by
  rw [he,Nat.add_mod_left,Nat.mod_eq_of_lt hl]

theorem short_tag {x y : ℕ} (hy : y < x) (m L : ℕ) :
    (m*(tag L*x+y))%(m*((tag L-16)*x)) = m*(16*x+y) := by
  have ht := tag_large L
  have h : 18*x ≤ (tag L-16)*x := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_mod_mul_left]
  congr 1
  exact quotient_one (by rw [← add_assoc,← add_mul,Nat.sub_add_cancel (by omega)]) (by omega)

/-- The last remainder subtracts the two large results, leaving just
one unscaled copy of y. -/
theorem attach {x y m : ℕ} (hy : y < x) (hm : 0 < m) :
    ((m+1)*(16*x+y)%((11*m+16)*x)) % (m*(16*x+y)%(12*m*x)) = m*x+y := by
  have h₁ : x ≤ m*x := Nat.le_mul_of_pos_left _ hm
  have h₂ := Nat.mul_le_mul_left m hy.le
  have ha : m*(16*x+y)%(12*m*x) = 4*(m*x)+m*y := by
    apply quotient_one (by ring)
    rw [mul_assoc]
    omega
  have hb : (m+1)*(16*x+y)%((11*m+16)*x) = 5*(m*x)+(m+1)*y := by
    apply quotient_one (by ring)
    rw [add_mul,add_mul,mul_assoc 11,one_mul]
    omega
  rw [ha,hb]
  exact quotient_one (by ring) (by omega)

variable {L : ℕ} {X : Type} {A : Encoding X} {p : X → Pair} {a : X → ℕ}

theorem Present.raw (h : Present L A p a) : Natural A (fun u => a u*(p u).x) :=
  (h (baseIndex L)).congr fun u => by simp

theorem Present.tagged (h : Present L A p a) :
    Natural A (fun u => a u*(16*(p u).x+(p u).y)) := by
  have ht := tag_large L
  have hs := tag_lt L
  let j : Fin (size L) := ⟨tag L-17,by omega⟩
  apply (Natural.mod (h none) (h (some j))).congr
  intro u
  dsimp only [Pair.item,j]
  rw [show tag L-17+1 = tag L-16 by omega,short_tag (p u).lt]

theorem tag_ready (ha : Present L A p a)
    (hb : Present L A p (fun u => a u+1)) (hc : Present L A p (fun u => 12*a u))
    (hd : Present L A p (fun u => 11*a u+16)) (hp : ∀ u, 0 < a u) :
    Natural A (fun u => a u*(p u).x+(p u).y) :=
  (Natural.mod (Natural.mod hb.tagged hd.raw) (Natural.mod ha.tagged hc.raw)).congr
    fun u => congrArg Nat.cast (attach (p u).lt (hp u))

def beginWords (P : Package) (p : Pair) : Start := ⟨P,p.x,p.y,p.pos,p.lt.le⟩

theorem center_pos_word (P : Package) : 0 < P.initial Binary.centerSlot := by
  change 0 < Nat.fib (P.index+1+512) * P.K
  exact Nat.mul_pos (Nat.fib_pos.mpr (by omega)) P.kpos

theorem installed {P : X → Package}
    (h : ∀ i, Present L A p (fun u => Binary.target (P u).toSpecs i)) (j : SlotName) :
    Natural A (fun u => (beginWords (P u) (p u)).value j) := by
  rcases j with a|b|(_|_)
  · exact (h (.inl (.inl a))).raw
  · exact (h (.inl (.inr (.inl b)))).raw
  · exact (h (.inl (.inr (.inr false)))).raw
  · exact tag_ready (a:=fun u => (P u).initial Binary.centerSlot)
      (h (.inl Binary.centerSlot)) (h (.inr 0)) (h (.inr 1)) (h (.inr 2))
      (fun u => center_pos_word _)

end ShortGCD.Acceleration.Packet
