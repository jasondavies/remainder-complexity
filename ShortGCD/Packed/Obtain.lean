module

public import ShortGCD.Packed.Startup
public import ShortGCD.Packed.Sides

@[expose] public section

/-! # Paying for the expressions that produce a packet -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

namespace Prefix
open Acceleration Acceleration.Packet

variable {S : Finset ℝ} {U : Finset ℕ} {ℓ m d n a b j : ℕ}

def expense (d : ℕ) := 2^(d+1)-1

theorem reach (h : Get (· ∈ U) d a) (hs : ∀ b ∈ U, Calc S 1 ↑b) :
    Calc S (expense d) ↑a := by
  induction h with
  | @leaf d x h => exact (hs _ h).cost (by
      unfold expense
      have : 0 < (2:ℕ)^d := by positivity
      rw [pow_succ]; omega)
  | @reduce d x y _ _ _ h₁ h₂ =>
    apply (Printing.mod_nat h₁ h₂).cost
    unfold expense
    have h : 0 < (2:ℕ)^(d+1) := by positivity
    rw [pow_succ _ (d+1)]
    omega

theorem get_bound (h : Get (· ∈ U) d a) (hs : ∀ b ∈ U, b ≤ m) :
    a ≤ m := by
  induction h with
  | leaf h => exact hs _ h
  | reduce _ _ _ h₁ _ => exact (Nat.mod_le ..).trans h₁

open Deterministic Deterministic.Kind

def slotCount {X : Type} (D : Encoding X) := Nat.card (D.shape.slot data)+1

theorem assemble_cells {X : Type} (D : Encoding X) (x : X) (hm : (m:ℝ) ∈ S)
    (h : ∀ i, Calc S (expense d) (D.store x data i)) :
    Route S (slotCount D * expense d) (Expressions.cells D x) := by
  let _ := Fintype.ofFinite (D.shape.slot data)
  have hd : #(Expressions.cells D x) ≤ slotCount D := by
    rw [slotCount,Nat.card_eq_fintype_card]
    exact cons_card (card_image_le.trans card_univ.le)
  refine (Route.gather (n:=expense d) ?_).cost (Nat.mul_le_mul_right _ hd)
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · have he := Printing.mod_nat (Calc.get hm) (.get hm)
    rw [Nat.mod_self,Nat.cast_zero] at he
    exact (Route.get he).cost (by
      unfold expense
      rw [pow_succ]
      have := Nat.one_le_pow d 2 (by decide)
      omega)
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact Route.get (h i)

theorem one_item (q : Pair)
    (h₁ : ∀ t, 0 < t → t ≤ size ℓ → Get (· ∈ U) d (t*q.x))
    (h₂ : ∀ t ≤ size ℓ, Get (· ∈ U) d (q.y+t*q.x))
    (hs : ∀ b ∈ U, Calc S 1 ↑b) (i : Index ℓ) :
    Calc S (expense d) (q.item ℓ i) := by
  cases i with
  | none =>
    change Calc S _ ↑(tag ℓ*q.x+q.y:ℕ)
    rw [add_comm]
    exact reach (h₂ _ (tag_lt ℓ).le) hs
  | some i => exact reach (h₁ _ (Nat.succ_pos i.val) i.isLt) hs

def packetCost (ℓ d : ℕ) := slotCount (view ℓ)*expense d

theorem packet_cost (h : Acceleration.Ready (· ∈ U) d (size ℓ) j)
    (hs : ∀ b ∈ U, Calc S 1 ↑b) (hu : ∀ b ∈ U, b ≤ m) (hm : (m:ℝ) ∈ S) :
    ∃ q : Pair, q.x ≤ m ∧ q.gcd ≤ j ∧
      Route S (packetCost ℓ d) (Printing.packet ℓ q) := by
  obtain ⟨x,y,_,hy,hg,h₁,h₂⟩ := h
  let q : Pair := ⟨x,y,hy⟩
  have hx : x ≤ m := by
    have h₀ := get_bound (h₁ 1 Nat.one_pos (pow_pos (positive ℓ) _)) hu
    simpa using h₀
  exact ⟨q,hx,hg,assemble_cells (view ℓ) q hm (one_item q (ℓ:=ℓ) h₁ h₂ hs)⟩

end Prefix

end ShortGCD.Packed
