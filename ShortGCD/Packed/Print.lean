module

public import ShortGCD.Packed.Expressions
public import ShortGCD.Acceleration.Packet.Attach

@[expose] public section

/-! # Binary constants from a fixed packet

A bank carries one integer. Every binary choice makes the same
update to the pair, so even independent runs writing different
integers finish with an identical pair.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset

namespace Printing

open Expressions Deterministic Acceleration Acceleration.Packet

abbrev num := Binary.Encoding.num (id : ℕ → ℕ)
abbrev registers := Bank num
def state (L : ℕ) (b : registers) := cells (Bank.view L num) b
def packet (L : ℕ) (p : Pair) := cells (view L) p

theorem view_valid (L : ℕ) : Valid (view L) := fun _ _ => Nat.cast_nonneg _
theorem registers_valid (L : ℕ) : Valid (Bank.view L num) := fun _ _ => Nat.cast_nonneg _

def addDigit (i n : ℕ) := n+n+i

theorem add_digit (i : ℕ) : Binary.Maps num num (addDigit i) := by
  have h := Binary.Read.input (id : ℕ → ℕ)
  exact Binary.Maps.num ((h.add h).add (.const _ i))

variable {L C i j : ℕ}

def Writes (L C : ℕ) : Prop :=
  ∀ (p : Pair) (j : ℕ), ∃ q : Pair, q.gcd = p.gcd ∧ q.x ≤ p.x ∧
    ∀ a < 2^j, ∃ b : registers, b.pair = q ∧ b.state = a ∧
      Route (packet L p) (C*(j+1)) (state L b)

theorem append (g : Gate num num (addDigit i)) (hg : g.n*g.n ≤ L) :
    ∃ C, ∀ b : registers, ∃ b' : registers,
      b'.pair = b.pair.next L ∧ b'.state = addDigit i b.state ∧
      Route (state L b) C (state L b') := by
  obtain ⟨C,hC⟩ := Expressions.maps (g.maps L hg) (registers_valid L)
  exact ⟨C,fun b => ⟨g.move L b,rfl,rfl,hC _⟩⟩

theorem writes (g₀ : Gate num num (addDigit 0)) (g₁ : Gate num num (addDigit 1))
    (hl : 65 ≤ L) (h₀ : g₀.n*g₀.n ≤ L) (h₁ : g₁.n*g₁.n ≤ L) :
    ∃ C, Writes L C := by
  obtain ⟨c,hc⟩ := Expressions.maps (begin_maps (B:=num) 0 (fun _ => rfl) hl) (view_valid L)
  obtain ⟨u,hu⟩ := append g₀ h₀
  obtain ⟨v,hv⟩ := append g₁ h₁
  let C := c+u+v
  have step (b : registers) (i : ℕ) (hi : i ≤ 1) : ∃ b' : registers,
      b'.pair = b.pair.next L ∧ b'.state = addDigit i b.state ∧
      Route (state L b) C (state L b') := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · obtain ⟨t,he,ha,ht⟩ := hu b
      exact ⟨t,he,ha,ht.cost (by unfold C; omega)⟩
    · obtain ⟨t,he,ha,ht⟩ := hv b
      exact ⟨t,he,ha,ht.cost (by unfold C; omega)⟩
  refine ⟨C,fun p j => ?_⟩
  induction j with
  | zero =>
    refine ⟨p.next L,p.next_gcd L,p.next_le L,fun a ha => ?_⟩
    have he : a = 0 := by simpa using ha
    exact ⟨beginAt (B:=num) L 0 (fun _ => rfl) p,rfl,he.symm,
      (hc p).cost (by unfold C; omega)⟩
  | succ j ih =>
    obtain ⟨q,hg,hx,hq⟩ := ih
    refine ⟨q.next L,(q.next_gcd L).trans hg,(q.next_le L).trans hx,fun a ha => ?_⟩
    rw [pow_succ] at ha
    obtain ⟨b,he,ha,hb⟩ := hq (a/2) (by omega)
    obtain ⟨b',h₁,h₂,h₃⟩ := step b (a%2) (by omega)
    rw [he] at h₁
    rw [addDigit,ha] at h₂
    rw [Nat.mul_succ C (j+1)]
    exact ⟨b',h₁,by omega,hb.trans h₃⟩

end Printing

end ShortGCD.Packed
