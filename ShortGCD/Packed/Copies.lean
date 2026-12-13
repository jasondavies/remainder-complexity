module

public import ShortGCD.Packed.Print

@[expose] public section

/-! # Returning arbitrary scaled copies and attaching one mixed value -/

noncomputable section

namespace ShortGCD.Packed

open Finset

namespace Printing

open Expressions Deterministic Acceleration Acceleration.Packet

variable {L C i j : ℕ}

def copies (p : Pair) (a : ℕ) : Finset ℝ :=
  {↑(a*p.x:ℕ),↑(a*(16*p.x+p.y):ℕ)}

def Ready (L C : ℕ) :=
  ∀ (p : Pair) (j : ℕ), Route (packet L p) (C*(j+1)) {↑p.gcd} ∨
    ∃ q : Pair, q.gcd = p.gcd ∧ q.x ≤ p.x ∧
      ∀ a < 2^j, Route (packet L p) (C*(j+1)) (copies q a)

theorem copies_route (g : Gate num num id) (hg : g.n*g.n ≤ L) :
    ∃ C, ∀ b : registers, 0 < b.pair.first L →
      Route (state L b) C (copies (b.pair.next L) b.state) := by
  have h := g.read L hg ()
  have hv : Valid ((Bank.view L num).pull
      (Subtype.val : Live L (Bank.pair (B:=num)) → registers)) :=
    fun x => registers_valid L x.val
  obtain ⟨a,ha⟩ := expression h.raw hv
  obtain ⟨b,hb⟩ := expression h.tagged hv
  refine ⟨a+b,fun x hx => ?_⟩
  have ht := (ha ⟨x,hx⟩).pair (hb ⟨x,hx⟩)
  rw [singleton_union] at ht
  exact ht

theorem ready : ∃ L C, 65 ≤ L ∧ Ready L C := by
  obtain ⟨g₀⟩ := gate (add_digit 0)
  obtain ⟨g₁⟩ := gate (add_digit 1)
  obtain ⟨g⟩ := gate (Binary.Maps.id num)
  let L := 65+g₀.n*g₀.n+g₁.n*g₁.n+g.n*g.n
  obtain ⟨c,hc⟩ := writes (L:=L) g₀ g₁ (by unfold L; omega)
    (by unfold L; omega) (by unfold L; omega)
  obtain ⟨u,hu⟩ := copies_route (L:=L) g (by unfold L; omega)
  obtain ⟨v,hv⟩ := expression (Bank.visible L num).rows.2 (registers_valid L)
  refine ⟨L,c+u+v,by unfold L; omega,fun p j => ?_⟩
  obtain ⟨q,he,hx,hq⟩ := hc p j
  have hcost : c*(j+1)+u+v ≤ (c+u+v)*(j+1) := by
    rw [Nat.mul_succ,Nat.mul_succ (c+u+v),add_mul,add_mul]
    omega
  rcases Nat.eq_zero_or_pos (q.first L) with hz|hz
  · obtain ⟨b,hb,_,ht⟩ := hq 0 (by positivity)
    have h : Route (state L b) v {↑(b.pair.second L)} := hv b
    rw [hb,q.finish L hz,he] at h
    exact .inl ((ht.trans h).cost (by omega))
  right
  refine ⟨q.next L,(q.next_gcd L).trans he,(q.next_le L).trans hx,fun a ha => ?_⟩
  obtain ⟨b,hb,he,ht⟩ := hq a ha
  have h := hu b (by rw [hb]; exact hz)
  rw [hb,he] at h
  exact (ht.trans h).cost (by omega)

end Printing

end ShortGCD.Packed
