module

public import ShortGCD.Packed.Launch

@[expose] public section

/-! # Renewing both clocks after changing the second input

The new dividend c can be as large as N times the old main input.
Only coefficients of c in the reader have to allow this extra factor.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {A : Archive} {L : Menu} {S : Finset Item}
    {n i j k a : ℕ} {x w c : ℝ}

def refillCost := perTick*330+1

theorem batch_size (P : Kit M A k i j) :
    #(batch M A k i c w) ≤ 2^90 := by
  have h₁ := shelf_card (i:=i) (M:=M.atScale (k*w)) (A:=A) (c:=2^80) P.bound
  have h₂ := shelf_card (i:=i) (M:=M.atScale ((M.B^128:ℕ)*w)) (A:=A) (c:=2^80) P.bound
  have h := (card_union_le ..).trans (Nat.add_le_add h₁ h₂)
  exact (card_union_le ..).trans ((Nat.add_le_add h Forms.set_card).trans (by decide))

structure Renew (M : Device) (A : Archive) (k i j : ℕ) (x w c : ℝ) : Prop where
  old : Refresh M A k i j x w
  pos : 0 < c
  small : Pulses.Small M c
  room : 2*(Forms.limit M.B i:ℝ)*c ≤ M.Z

namespace Renew
variable (P : Renew M A k i j x w c)
include P

theorem write (hc : raw c ∈ S) (ha : a ∈ Forms.alphas M.B i) :
    (a:ℝ)*c ≤ M.Z/2 ∧ M.Reach S 321 (raw (a*c)) := by
  have hx := P.pos
  have K := P.old.kit
  have hh : (a:ℝ) ≤ Forms.limit M.B i := by exact_mod_cast Forms.alpha_le K.cfg.sized.pos ha
  have h : (a:ℝ)*c ≤ M.Z/2 := by
    linarith [mul_le_mul_of_nonneg_right hh hx.le,P.room]
  exact ⟨h,(Device.Reach.mem (d:=0) hc).horner K.cfg.sized.pos P.small (K.alpha ha)
    (by rw [abs_of_nonneg (by positivity)]; linarith [K.cfg.pos])⟩

theorem forms (hc : raw c ∈ S) (hx : pairValues x w ⊆ S) {z : ℝ}
    (hz : z ∈ Forms.set M.B k i c w) :
    0 ≤ z ∧ Circuit M L S 330 (raw z) := by
  have hw := P.old.next
  have hp := P.pos
  have K := P.old.kit
  simp only [Forms.set,mem_biUnion,mem_image] at hz
  obtain ⟨a,ha,b,hb,rfl⟩ := hz
  have hs := Forms.beta_le K.cfg.large K.main.length K.main.head hb
  obtain ⟨h₁,h₂⟩ := P.write hc ha
  obtain ⟨h₃,h₄⟩ := P.old.writeW (K.beta hb) hs
  have h₅ : Circuit M L S 321 (raw (b*w)) := (Circuit.ordinary h₄).mono hx
  exact ⟨by positivity,((Circuit.ordinary h₂).addR h₅
    (by rw [abs_of_nonneg (by positivity)]; linarith)).depth (by decide)⟩

theorem build (hc : raw c ∈ S) (hx : pairValues x w ⊆ S)
    (H : Equipped M A L n) (hs : M.Valid S) (hl : 330 ≤ n) :
    Route (snapshot M A L n S) (2^90*refillCost) (batch M A k i c w) := by
  refine (Route.gather (n:=refillCost) ?_).cost (Nat.mul_le_mul_right _ (batch_size P.old.kit))
  intro z hz
  have hz' : 0 ≤ z ∧ Circuit M L S 330 (raw z) := by
    rcases mem_union.mp hz with hz|hz
    · refine ⟨P.old.nonnegative (mem_union_left _ hz),Circuit.mono (S:=pairValues x w) ?_ hx⟩
      apply Circuit.ordinary
      rcases mem_union.mp hz with hz|hz
      · exact P.old.rewrite_shelf P.old.kit.main (fun _ h => P.old.kit.first h) hz
      · exact P.old.rewrite_shelf P.old.kit.read (fun _ h => P.old.kit.reader h) hz
    · exact P.forms hc hx hz
  exact hz'.2.output (by decide) H hs hz'.1 hl

end Renew

end ShortGCD.Packed
