module

public import ShortGCD.Packed.Renew

@[expose] public section

/-! # Recreating the selectable entries

Each entry can be recovered at constant cost, independently from
the same snapshot. The size of the menu enters the cost once per
change of scale.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {A : Archive} {L : Menu} {S : Finset Item}
    {n i j k a b : ℕ} {x w c : ℝ}

def unitCoeff (B k : ℕ) := k/(256*B^24)

structure Refill (M : Device) (L : Menu) (k : ℕ) : Prop where
  limit : L.phase ≤ 2*M.B
  offset : Loaded M 160 (L.phase*k)
  step : Loaded M 160 (unitCoeff M.B k)

theorem quantum_at (hb : 0 < M.B) (hk : 256*M.B^24 ∣ k) :
    quantum (M.atScale (k*w)) = (unitCoeff M.B k:ℝ)*w := by
  have he : (unitCoeff M.B k:ℝ)*(256*(M.B:ℝ)^24) = k := by
    exact_mod_cast Nat.div_mul_cancel hk
  change (k:ℝ)*w/(256*(M.B:ℝ)^24) = _
  rw [div_eq_iff (by positivity),mul_right_comm,he]

namespace Refill
variable (P : Refill M L k) (R : Refresh M A k i j x w)
include P R

theorem offset_raw (hx : pairValues x w ⊆ S) :
    (L.phase:ℝ)*(k*w) ≤ M.Z/2 ∧ Circuit M L S 329 (raw (L.phase*(k*w))) := by
  have hb := R.kit.cfg.sized.pos
  have hp : 2 ≤ M.B := le_trans (by decide) R.kit.cfg.large
  have hl : L.phase*k ≤ M.B^156 := calc
    _ ≤ M.B^2*M.B^128 := Nat.mul_le_mul
      (P.limit.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hp)) R.kit.main.head
    _ = M.B^130 := by rw [←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right hb (by decide)
  obtain ⟨h₁,h₂⟩ := R.writeW P.offset hl
  rw [Nat.cast_mul,mul_assoc] at h₁ h₂
  exact ⟨h₁,((Circuit.ordinary h₂).mono hx).depth (by decide)⟩

theorem entry (hx : pairValues x w ⊆ S) (ha : a ∈ L.items) (h : a ≤ M.B^2) :
    (a:ℝ)*quantum (M.atScale (k*w)) ≤ M.Z/2 ∧
    Circuit M L S 329 (raw (a*quantum (M.atScale (k*w)))) := by
  have hb := R.kit.cfg.sized.pos
  have hp := R.next
  let q := unitCoeff M.B k
  have hq : q ≤ M.B^128 := (Nat.div_le_self ..).trans R.kit.main.head
  have hq' : (q:ℝ) ≤ (M.B:ℝ)^128 := by exact_mod_cast hq
  have hl := hq.trans (Nat.pow_le_pow_right hb (show 128 ≤ 156 by decide))
  have h₁ := R.half (a:=a*q) ((Nat.mul_le_mul h hq).trans
    (by rw [←pow_add]; exact Nat.pow_le_pow_right hb (by decide)))
  rw [Nat.cast_mul,mul_assoc] at h₁
  rw [quantum_at hb R.kit.main.pulse]
  have h₂ : Circuit M L S 321 (raw (q*w)) :=
    (Circuit.ordinary (R.writeW P.step hl).2).mono hx
  have h₃ : 2*(M.B:ℝ)^16*|(q:ℝ)*w| ≤ M.Z := by
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ 2*(M.B:ℝ)^16*(M.B^128*w) := by gcongr
      _ = 2*(M.B:ℝ)^144*w := by ring
      _ ≤ 2*(M.B:ℝ)^158*w := by gcongr; exact R.one; decide
      _ ≤ _ := R.balance
  have h₄ : Circuit M L S 321 (word a) := .select R.kit.cfg.one ha h
  exact ⟨h₁,(h₄.mulR h₂ h₃ (by
    rw [abs_of_nonneg (by positivity)]; linarith [R.kit.cfg.pos])).depth (by decide)⟩

theorem build (hx : pairValues x w ⊆ S)
    (H : Equipped M A L n) (hs : M.Valid S) (hl : 330 ≤ n) :
    Route (snapshot M A L n S) (#L.items*2*refillCost) (stock (M.atScale (k*w)) L) := by
  refine (Route.gather (n:=refillCost) ?_).cost
    (Nat.mul_le_mul_right _ (stock_card _ _))
  intro z hz
  have hp := R.next
  obtain ⟨a,ha,hz⟩ := mem_biUnion.mp hz
  change z ∈ ({L.phase*(k*w),L.phase*(k*w)+a*quantum (M.atScale (k*w))} : Finset ℝ) at hz
  have hq : 0 ≤ quantum (M.atScale (k*w)) := by
    rw [quantum_at R.kit.cfg.sized.pos R.kit.main.pulse]
    positivity
  obtain ⟨h₁,h₂⟩ := P.offset_raw R hx
  rcases mem_insert.mp hz with rfl|hz
  · exact (h₂.depth (show 329 ≤ 330 by decide)).output (by decide) H hs (by positivity) hl
  obtain rfl := mem_singleton.mp hz
  obtain ⟨h₃,h₄⟩ := P.entry R hx ha (H.words _ ha)
  have h₅ : Circuit M L S 330 (raw (L.phase*(k*w)+a*quantum (M.atScale (k*w)))) :=
    h₂.addR h₄ (by rw [abs_of_nonneg (by positivity)]; linarith)
  exact h₅.output (by decide) H hs (by positivity) hl

end Refill

end ShortGCD.Packed
