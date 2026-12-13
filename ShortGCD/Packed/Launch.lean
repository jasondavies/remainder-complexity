module

public import ShortGCD.Packed.Relay
public import ShortGCD.Packed.Sample

@[expose] public section

/-! # Starting the new block with the correct mixed entry

The old block supplies the bare multiples for the next two clocks.
The auxiliary reader runs for only 262 ticks and uses no menu.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item FixedRegister.Pulses.Reader

def noMenu : Menu := ⟨∅,0⟩

variable {M : Device} {A : Archive} {L : Menu} {S K : Finset ℝ} {U : Finset Item}
    {n c w k j : ℕ} {h : ℝ}

def Timed (M : Device) (n : ℕ) := frequency n ∈ M.consts ∧ previous n ∈ M.consts

theorem Timed.start (ht : Timed M n) :
    snapshot M A L n U ⊆ memory M A (index n) U ∪ stock M L := by
  apply union_subset_union _ (Subset.refl _)
  apply memory_mono
  intro z hz
  rcases mem_union.mp hz with hz|hz
  · exact .inl hz
  simp only [timing,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact .inr ⟨_,ht.1,rfl⟩
  · exact .inr ⟨_,ht.2,rfl⟩

def readerCost := 2^90 + (perTick*262+1) + 1

theorem read_remainder (H : Config M A) (G : Reading.Ready M)
    (hs : #M.consts ≤ 2^80) (hf : frequency n ≤ M.B)
    (ht : Timed M n) (hn : 262 ≤ n)
    (P : Supply M A (index n) c w h S) (hc : 0 < c) (hw : 0 < w)
    (hz : M.Z = (M.B:ℝ)^128*w) (hh : 0 < h) (hroom : 64*h ≤ M.Z) :
    Route S readerCost {h+(c%w:ℕ)} := by
  obtain ⟨he,hl⟩ := relay_rem hc hw hz (le_trans (by decide) G.large) G.even hh hroom
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hp := H.pos
  have T : Tape M (c/M.Z) w h := ⟨hw',by positivity,hh.le,by linarith,hz⟩
  let V := Reader.input M.B (c/M.Z) w h
  let R := insert (bar M.Z c) (memory M A (index n) V)
  have h₁ : Route S (2^90) R :=
    (Route.gather fun v hv => Route.get (P.start H hc' v hv)).cost
      ((Nat.mul_le_mul_right 5 (reader_size hs)).trans (by decide))
  have heq : Equipped M A noMenu n := ⟨H,hs,hf,by simp [noMenu],by simp [noMenu]⟩
  have h₂ : Circuit M noMenu V 262 (raw (net M.B M.Z c w h)) :=
    Reading.decode G T
  have h₃ := h₂.output (by decide) heq (Reading.valid G T) (by
    linarith [show (0:ℝ) ≤ ↑(c%w:ℕ) by positivity]) hn
  have hsub : snapshot M A noMenu n V ⊆ R := by
    apply ht.start.trans
    simp [noMenu,stock]
    exact subset_insert ..
  let W : Finset ℝ := {net M.B M.Z c w h} ∪ R
  have h₄ : Route R (perTick*262+1) W := (h₃.start hsub).retain_all
  have ha : bar M.Z c ∈ W := mem_union_right _ (mem_insert_self ..)
  have hb : net M.B M.Z c w h ∈ W := mem_union_left _ (mem_singleton_self _)
  exact (h₁.trans h₄).trans (Route.get ((Calc.get ha).diff (.get hb) he (by positivity) hl))

theorem restart (P : Kit M A k (index n) j) (G : Reading.Ready M)
    (ht : Timed M n) (hn : 262 ≤ n) (hc : 0 < c) (hw : 0 < w)
    (hh : 64*Seed.center k (index n) ≤ M.B^128) :
    Route (batch M A k (index n) c w) readerCost
      (state (M.atScale (k*(w:ℝ))) A (index n) w (c%w:ℕ)) := by
  let i := index n
  let R := M.atScale ((M.B^128:ℕ)*(w:ℝ))
  let N := M.atScale (k*(w:ℝ))
  let S := batch M A k i c w
  let K := pending N A i w
  have hb := G.pos
  have hk := P.main.pos
  have hcfg : Config R A := P.cfg.atScale (by positivity)
  have h₁ : shelf N A i ⊆ S := subset_union_left.trans subset_union_left
  have h₂ : shelf R A i ⊆ S := subset_union_right.trans subset_union_left
  have h₃ : Forms.set M.B k i c w ⊆ S := subset_union_right
  have hH : high N i = (Seed.center k i:ℝ)*w := Seed.center_eq k i w
  have hk' : K ⊆ S := by
    unfold K pending
    rw [hH]
    exact insert_subset (h₃ Forms.unit_mem) (insert_subset (h₃ Forms.displaced) h₁)
  have hscale : R.Z = (R.B^128:ℕ)*(w:ℝ) := rfl
  have h₄ := Forms.supply h₂ h₃ hscale hcfg.pos hb G.even P.read.pulse
  have hpos : 0 < (Seed.center k i:ℝ)*w := by
    have hf : 0 < Nat.fib (i+1+512) := Nat.fib_pos.mpr (by omega)
    unfold Seed.center
    positivity
  have hroom : 64*((Seed.center k i:ℝ)*w) ≤ R.Z := by
    rw [hscale,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
  have hz : R.Z = (R.B:ℝ)^128*(w:ℝ) := by rw [hscale,Nat.cast_pow]
  have h₅ := read_remainder hcfg (M:=R)
    ⟨G.large,G.even,G.half,G.one⟩ P.bound P.main.length ht hn h₄ hc hw hz hpos hroom
  change Route S readerCost (insert (high N i+↑(c%w:ℕ)) K)
  rw [hH,←singleton_union]
  exact h₅.retain hk'

end ShortGCD.Packed
