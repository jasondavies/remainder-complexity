module

public import ShortGCD.Packed.Launch
public import ShortGCD.Packed.Reduction

@[expose] public section

/-! # Entering the first normalized row

The initial conversion from WordStage applies also to rational
inputs. We keep both numeric Fibonacci words and the selectable
entries through that conversion.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item FixedRegister.Pulses.Seed FixedRegister.Pulses.Clock

variable {M : Device} {A : Archive} {k i j n : ℕ} {x y : ℝ} {L : Menu}

structure Opening (M : Device) (A : Archive) (k i j : ℕ) (x y : ℝ) : Prop where
  kit : Kit M A k i j
  scale : M.Z = k*x
  pos : 0 < x
  small : 0 < y
  lt : y < x
  space : M.B^127 ≤ k

namespace Opening
variable (P : Opening M A k i j x y)
include P

theorem raw_bound : x ≤ M.Z :=
  scale_room P.kit.cfg.large P.space P.scale P.pos

theorem start_valid : M.Valid (pairValues x y) :=
  pair_valid P.pos P.small P.lt P.raw_bound

theorem tiny : Pulses.Small M x :=
  small_scale P.kit.cfg.large P.space P.scale P.pos

theorem fits : M.Valid (encoded x y) := by
  have hp := P.pos
  have hy := P.small
  have hb : (1:ℝ) ≤ (M.B:ℝ)^2 := one_le_pow₀ (by exact_mod_cast P.kit.cfg.sized.pos)
  intro z hz
  simp only [encoded,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact P.start_valid _ (by simp [pairValues])
  · exact P.start_valid _ (by simp [pairValues])
  · simp only [Device.Fits,abs_one,hb]
  · simp only [Device.Fits,abs_of_pos (by positivity : 0 < y/x)]
    exact (div_le_one_of_le₀ P.lt.le hp.le).trans hb

theorem normalize {l : ℕ} (hl : l = j ∨ l = j+1) :
    M.Reach (pairValues x y) 330 (raw (Seed.quantum M.B k l*y)) := by
  have hb := P.kit.cfg.sized.pos
  have hv := P.small
  have ht : Nat.fib (l+512) ≤ M.B := (Nat.fib_mono (by omega)).trans P.kit.later.length
  have hq : Seed.quantum M.B k l ≤ k := by
    have hle : M.B ≤ 256*M.B^24 := by
      have h : M.B ≤ M.B^24 := by simpa using Nat.pow_le_pow_right hb (show 1 ≤ 24 by decide)
      omega
    exact (Nat.mul_le_mul_right _ (ht.trans hle)).trans (Nat.mul_div_le k _)
  have hy : Pulses.Small M y := by
    have h := P.tiny
    unfold Pulses.Small at h ⊢
    rw [abs_of_pos P.pos] at h
    rw [abs_of_pos hv]
    exact (mul_le_mul_of_nonneg_left P.lt.le (by positivity)).trans h
  have hh : Seed.quantum M.B k l ∈ Seed.list A M.B k j := by
    rcases hl with rfl|rfl <;> simp [Seed.list]
  have ht' : |(Seed.quantum M.B k l:ℝ)*y| ≤ M.Z := by
    rw [abs_of_nonneg (by positivity),P.scale]
    exact mul_le_mul (by exact_mod_cast hq) P.lt.le hv.le (by positivity)
  have he : M.Reach (pairValues x y) 0 (raw y) := .mem (by simp [pairValues])
  exact (he.horner hb hy (P.kit.second hh) ht').depth (by decide)


theorem prelude :
    Layers M L (pairValues x y) 330 (multiples M.B k j x y) := by
  refine Layers.block (by decide) (multiples_size.trans (by decide)) ?_
  · intro u hu
    simp only [multiples,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact .mem (by simp [pairValues])
    · exact .mem (by simp [pairValues])
    · exact .ordinary (P.normalize (.inl rfl))
    · exact .ordinary (P.normalize (.inr rfl))

theorem recode :
    memory M A j (encoded x y) ⊆ memory M A j (multiples M.B k j x y) := by
  apply unpack subset_union_left
  intro u hu
  simp only [encoded,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact wired (.inl (by simp [multiples]))
  · exact wired (.inl (by simp [multiples]))
  · exact wired (.inr ⟨1,P.kit.cfg.one,by simp⟩)
  · apply code_word.mpr
    intro K hK
    have h (l : ℕ) (hl : l = j ∨ l = j+1) :
        Pulses.base (level M.Z (j+1))+y/x*unit M.B (level M.Z l) ∈
          memory M A j (multiples M.B k j x y) := by
      have he : y/x*unit M.B (level M.Z l) = Seed.quantum M.B k l*y := by
        rw [P.scale,quantum_eq P.kit.later.pulse P.kit.cfg.sized.pos]
        have := P.pos
        field_simp
      rw [he]
      apply code_raw.mp (wired (M:=M) (i:=j) (A:=A) _)
      exact .inl (by rcases hl with rfl|rfl <;> simp [multiples])
    rcases hK with rfl|rfl
    · exact h _ (.inr rfl)
    · exact h _ (.inl rfl)


end Opening

def initial (M : Device) (A : Archive) (L : Menu) (n x y : ℕ) :=
  state M A (index n) x y ∪ stock M L

theorem initial_mem {x y : ℕ} (ht : Timed M n) :
    snapshot M A L n (pairValues x y) ⊆ initial M A L n x y :=
  ht.start.trans (union_subset_union state_mem (Subset.refl _))

theorem sources_eq {x y U : ℕ} (hx : 0 < x) :
    sources U x y = encoded x y := by
  have h₁ : ratio U x 0*x = 1 := by
    rw [ratio,pow_zero,div_mul_cancel₀ _ (by positivity)]
  have h₂ : ratio U x 0*y = (y:ℝ)/x := by
    rw [ratio,pow_zero,div_mul_eq_mul_div,one_mul]
  ext z
  simp only [sources,signals,h₁,h₂,encoded,mem_insert,mem_union,mem_singleton]
  tauto

theorem Opening.first {x y U : ℕ}
    (P : Opening M A k (index (n+330)) (index n) x y)
    (H : Equipped M A L (n+330)) (ht : Timed M (n+330)) :
    M.Valid (sources U x y) ∧ Route (initial M A L (n+330) x y)
      (perTick*330) (snapshot M A L n (sources U x y)) := by
  rw [sources_eq (by exact_mod_cast P.pos : 0 < x)]
  obtain ⟨_,hr⟩ := P.prelude.run H P.start_valid
  refine ⟨P.fits,(hr.start (initial_mem ht)).finish ?_⟩
  apply union_subset_union _ (Subset.refl _)
  unfold memory
  rw [union_biUnion,union_biUnion,←union_assoc,←union_assoc]
  exact union_subset_union P.recode (Subset.refl _)

end ShortGCD.Packed
