module

public import ShortGCD.WordRefresh
public import ShortGCD.WordShrink

@[expose] public section

/-! # The main stage

At the beginning only the two raw displacements are needed. Two
integer multiples of the second one, at a preassigned clock position,
are exactly the two registers for the real word y/x. The stage then
performs the approximation and rebuilds all the required forms.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item Seed Clock

set_option exponentiation.threshold 512

def pairValues (x y : ℝ) : Finset Item := {raw x,raw y}

def encoded (x y : ℝ) : Finset Item := {raw x,raw y,word 1,word (y/x)}

def multiples (B k j : ℕ) (x y : ℝ) : Finset Item :=
  {raw x,raw y,raw (quantum B k j*y),raw (quantum B k (j+1)*y)}

variable {M : Device} {A : Archive} {k i j n D : ℕ} {x y w : ℝ}

theorem pair_valid (hx : 0 < x) (hy : 0 < y) (hl : y < x) (hr : x ≤ M.Z) :
    M.Valid (pairValues x y) := by
  intro z hz
  simp only [pairValues,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact (abs_of_pos hx).le.trans hr
  · exact (abs_of_pos hy).le.trans (hl.le.trans hr)

theorem pair_size : #(pairValues x y) ≤ 2 := cons_card (by simp)

theorem multiples_size : #(multiples M.B k j x y) ≤ 4 :=
  cons_card (cons_card (cons_card (by simp)))


structure Active (M : Device) (A : Archive) (k i j : ℕ) (x y : ℝ) : Prop where
  kit : Kit M A k i j
  scale : M.Z = k*x
  pos : 0 < x
  small : 0 < y
  lt : y < x
  irr : Irrational (y/x)
  space : M.B^127 ≤ k
  spare : 2*Forms.limit M.B i ≤ k

namespace Active
variable (P : Active M A k i j x y)
include P

theorem raw_bound : x ≤ M.Z :=
  scale_room P.kit.cfg.large P.space P.scale P.pos

theorem start_valid : M.Valid (pairValues x y) :=
  pair_valid P.pos P.small P.lt P.raw_bound

theorem tiny : Small M x :=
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
    M.Reach (pairValues x y) 330 (raw (quantum M.B k l*y)) := by
  have hb := P.kit.cfg.sized.pos
  have hv := P.small
  have ht : Nat.fib (l+512) ≤ M.B := (Nat.fib_mono (by omega)).trans P.kit.later.length
  have hq : quantum M.B k l ≤ k := by
    have hle : M.B ≤ 256*M.B^24 := by
      have h : M.B ≤ M.B^24 := by simpa using Nat.pow_le_pow_right hb (show 1 ≤ 24 by decide)
      omega
    exact (Nat.mul_le_mul_right _ (ht.trans hle)).trans (Nat.mul_div_le k _)
  have hy : Small M y := by
    have h := P.tiny
    unfold Small at h ⊢
    rw [abs_of_pos P.pos] at h
    rw [abs_of_pos hv]
    exact (mul_le_mul_of_nonneg_left P.lt.le (by positivity)).trans h
  have hh : quantum M.B k l ∈ Seed.list A M.B k j := by
    rcases hl with rfl|rfl <;> simp [Seed.list]
  have ht' : |(quantum M.B k l:ℝ)*y| ≤ M.Z := by
    rw [abs_of_nonneg (by positivity),P.scale]
    exact mul_le_mul (by exact_mod_cast hq) P.lt.le hv.le (by positivity)
  have he : M.Reach (pairValues x y) 0 (raw y) := .mem (by simp [pairValues])
  exact (he.horner hb hy (P.kit.second hh) ht').depth (by decide)


theorem prelude :
    M.Flow (2^450) (pairValues x y) 330 (multiples M.B k j x y) := by
  refine Device.bulk ?_ ?_
  · exact (Nat.mul_le_mul_right _ multiples_size).trans (by decide)
  · intro u hu
    simp only [multiples,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · exact .mem (by simp [pairValues])
    · exact .mem (by simp [pairValues])
    · exact P.normalize (.inl rfl)
    · exact P.normalize (.inr rfl)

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
        base (level M.Z (j+1))+y/x*unit M.B (level M.Z l) ∈
          memory M A j (multiples M.B k j x y) := by
      have he : y/x*unit M.B (level M.Z l) = quantum M.B k l*y := by
        rw [P.scale,quantum_eq P.kit.later.pulse P.kit.cfg.sized.pos]
        have := P.pos
        field_simp
      rw [he]
      apply code_raw.mp (wired (M:=M) (i:=j) (A:=A) _)
      exact .inl (by rcases hl with rfl|rfl <;> simp [multiples])
    rcases hK with rfl|rfl
    · exact h _ (.inr rfl)
    · exact h _ (.inl rfl)

theorem core (F : Fast M D) (hD : D^(512*n) = M.B^64) :
    ∃ w, Refresh M A k i j x w ∧ Irrational (x/w) ∧
      M.Flow (2^450) (encoded x y) (40*(512*n+1)) (pairValues x w) := by
  have ht := P.tiny
  rw [Small,abs_of_pos P.pos] at ht
  obtain ⟨w,hw,hs,hir,hf⟩ := fast_shrink F hD P.pos P.small P.lt P.irr ht
  refine ⟨w,⟨P.kit,P.scale,P.pos,hw,hs,P.space,P.spare⟩,hir,?_⟩
  have he := hf.retain {raw x}
  refine ((he.width (v:=2^450) ?_).start (S:=encoded x y) ?_).finish ?_
  · rw [card_singleton]; decide
  · intro z hz
    simp only [encoded,mem_union,mem_insert,mem_singleton] at hz ⊢
    tauto
  · simp only [pairValues]
    intro z hz
    simp only [mem_insert,mem_union,mem_singleton] at hz ⊢
    tauto

end Active

def machineWidth := width (2^80) (2^450)

def work := cost (2^80) (2^450)

def layers (n : ℕ) := 330+(40*(512*n+1)+330)

def opening (n : ℕ) := 1+64*layers n

def middle (n : ℕ) := 1+64*(40*(512*n+1)+330)

theorem opening_eq (n : ℕ) : opening n = middle n+64*330 := by
  unfold opening middle layers
  omega

theorem middle_pos : 0 < middle n := by unfold middle; omega

theorem opening_pos : 0 < opening n := by unfold opening; omega



theorem Config.unload {V : Finset ℝ} {d : ℕ} {U : Finset Item}
    (G : Config M A) (hc : #M.consts ≤ 2^80) (hd : d ≤ 2^450) (hv : #V ≤ d)
    (hu : M.Valid U) (h : ∀ z ∈ V, raw z ∈ U) (hn : ∀ z ∈ V, 0 ≤ z)
    (hs : #U ≤ 2^450) : Path machineWidth (memory M A i U) d V := by
  have hm := memory_card (A:=A) (i:=i) hc hs
  have ht (z : ℝ) (hz : z ∈ V) : Calc (memory M A i U) 1 z := by
    have H := G.equipped (i:=i) (U:=U)
    have hx := code_raw.mp (wired (A:=A) (i:=i) (M:=M) (.inl (h z hz)))
    exact H.clean.take hx (H.raw_size (hu _ (h z hz))) (hn z hz)
  refine (Calc.collect ht ?_).cost (by simpa using hv)
  unfold machineWidth width slots at *
  omega

theorem Active.stage (P : Active M A k (opening n) (middle n) x y)
    (F : Fast M D) (hD : D^(512*n) = M.B^64) :
    ∃ w, Refresh M A k (opening n) (middle n) x w ∧ Irrational (x/w) ∧
      Path machineWidth (memory M A (opening n) (pairValues x y))
        (layers n*work+2^90) (batch M A k (opening n) x w) := by
  obtain ⟨w,Q,hi,hcore⟩ := P.core F hD
  refine ⟨w,Q,hi,?_⟩
  have g := P.kit.cfg
  have hc := P.kit.bound
  have h₁ := g.run hc P.prelude P.start_valid (middle_pos (n:=n))
  rw [← opening_eq] at h₁
  have h₂ := g.run hc (hcore.trans Q.refresh) P.fits (i:=1) (by decide)
  have hu := (hcore.trans Q.refresh).valid P.fits g.consts
  have h₃ := g.unload (i:=1) hc (by decide : 2^90 ≤ 2^450) Q.size hu
    (fun _ hz => mem_image_of_mem _ hz) (fun _ hz => Q.nonnegative hz)
    (card_image_le.trans (Q.size.trans (by decide)))
  rw [layers,Nat.add_mul]
  exact (h₁.trans (h₂.start P.recode)).trans h₃

end ShortGCD.FixedRegister.Pulses
