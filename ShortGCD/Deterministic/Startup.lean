module

public import ShortGCD.Deterministic.Window
public import ShortGCD.Deterministic.FiniteSeeds

@[expose] public section

/-! # A finite level for the complete initialization

The average bound determines how many bands are tested in the
proof. Neither this threshold nor its tower estimate is an input
to the algorithm.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset GreedyProbe
open scoped Classical

variable {e : ℕ → ℕ} {K p r t i N L : ℕ}

def prefixLength (p K t : ℕ) := sampleSize (2*(p+1)+K) t
def threshold (p K t : ℕ) :=
  let n := prefixLength p K t
  3*n+2+requirement n

theorem bounded_seeds (s : Window.Bounded p e L)
    (ht : 2*(p+1) < 2^t) (hL : threshold p K t ≤ L) (hr : threshold p K t ≤ r) :
    Seeds (e 0) (e 1) (e L) r K := by
  let n := prefixLength p K t
  change 3*n+2+requirement n ≤ L at hL
  change 3*n+2+requirement n ≤ r at hr
  have he : Segment e (n+1) :=
    ⟨fun j hj => s.pos _ (by omega),fun j hj => s.desc _ (by omega),
      fun j hj => s.step _ (by omega)⟩
  have hd : mass (bits e) n ≤ (p+1)*n := by
    have h₀ := bits_of_ratio s.toSegment (Nat.zero_le _) (by omega : n ≤ L)
      (s.bound n (by omega))
    rw [mass_zero,Nat.sub_zero] at h₀
    rw [Nat.succ_mul]
    omega
  obtain ⟨k,h,hk,H⟩ := choose_slice (K:=2*(p+1)+K) (by omega) (by omega) ht rfl he hd
  change Slice e n k h at H
  have h₁ := H.after
  have h₂ : Protected e n k h (e L) :=
    ⟨s.toSegment.mono (by omega) le_rfl,
      decay s.toSegment (i:=h+2) (t:=width k) (by omega) le_rfl⟩
  exact H.seeds h₂ (s.pos _ le_rfl) (by omega) (by omega)

def startLevel (p K t : ℕ) := 2*threshold (10*(p+1)) K t + 8

theorem seeds_at (s : Segment e N)
    (hi : i+span r ≤ N) (hs : e i ≤ 4*factor p r*e (i+span r))
    (ht : 2*(10*(p+1)+1) < 2^t) (hr : startLevel p K t ≤ r) :
    ∃ j, 2*j ≤ span r ∧ Seeds (e (i+j)) (e (i+j+1)) (e (i+span r)) r K := by
  unfold startLevel at hr
  obtain ⟨j,hj,hb⟩ := Window.offset (p:=p) (Window.shift_segment s hi) (by omega)
    (by simpa [Window.shift] using hs)
  have hx := Window.span_large r
  have h := bounded_seeds (K:=K) (r:=r) hb ht (by omega) (by omega)
  unfold Window.shift at h
  refine ⟨j,hj,?_⟩
  simpa only [Nat.add_zero,Nat.add_sub_of_le (show j ≤ span r by omega),
    Nat.add_assoc] using h

theorem startLevel_height {f g : ℕ → ℕ} (hf : LinearHeight f) (hg : LinearHeight g)
    (C : ℕ) : LinearHeight (fun j => startLevel (f j) (g j) (C*(j+1))) := by
  have hp := (LinearHeight.const 10).mul (hf.add (.const 1))
  have h₀ := ((LinearHeight.const 2).mul (hp.add (.const 1))).add hg
  have hn := sample_height h₀ C
  have hr := ((LinearHeight.const 3).mul hn).add (.const 2)
  exact ((LinearHeight.const 2).mul (hr.add (hn.comp requirement_elementary))).add (.const 8)

end ShortGCD.Deterministic.Initialization
