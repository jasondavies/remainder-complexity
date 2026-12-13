module

public import ShortGCD.Packed.Circuit

@[expose] public section

/-! # Charging bounded circuits and composing runs of layers

Every clock step is allowed a common fixed budget, deliberately
generous. An arbitrarily long calculation is broken into circuits of
bounded depth, so this budget remains independent of the bit length.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {A : Archive} {L : Menu} {S T U : Finset Item} {d e n m : ℕ}

def depthLimit : ℕ := 65536
def outputLimit : ℕ := 2^90

def perTick := Equipped.overhead * (3^depthLimit * (outputLimit+1))

structure Layers (M : Device) (L : Menu) (S : Finset Item) (d : ℕ) (T : Finset Item) : Prop where
  run : ∀ {A : Archive} {n : ℕ}, Equipped M A L (n+d) → M.Valid S →
    M.Valid T ∧ Route (snapshot M A L (n+d) S) (perTick*d) (snapshot M A L n T)

namespace Layers

theorem zero (h : ∀ z ∈ T, M.Has S z) : Layers M L S 0 T := by
  constructor
  intro A n H hs
  refine ⟨fun z hz => (Device.Reach.base (d:=0) (h z hz)).fits hs H.cfg.consts,?_⟩
  rw [mul_zero,add_zero]
  apply Route.drop
  apply union_subset_union _ (Subset.refl _)
  apply memory_mono
  intro z hz
  rcases mem_union.mp hz with hz|hz
  · exact (h _ hz).mono subset_union_left
  · exact .inl (mem_union_right _ hz)

theorem drop (h : T ⊆ S) : Layers M L S 0 T := zero fun _ hz => .inl (h hz)
theorem refl (S : Finset Item) : Layers M L S 0 S := drop (Subset.refl _)

theorem block (hd : d ≤ depthLimit) (ht : #T ≤ outputLimit)
    (h : ∀ z ∈ T, Circuit M L S d z) : Layers M L S d T := by
  rcases Nat.eq_zero_or_pos d with rfl|hp
  · exact zero fun _ hz => (h _ hz).zero
  constructor
  intro A n H hs
  refine ⟨fun z hz => (h z hz).fits H.cfg hs,(bulk H hs h).cost ?_⟩
  apply le_trans _ (Nat.le_mul_of_pos_right perTick hp)
  unfold perTick
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd)
    (Nat.add_le_add_right ht _))

theorem trans (h : Layers M L S d T) (k : Layers M L T e U) :
    Layers M L S (d+e) U := by
  constructor
  intro A n H hs
  rw [show n+(d+e) = n+e+d by omega] at H ⊢
  obtain ⟨ht,hh⟩ := h.run H hs
  obtain ⟨hu,hk⟩ := k.run (H.short (Nat.le_add_right ..)) ht
  rw [mul_add]
  exact ⟨hu,hh.trans hk⟩

theorem start (h : Layers M L T d U) (hs : T ⊆ S) : Layers M L S d U := by
  simpa using (Layers.drop hs).trans h

theorem finish (h : Layers M L S d T) (hu : U ⊆ T) : Layers M L S d U := by
  simpa using h.trans (Layers.drop hu)

theorem idle (n : ℕ) (hs : #S ≤ outputLimit) : Layers M L S n S := by
  induction n with
  | zero => exact refl S
  | succ n ih => exact ih.trans (block (by decide) hs fun _ hz => .mem hz)

theorem pad (h : Layers M L S d T) (ht : #T ≤ outputLimit) (hl : d ≤ e) :
    Layers M L S e T := by
  simpa only [Nat.add_sub_of_le hl] using h.trans (idle (e-d) ht)

end Layers

theorem unload {x : ℝ} (hc : Config M A) (hs : M.Valid S) (h : raw x ∈ S) (hx : 0 ≤ x) :
    Route (snapshot M A L n S) 1 {x} := by
  have he := hc.equipped (i:=index n) (U:=S ∪ timing n)
  exact (Route.get (he.clean.take (code_raw.mp (wired (.inl (mem_union_left _ h))))
    (he.raw_size (hs _ h)) hx)).start subset_union_left

theorem Circuit.output {x : ℝ} (h : Circuit M L S d (raw x))
    (hd : d ≤ depthLimit) (H : Equipped M A L n) (hs : M.Valid S)
    (hx : 0 ≤ x) (hl : d ≤ n) :
    Route (snapshot M A L n S) (perTick*d+1) {x} := by
  have hk : Layers M L S d {raw x} := Layers.block hd
    (by rw [card_singleton]; decide) (fun z hz => mem_singleton.mp hz ▸ h)
  have H' : Equipped M A L (n-d+d) := by rwa [Nat.sub_add_cancel hl]
  obtain ⟨ht,hh⟩ := hk.run H' hs
  rw [Nat.sub_add_cancel hl] at hh
  exact hh.trans (unload H.cfg ht (mem_singleton_self _) hx)

end ShortGCD.Packed
