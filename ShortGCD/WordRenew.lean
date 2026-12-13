module

public import ShortGCD.WordStage

@[expose] public section

/-! # Renewal at the next unit

While decoding the shifted remainder, retain the new main shelf and
first unit. One final division attaches the independent displacement.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item Seed Clock Reader

set_option exponentiation.threshold 512

def pending (M : Device) (A : Archive) (i : ℕ) (x : ℝ) :=
  insert x (insert (high M i+x) (shelf M A i))

def state (M : Device) (A : Archive) (i : ℕ) (x y : ℝ) :=
  insert (high M i+y) (pending M A i x)

def fullWidth := 2*machineWidth

def expense (n : ℕ) := (layers n*work+2^90)+(2^90+(layers n*work+1)+1)

variable {M R : Device} {A : Archive} {i k n D : ℕ} {x w y H : ℝ}

theorem spare_width : 2^100 ≤ machineWidth := by
  unfold machineWidth width slots
  decide

theorem pending_size (hc : #M.consts ≤ 2^80) : #(pending M A i x) ≤ 2^85 :=
  (cons_card (cons_card (shelf_card hc))).trans (by decide)

theorem state_mem : memory M A i (pairValues x y) ⊆ state M A i x y := by
  apply unpack
  · exact (subset_insert ..).trans ((subset_insert ..).trans (subset_insert ..))
  · intro a ha
    simp only [pairValues,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> simp [wire,code,state,pending,high]

theorem reader_time (n : ℕ) (hn : 0 < n) : Reader.time (8*n) ≤ layers n := by
  unfold Reader.time Reader.digit_cost layers
  omega

theorem reader_size (hc : #R.consts ≤ 2^80) :
    #(insert (bar R.Z x) (memory R A i (Reader.input R.B (x/R.Z) w H))) ≤ 2^85 := by
  have hs : #(Reader.input R.B (x/R.Z) w H) ≤ 128+2 := by
    exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (by simp))
      (cons_card (by simp)))
  exact (cons_card (memory_card hc hs)).trans (by unfold slots; decide)



theorem prepare_reader {S K : Finset ℝ}
    (G : Config R A) (hc : #R.consts ≤ 2^80)
    (P : Supply R A i x w H S) (hx : 0 < x) (hs : #S ≤ 2^90) (hk : K ⊆ S) (hK : #K ≤ 2^85) :
    Path fullWidth S (2^90)
      (insert (bar R.Z x) (memory R A i (Reader.input R.B (x/R.Z) w H)) ∪ K) := by
  have hT := (card_union_le ..).trans (Nat.add_le_add
    (reader_size (A:=A) (i:=i) (x:=x) (w:=w) (H:=H) hc) hK)
  have hn : (2^85+2^85)*5 ≤ (2:ℕ)^90 := by decide
  refine (Calc.collect (n:=5) ?_ ?_).cost ((Nat.mul_le_mul_right _ hT).trans hn)
  · intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact P.start G hx z hz
    · exact (Calc.get (hk hz)).cost (by decide)
  · unfold fullWidth
    have := spare_width
    omega

theorem launch (G : Config R A) (hc : #R.consts ≤ 2^80)
    (F : Fast R D) (hd : D^(8*n) = R.B) (hn : 0 < n) (he : 2 ∣ R.B)
    (T : Tape R (x/R.Z) w H) (hp : 0 ≤ net R.B R.Z x w H) :
    Path machineWidth (memory R A (opening n) (Reader.input R.B (x/R.Z) w H))
      (layers n*work+1) {net R.B R.Z x w H} := by
  have h := (T.read F hd he).pad (by rw [card_singleton]; decide) (reader_time n hn)
  have h₁ := G.run hc h (T.valid F) (i:=1) (by decide)
  have hv := h.valid (T.valid F) G.consts
  exact h₁.trans (G.unload hc (V:={net R.B R.Z x w H}) (by decide) (by simp)
    hv (by simp [net]) (by simpa using hp) (by rw [card_singleton]; decide))


theorem close_reader {S K : Finset ℝ}
    (G : Config R A) (hc : #R.consts ≤ 2^80)
    (F : Fast R D) (hd : D^(8*n) = R.B) (hn : 0 < n) (he : 2 ∣ R.B)
    (P : Supply R A (opening n) x w H S) (hx : 0 < x) (hs : #S ≤ 2^90)
    (hk : K ⊆ S) (hK : #K ≤ 2^85) (hw : 0 < w)
    (hz : R.Z = (R.B:ℝ)^128*w) (hh : 0 < H) (ht : 64*H ≤ R.Z)
    (hi : Irrational (x/w)) :
    ∃ y : ℝ, 0 < y ∧ y < w ∧ Irrational (y/w) ∧ y = x-⌊x/w⌋*w ∧
      Path fullWidth S (2^90+(layers n*work+1)+1) (insert (H+y) K) := by
  obtain ⟨y,hy,hl,hir,hmod,heq,hle⟩ := relay hx hw hz (le_trans (by decide) G.large) he hh ht hi
  have hpos := G.pos
  have T : Tape R (x/R.Z) w H := ⟨hw,by positivity,hh.le,by linarith,hz⟩
  have h₁ := prepare_reader G hc P hx hs hk hK
  let L := insert (bar R.Z x) K
  have h₂ := (launch G hc F hd hn he T (by linarith)).retain L
  have hL : #L ≤ 2^85+1 := cons_card hK
  have hwidth : machineWidth+#L ≤ fullWidth := by
    unfold fullWidth
    have := spare_width
    omega
  have h₃ : Path fullWidth S (2^90+(layers n*work+1)) ({net R.B R.Z x w H} ∪ L) := by
    refine h₁.trans ((h₂.width hwidth).start ?_)
    intro v hv
    simp only [L,mem_insert,mem_union] at hv ⊢
    tauto
  refine ⟨y,hy,hl,hir,hmod,h₃.trans ?_⟩
  refine Path.one (z:=H+y) (a:=bar R.Z x) (b:=net R.B R.Z x w H) ?_
    (by simp [L]) (by simp) 1 (by simpa using heq) (by positivity) hle ?_
  · have := spare_width
    have hsize := card_union_le ({net R.B R.Z x w H} : Finset ℝ) L
    rw [card_singleton] at hsize
    unfold fullWidth
    omega
  · intro z h
    simp only [mem_insert,mem_union,mem_singleton,L] at h ⊢
    tauto

namespace Refresh
variable (P : Refresh M A k (opening n) (middle n) x w)
include P

theorem next_state (F : Fast M D) (hd : D^(8*n) = M.B) (hn : 0 < n)
    (he : 2 ∣ M.B) (ht : 64*center k (opening n) ≤ M.B^128)
    (hi : Irrational (x/w)) :
    ∃ y : ℝ, 0 < y ∧ y < w ∧ Irrational (y/w) ∧ y = x-⌊x/w⌋*w ∧
      Path fullWidth (batch M A k (opening n) x w) (2^90+(layers n*work+1)+1)
        (state (M.atScale (k*w)) A (opening n) w y) := by
  let i := opening n
  let R := M.atScale ((M.B^128:ℕ)*w)
  let N := M.atScale (k*w)
  let S := batch M A k i x w
  let K := pending N A i w
  have hp := P.next
  have hb := F.B_pos
  have hk := P.kit.main.pos
  have hcfg : Config R A := P.kit.cfg.atScale (by positivity)
  have h₁ : shelf N A i ⊆ S := subset_union_left.trans subset_union_left
  have h₂ : shelf R A i ⊆ S := subset_union_right.trans subset_union_left
  have h₃ : Forms.set M.B k i x w ⊆ S := subset_union_right
  have hk' : K ⊆ S := by
    have hh : high N i = (center k i:ℝ)*w := center_eq k i w
    unfold K pending
    rw [hh]
    exact insert_subset (h₃ Forms.unit_mem) (insert_subset (h₃ Forms.displaced) h₁)
  have hH : high N i = (center k i:ℝ)*w := center_eq k i w
  have hscale : R.Z = (R.B^128:ℕ)*w := rfl
  have h₄ := Forms.supply h₂ h₃ hscale hcfg.pos hb he P.kit.read.pulse
  have hsize : #(pending N A i w) ≤ 2^85 := pending_size P.kit.bound
  have hh : 0 < (center k i:ℝ)*w := by
    have hfj : 0 < Nat.fib (i+1+512) := Nat.fib_pos.mpr (by omega)
    unfold center
    positivity
  have ht' : 64*((center k i:ℝ)*w) ≤ R.Z := by
    rw [hscale,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hp.le
  have hf : Fast R D := ⟨F.large,F.room,F.consts,F.cap,F.good⟩
  have h := close_reader hcfg P.kit.bound hf hd hn he h₄ P.pos P.size hk' hsize hp
    (by rw [hscale,Nat.cast_pow]) hh ht' hi
  change ∃ y, 0 < y ∧ y < w ∧ Irrational (y/w) ∧ y = x-⌊x/w⌋*w ∧
    Path fullWidth S _ (insert (high N i+y) K)
  rwa [hH]

end Refresh


theorem Active.transition (P : Active M A k (opening n) (middle n) x y)
    (F : Fast M D) (hd : D^(8*n) = M.B) (hn : 0 < n)
    (he : 2 ∣ M.B) (ht : 64*center k (opening n) ≤ M.B^128) :
    ∃ w z : ℝ, 0 < w ∧ 0 < z ∧ z < w ∧ Irrational (z/w) ∧
      z = x-⌊x/w⌋*w ∧ Irrational (w/x) ∧ (M.B:ℝ)^64*w < x ∧
      Path fullWidth (state M A (opening n) x y) (expense n)
        (state (M.atScale (k*w)) A (opening n) w z) := by
  have hu : D^(512*n) = M.B^64 := by
    rw [← hd,← pow_mul]
    ring_nf
  obtain ⟨w,Q,hi,h₁⟩ := P.stage F hu
  obtain ⟨z,hz,hl,hir,hmod,h₂⟩ := Q.next_state F hd hn he ht hi
  have hi' : Irrational (w/x) := by simpa only [inv_div] using hi.inv
  exact ⟨w,z,Q.next,hz,hl,hir,hmod,hi',Q.shrink,((h₁.width (by unfold fullWidth; omega)).start
    state_mem).trans h₂⟩

end ShortGCD.FixedRegister.Pulses
