module

public import ShortGCD.WordRelay
public import ShortGCD.WordHorner

@[expose] public section

/-! # A fixed number of forms suffices for restarting both stages

The inputs to all sample probes are nonnegative integral combinations
of the previous and next units. This file specifies the coefficients,
bounds them, and checks the input identities.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item Clock Seed

namespace Forms

def freq (i : ℕ) := Nat.fib (i+1+512)
def limit (B i : ℕ) := 1024*freq i*B^127
def coeff (B i j : ℕ) := 1024*freq i*B^j

def alphas (B i : ℕ) := held (insert 0 (insert 1 ((range 128).image (coeff B i))))

def options (B : ℕ) : Finset ℕ :=
  held {0,1,512,1024,1024*B,1024*B-1,1024*B+128,1024*B+127}

def shifts (B k i : ℕ) : Finset ℕ :=
  held {0,1,center k i,quantum B (B^128) i,quantum B (B^128) (i+1)}

def mix (B k i : ℕ) :=
  (options B).biUnion fun m =>
    (shifts B k i).image fun a => m*center (B^128) i+a

def betas (B k i : ℕ) :=
  held (insert (B^128) (insert (B^128/2) (insert (center k i+1) (mix B k i))))

def set (B k i : ℕ) (x w : ℝ) :=
  (alphas B i).biUnion fun a =>
    (betas B k i).image fun (b : ℕ) => (a:ℝ)*x+b*w

variable {B k i j a b m : ℕ} {x w : ℝ} {R : Device} {A : Archive} {S : Finset ℝ}

theorem alpha_card : #(alphas B i) ≤ 130 := by
  rw [alphas,held_eq]
  exact cons_card (cons_card (card_image_le.trans (by simp)))

theorem beta_card : #(betas B k i) ≤ 43 := by
  have ha : #(options B) ≤ 8 := by
    rw [options,held_eq]
    repeat apply cons_card
    simp
  have hb : #(shifts B k i) ≤ 5 := by
    rw [shifts,held_eq]
    repeat apply cons_card
    simp
  have hh : #(mix B k i) ≤ 8*5 := bi_card ha (fun _ _ => card_image_le.trans hb)
  rw [betas,held_eq]
  exact cons_card (cons_card (cons_card hh))

theorem set_card : #(set B k i x w) ≤ 130*43 :=
  bi_card alpha_card (fun _ _ => card_image_le.trans beta_card)

theorem mix_mem (hm : m ∈ options B) (ha : a ∈ shifts B k i) :
    m*center (B^128) i+a ∈ betas B k i := by
  simp only [betas,held_eq,mix,mem_insert,mem_biUnion,mem_image]
  exact .inr (.inr (.inr ⟨m,hm,a,ha,rfl⟩))

theorem option_mem (hm : m ∈ options B) :
    m*center (B^128) i ∈ betas B k i := by
  simpa using mix_mem hm (by simp [shifts,held_eq] : 0 ∈ shifts B k i)

theorem shift_mem (ha : a ∈ shifts B k i) : a ∈ betas B k i := by
  simpa using mix_mem (by simp [options,held_eq] : 0 ∈ options B) ha

theorem mem (ha : a ∈ alphas B i) (hb : b ∈ betas B k i) :
    (a:ℝ)*x+b*w ∈ set B k i x w := by
  simp only [set,mem_biUnion,mem_image]
  exact ⟨a,ha,b,hb,rfl⟩

theorem right (hb : b ∈ betas B k i) :
    (b:ℝ)*w ∈ set B k i x w := by
  simpa using mem (x:=x) (w:=w) (by simp [alphas,held_eq] : 0 ∈ alphas B i) hb

theorem alpha_le (hp : 0 < B) (ha : a ∈ alphas B i) : a ≤ limit B i := by
  have hf : 0 < freq i := Nat.fib_pos.mpr (by omega)
  simp only [alphas,held_eq,mem_insert,mem_image,mem_range] at ha
  rcases ha with rfl|rfl|⟨j,hj,rfl⟩
  · exact Nat.zero_le _
  · unfold limit
    exact Nat.succ_le_of_lt (by positivity)
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega))


theorem beta_le (hl : 2^128 ≤ B) (hf : freq i ≤ B) (hk : k ≤ B^128)
    (hb : b ∈ betas B k i) : b ≤ B^156 := by
  have hp : 0 < B := by omega
  have hbase : B ≤ B^129 := by
    simpa using Nat.pow_le_pow_right hp (show 1 ≤ 129 by decide)
  have hs : B^128 ≤ B^129 := Nat.pow_le_pow_right hp (by decide)
  have ht : B^132 ≤ B^156 := Nat.pow_le_pow_right hp (by decide)
  have hc (K : ℕ) (hK : K ≤ B^128) : center K i ≤ B^129 := by
    rw [show B^129 = B*B^128 by ring]
    exact Nat.mul_le_mul hf hK
  have hq (j : ℕ) (hj : j ≤ i+1) : quantum B (B^128) j ≤ B^129 := by
    rw [show B^129 = B*B^128 by ring]
    exact Nat.mul_le_mul ((Nat.fib_mono (by omega)).trans hf) (Nat.div_le_self ..)
  have hsum : B^129+B^129 ≤ B^132 := by
    rw [← mul_two,show B^132 = B^129*B^3 by ring]
    exact Nat.mul_le_mul_left _ (le_trans (by omega : 2 ≤ B) (by
      simpa using Nat.pow_le_pow_right hp (show 1 ≤ 3 by decide)))
  have hb' := hc k hk
  simp only [betas,held_eq,mix,mem_insert,mem_biUnion,mem_image] at hb
  rcases hb with rfl|rfl|rfl|⟨m,hm,a,ha,rfl⟩
  · omega
  · omega
  · omega
  have hm' : m ≤ B^2 := by
    have hh : 2048*B ≤ B^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    simp only [options,held_eq,mem_insert,mem_singleton] at hm
    omega
  have ha' : a ≤ B^129 := by
    have := hq i (by omega)
    have := hq (i+1) le_rfl
    simp only [shifts,held_eq,mem_insert,mem_singleton] at ha
    omega
  calc
    _ ≤ B^2*B^129+B^129 := Nat.add_le_add (Nat.mul_le_mul hm' (hc _ le_rfl)) ha'
    _ ≤ B^131+B^131 := Nat.add_le_add (by rw [← pow_add]) (Nat.pow_le_pow_right hp (by decide))
    _ ≤ B^132 := by rw [← mul_two,pow_succ B 131]; exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := ht


theorem unit_mem : w ∈ set B k i x w := by
  simpa using right (x:=x) (w:=w) (shift_mem (by simp [shifts,held_eq] : 1 ∈ shifts B k i))

theorem displaced : (center k i:ℝ)*w+w ∈ set B k i x w := by
  simpa [add_mul] using right (x:=x) (w:=w)
    (by simp [betas,held_eq] : center k i+1 ∈ betas B k i)

theorem origin (he : 2 ∣ B) (c : ℕ) (hc : c ≤ 1) :
    x+(c:ℝ)/2*((B^128:ℕ)*w) ∈ set B k i x w := by
  have hd := he.trans (dvd_pow_self B (by decide : (128:ℕ) ≠ 0))
  have hz : (2:ℝ)*↑(B^128/2:ℕ) = ↑(B^128:ℕ) := by exact_mod_cast Nat.mul_div_cancel' hd
  have h {b : ℕ} (hb : b ∈ betas B k i) :=
    mem (x:=x) (w:=w) (by simp [alphas,held_eq] : 1 ∈ alphas B i) hb
  rcases (by omega : c = 0 ∨ c = 1) with rfl|rfl
  · simpa using h (shift_mem (by simp [shifts,held_eq] : 0 ∈ shifts B k i))
  · have ht := h (by simp [betas,held_eq] : B^128/2 ∈ betas B k i)
    rw [Nat.cast_one,one_mul] at ht
    convert ht using 1
    rw [Nat.cast_one,← hz]
    ring

theorem light (hp : 0 < B) (c : ℕ) (hc : c ≤ 1) :
    let H := (center (B^128) i:ℝ)*w
    Reader.beam B c H ∈ set B k i x w ∧ Reader.beam B c H-H ∈ set B k i x w := by
  let m := 1024*B+128*c
  have hm : m ∈ options B ∧ m-1 ∈ options B := by
    simp only [options,held_eq,m,mem_insert,mem_singleton]
    omega
  have h := right (x:=x) (w:=w) (k:=k) (i:=i) (option_mem hm.1)
  have h' := right (x:=x) (w:=w) (k:=k) (i:=i) (option_mem hm.2)
  rw [Nat.cast_mul] at h
  rw [Nat.cast_mul,Nat.cast_sub (by unfold m; omega)] at h'
  dsimp only [Reader.beam]
  unfold m at h h'
  push_cast at h h'
  constructor
  · convert h using 1
    ring
  · convert h' using 1
    ring

theorem where_at (hp : 0 < R.Z) (j : ℕ) :
    Reader.place R.B (x/R.Z) j*(1024*Reader.high R i) = (coeff R.B i j:ℝ)*x := by
  have h : Reader.high R i = (freq i:ℝ)*R.Z := by rw [Reader.high,base_level]; rfl
  rw [h]
  unfold Reader.place coeff
  push_cast
  generalize (freq i:ℝ) = f
  field_simp


theorem supply (hr : shelf R A i ⊆ S) (hs : set R.B k i x w ⊆ S)
    (hz : R.Z = (R.B^128:ℕ)*w) (hp : 0 < R.Z)
    (hb : 0 < R.B) (he : 2 ∣ R.B) (hq : 256*R.B^24 ∣ R.B^128) :
    Reader.Supply R A i x w (center k i*w) S := by
  have hh : Reader.high R i = (center (R.B^128) i:ℝ)*w := by
    rw [Reader.high,hz,center_eq]
  have h₁ (a : ℕ) (ha : a ∈ shifts R.B k i) : Reader.high R i+a*w ∈ S := by
    rw [hh]
    apply hs
    simpa [add_mul] using right (x:=x) (w:=w) (mix_mem (m:=1) (by simp [options,held_eq]) ha)
  refine ⟨hr,?_,h₁ _ (by simp [shifts,held_eq]),?_,?_,?_,?_,?_⟩
  · simpa using h₁ 1 (by simp [shifts,held_eq])
  · rw [hz]
    exact hs (right (by simp [betas,held_eq]))
  · intro c hc
    rw [hz]
    exact hs (origin he c hc)
  · rw [hh]
    apply hs
    simpa [mul_assoc] using right (x:=x) (w:=w) (k:=k) (i:=i)
      (option_mem (m:=1024) (B:=R.B) (by simp [options,held_eq]))
  · intro c hc
    rw [hh]
    obtain ⟨h,h'⟩ := light (i:=i) (k:=k) (x:=x) (w:=w) hb c hc
    exact ⟨hs h,hs h'⟩
  · intro j hj c hc δ hδ
    have hm : 512*c ∈ options R.B := by simp only [options,held_eq,mem_insert,mem_singleton]; omega
    have ha : coeff R.B i j ∈ alphas R.B i := by
      simp only [alphas,held_eq,mem_insert,mem_image,mem_range]
      exact .inr (.inr ⟨j,hj,rfl⟩)
    obtain ⟨a,ha',hδ'⟩ : ∃ a ∈ shifts R.B k i, δ = a*w := by
      rcases hδ with rfl|rfl|rfl
      · exact ⟨0,by simp [shifts,held_eq],by simp⟩
      · exact ⟨quantum R.B (R.B^128) i,by simp [shifts,held_eq],by rw [hz,quantum_eq hq hb]⟩
      · exact ⟨quantum R.B (R.B^128) (i+1),by simp [shifts,held_eq],by rw [hz,quantum_eq hq hb]⟩
    rw [where_at hp,hh,hδ']
    apply hs
    convert mem (x:=x) (w:=w) ha (mix_mem hm ha') using 1
    push_cast
    ring

end Forms

end ShortGCD.FixedRegister.Pulses
