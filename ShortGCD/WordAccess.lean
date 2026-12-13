module

public import ShortGCD.WordForms

@[expose] public section

/-! # A bounded set of digital parameters for a renewable block

The set of digits is fixed before the block begins. The lists include
the clock at the end of the initial change of representation, and all
the coefficients for setting up the following block.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item Seed Forms

def library (A : Archive) (B k i j : ℕ) :=
  Seed.list A B k i ∪ Seed.list A B k j ∪ Seed.list A B (B^128) i ∪
    alphas B i ∪ betas B k i

def alphabet (D B : ℕ) (L : Finset ℕ) :=
  constants D B ∪ L.biUnion (digits B 160)

variable {A : Archive} {B D k i j n : ℕ} {L : Finset ℕ} {M : Device}

theorem library_card : #(library A B k i j) ≤ 2^64 := by
  have h₁ := (card_union_le ..).trans (Nat.add_le_add (Seed.count (A:=A) (B:=B) (k:=k) (i:=i))
    (Seed.count (A:=A) (B:=B) (k:=k) (i:=j)))
  have h₂ := (card_union_le ..).trans (Nat.add_le_add h₁ (Seed.count (A:=A) (B:=B) (k:=B^128) (i:=i)))
  have h₃ := (card_union_le ..).trans (Nat.add_le_add h₂ (alpha_card (B:=B) (i:=i)))
  exact (card_union_le ..).trans ((Nat.add_le_add h₃ beta_card).trans (by decide))

theorem alphabet_card (hl : #L ≤ 2^64) : #(alphabet D B L) ≤ 2^80 := by
  have hc : #(constants D B) ≤ 9 := by
    unfold constants
    repeat apply cons_card
    simp
  exact (card_union_le ..).trans
    ((Nat.add_le_add hc (bi_card hl (fun _ _ => digits_card))).trans (by decide))

private theorem listed_lt {d : ℕ} (hp : 0 < B) (hn : n ∈ L.biUnion (digits B d)) : n < B := by
  obtain ⟨a,_,h⟩ := mem_biUnion.mp hn
  exact digits_lt (d:=d) (a:=a) hp h

private theorem listed {d : ℕ} (hn : n ∈ L) : digits B d n ⊆ L.biUnion (digits B d) :=
  fun _ h => mem_biUnion.mpr ⟨_,hn,h⟩

theorem alphabet_le (F : Fast M D) (hc : M.consts = alphabet D M.B L)
    (hn : n ∈ M.consts) : n ≤ M.B := by
  rw [hc] at hn
  rcases mem_union.mp hn with hn|hn
  · have h₁ : D ≤ M.B := by simpa using F.power (j:=1) (by decide)
    have h₂ := F.power (j:=8) (by decide)
    have h₃ := F.power (j:=12) (by decide)
    have h₄ := F.large
    simp only [constants,mem_insert,mem_singleton] at hn
    omega
  · exact (listed_lt (d:=160) (L:=L) F.B_pos hn).le

theorem alphabet_load (hl : 2^128 ≤ M.B) (hc : M.consts = alphabet D M.B L)
    (hn : n ∈ L) (hs : n ≤ M.B^156) : Loaded M 160 n := by
  constructor
  · exact lt_of_le_of_lt hs (Nat.pow_lt_pow_right (by omega) (by decide))
  · rw [hc]
    exact (listed (B:=M.B) (d:=160) hn).trans subset_union_right



/-- The three positions that need preloaded digits. The second position
is reached after the initial normalization. -/
structure Kit (M : Device) (A : Archive) (k i j : ℕ) : Prop where
  cfg : Config M A
  bound : #M.consts ≤ 2^80
  main : Well A M.B k i
  later : Well A M.B k j
  read : Well A M.B (M.B^128) i
  loaded : ∀ n ∈ library A M.B k i j, n ≤ M.B^156 → Loaded M 160 n

namespace Kit
variable (P : Kit M A k i j)
include P

theorem first (hn : n ∈ Seed.list A M.B k i) : Loaded M 160 n :=
  P.loaded n (by simp [library,hn]) (P.main.fits P.cfg rfl hn).2

theorem second (hn : n ∈ Seed.list A M.B k j) : Loaded M 160 n :=
  P.loaded n (by simp [library,hn]) (P.later.fits P.cfg rfl hn).2

theorem reader (hn : n ∈ Seed.list A M.B (M.B^128) i) : Loaded M 160 n :=
  P.loaded n (by simp [library,hn]) (P.read.fits P.cfg rfl hn).2

theorem alpha (hn : n ∈ alphas M.B i) : Loaded M 160 n := by
  apply P.loaded n (by simp [library,hn])
  have hp := P.cfg.sized.pos
  have hh : 1024 ≤ M.B := le_trans (by decide) P.cfg.large
  calc
    _ ≤ limit M.B i := alpha_le hp hn
    _ ≤ M.B*M.B*M.B^127 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hh P.main.length)
    _ = M.B^129 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hp (by decide)

theorem beta (hn : n ∈ betas M.B k i) : Loaded M 160 n :=
  P.loaded n (by simp [library,hn]) (beta_le P.cfg.large P.main.length P.main.head hn)

end Kit

end ShortGCD.FixedRegister.Pulses
