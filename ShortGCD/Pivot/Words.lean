module

public import ShortGCD.Pivot.Uniform
public import ShortGCD.Pivot.Obstruction

@[expose] public section

/-! # Optimal label sequences and their number
-/

noncomputable section

namespace ShortGCD.Pivot

open Finset Real
open scoped Classical

open Deterministic Packed.Graph

variable {s : Finset ℕ} {p : State} {c : List ℕ} {k n m : ℕ}

def words (s : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => insert [] ((s ×ˢ words s k).image (fun x => x.1 :: x.2))

lemma mem_words : c ∈ words s k ↔ Allowed s k c := by
  induction k generalizing c with
  | zero => cases c <;> simp [words,Allowed]
  | succ k ih =>
    cases c with
    | nil => simp [words,Allowed]
    | cons x c =>
      simp [words,ih,Allowed,and_left_comm]

lemma words_bound (s : Finset ℕ) (k : ℕ) : #(words s k) ≤ (#s+1)^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words,pow_succ]
    apply (card_insert_le ..).trans
    have h := Nat.add_le_add_right
      (card_image_le (s:=s ×ˢ words s k) (f:=fun x => x.1 :: x.2)) 1
    apply h.trans
    rw [card_product]
    have he : 1 ≤ (#s+1)^k := one_le_pow₀ (Nat.succ_pos _)
    nlinarith

def Optimal (s : Finset ℕ) (p : State) (c : List ℕ) : Prop :=
  Allowed s c.length c ∧ Path c p ∧ ∀ k, Possible s k p → c.length ≤ k

lemma Possible.optimal (h : Possible s k p) :
    ∃ c ∈ words s k, Optimal s p c := by
  have he : ∃ j, Possible s j p := ⟨k,h⟩
  obtain ⟨c,hc,hp⟩ := Nat.find_spec he
  refine ⟨c,mem_words.mpr ⟨hc.1.trans (Nat.find_min' he h),hc.2⟩,⟨le_rfl,hc.2⟩,hp,?_⟩
  exact fun _ hj => hc.1.trans (Nat.find_min' he hj)

def hard (s : Finset ℕ) (n : ℕ) :=
  (pairs n).filter fun p => ∀ k, Possible s k p →
    n * bitLength (bitLength n) < 4096*(k+1)*(3*bitLength n)^2

theorem hard_many (hs : Size n s) (hn : 4 ≤ n) :
    2^(2*n) ≤ 2048 * #(hard s n) := by
  let U := pairs n \ hard s n
  have he : #(hard s n) + #U = #(pairs n) := by
    rw [add_comm]
    exact card_sdiff_add_card_eq_card (filter_subset _ _)
  suffices he' : 2^11 * #U ≤ 2^(2*n) by
    have hm := pairs_many hn
    norm_num at he'
    omega
  rcases U.eq_empty_or_nonempty with hu|hu
  · simp [hu]
  have hx (p) (hp : p ∈ U) : ∃ j, Possible s j p ∧
      4096*(j+1)*(3*bitLength n)^2 ≤ n * bitLength (bitLength n) := by
    obtain ⟨hm,hh⟩ := mem_sdiff.mp hp
    by_contra! hf
    exact hh (mem_filter.mpr ⟨hm,hf⟩)
  choose! k hk hle using hx
  obtain ⟨p,hp,hm⟩ := exists_max_image U k hu
  have hc : U ⊆ solved (simple s) n (k p) := by
    intro q hq
    exact mem_filter.mpr ⟨(mem_sdiff.mp hq).1,((hk q hq).weaken (hm q hq)).encode⟩
  have hl : 16 * 11 * (3*bitLength n) ≤ n * bitLength (bitLength n) := by
    apply le_trans _ (hle p hp)
    have hh := bitLength_pos n
    nlinarith [Nat.mul_le_mul_right ((3*bitLength n)^2)
      (show 4096 ≤ 4096*(k p+1) by omega)]
  exact (Nat.mul_le_mul_left _ (card_le_card hc)).trans
    (polynomial (by decide : 0 < 3) (hs.fits (by omega)) (hle p hp) hl)

def favorites (n : ℕ) (s : Finset ℕ) (c : List ℕ) :=
  (hard s n).filter fun p => Optimal s p c

lemma covers_hard (hc : Covers n m s) :
    hard s n ⊆ (words s m).biUnion (favorites n s) := by
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_pairs.mp (mem_filter.mp hp).1
  have hh := hc _ _ h₄ h₂ ((by positivity : 0 < 2^(n-1)).trans_le h₁)
    (h₂.trans h₃).le
  obtain ⟨c,he,ho⟩ := hh.optimal
  exact mem_biUnion.mpr ⟨c,he,mem_filter.mpr ⟨hp,ho⟩⟩

lemma family_bound (hs : Size n s) (m : ℕ) :
    #(words s m) ≤ 2^(3*bitLength n*m) := by
  have hl : n < 2^bitLength n := Nat.lt_pow_succ_log_self (by decide) _
  have hh : #s < (2^bitLength n)^3 :=
    hs.2.1.trans_lt (Nat.pow_lt_pow_left hl (by decide))
  rw [pow_mul, mul_comm 3, pow_mul]
  exact (words_bound s m).trans (Nat.pow_le_pow_left hh _)

/-- At least one fixed sequence is optimal on many hard pairs of
exactly n bits. The optimum is relative to its multiplier list. -/
theorem popular (hs : Size n s) (hc : Covers n m s) (hn : 4 ≤ n) :
    ∃ c ∈ words s m,
      n * bitLength (bitLength n) < 4096*(c.length+1)*(3*bitLength n)^2 ∧
      2^(2*n) ≤ 2^(11+3*bitLength n*m)*#(favorites n s c) := by
  have he : (words s m).Nonempty :=
    ⟨[],mem_words.mpr ⟨Nat.zero_le _,by simp⟩⟩
  obtain ⟨c,hw,hh⟩ := exists_max_image (words s m) (fun c => #(favorites n s c)) he
  have ha : 2^(2*n) ≤ 2^(11+3*bitLength n*m)*#(favorites n s c) := by
    have hb : #(hard s n) ≤ #(words s m)*#(favorites n s c) := by
      apply (card_le_card (covers_hard hc)).trans
      apply card_biUnion_le.trans
      simpa using sum_le_sum (s:=words s m) hh
    rw [pow_add,mul_assoc]
    exact (hard_many hs hn).trans (Nat.mul_le_mul_left _ (hb.trans
      (Nat.mul_le_mul_right _ (family_bound hs m))))
  have hp : 0 < #(favorites n s c) := Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) ha)
  obtain ⟨p,hp⟩ := card_pos.mp hp
  obtain ⟨hu,hv⟩ := mem_filter.mp hp
  exact ⟨c,hw,(mem_filter.mp hu).2 c.length ⟨c,hv.1,hv.2.1⟩,ha⟩

end ShortGCD.Pivot
