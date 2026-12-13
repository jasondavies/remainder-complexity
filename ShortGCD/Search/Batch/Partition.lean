module

public import ShortGCD.Search.Batch.Launch

@[expose] public section

/-! # A fair coin and two total deterministic programs
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Batch

open Query Function

variable {w b h k : ℕ}

lemma divide (w : ℕ) (hb : 0 < b) (S : Finset ℕ) :
    ∃ l : Schedule, (∀ T ∈ l, T ⊆ S) ∧ Covers S l ∧ (∀ T ∈ l, T.card ≤ b) ∧
      toll w l ≤ (w+1)*S.card + 2*(S.card/b+1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.card ≤ b
    · refine ⟨[S],by simp,fun i hi => ⟨S,by simp,hi⟩,by simpa,?_⟩
      rw [toll_cons,toll_nil,fee,add_zero]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _
    obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show b ≤ S.card by omega)
    have hT := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨l,hl,he,hm,hu⟩ := ih _ (sdiff_ssubset ht hT)
    refine ⟨T::l,?_,?_,?_,?_⟩
    · intro A ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ht
      exact (hl A ha).trans sdiff_subset
    · intro i hi
      by_cases hi' : i ∈ T
      · exact ⟨T,List.mem_cons_self,hi'⟩
      obtain ⟨A,ha,hA⟩ := he i (mem_sdiff.mpr ⟨hi,hi'⟩)
      exact ⟨A,List.mem_cons_of_mem _ ha,hA⟩
    · intro A ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hc.le
      exact hm _ ha
    have hh := card_sdiff_add_card_eq_card ht
    rw [toll_cons,fee,← hh,hc,Nat.add_div_right _ hb,mul_add (w+1)]
    omega

/-- Total remainder cost of the two deterministic runs on the promise. -/
def pairCost (w h k b : ℕ) :=
  let M := (level (h+2)).card
  2*overhead w h k + (w+1)*(M+b) + 2*(M/b+2)

/-- One fair bit suffices. The programs may depend on the threshold
and the batch size, but are fixed before the input is given. -/
theorem one_bit (hw : w ≤ 1) (hk : (terms h).card ≤ 2^k) (hb : 0 < b) :
    ∃ q r : Tree w 2, ∀ a y : ℕ, ∀ s : Store, s 0 = a → s 1 = y →
      ∃ c d, Exec q s c (a.gcd y) ∧ Exec r s d (a.gcd y) ∧
        (G a y ≤ h+2 → c+d ≤ pairCost w h k b) := by
  obtain ⟨l,hl,hc,hs,he⟩ := divide w hb (level (h+2))
  obtain ⟨q,r,hr⟩ := fair hw hk hl hc hs
  refine ⟨q,r,fun a y s ha hy => ?_⟩
  obtain ⟨c,d,hq,hr,hg⟩ := hr a y s ha hy
  refine ⟨c,d,hq,hr,fun h => (hg h).trans ?_⟩
  simp only [pairCost,mul_add]
  nlinarith

end Batch

end ShortGCD.Search
