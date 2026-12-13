module

public import ShortGCD.Search.Batch.Partition

@[expose] public section

/-! # A uniform finite sample with a hard budget
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Batch

open Query Function

open Context

variable {w h k m : ℕ} {S : Finset ℕ}

def capCost (w h k m : ℕ) := overhead w h k + (w+1)*m + 2

def wins (q : Tree w 2) (a b : ℕ) :=
  ∃ c, Exec q (init a b) c (Nat.gcd a b)

/-- Test a prescribed subset of the final level. The time bound holds
on every pair, including those outside the promise. -/
theorem subset (hw : w ≤ 1) (hk : (terms h).card ≤ 2^k)
    (hs : S ⊆ level (h+2)) :
    ∃ q : Tree w 2, ∀ a b : ℕ,
       (∃ c z, Exec q (init a b) c z ∧ c ≤ capCost w h k S.card) ∧
       (∀ i ∈ terms (h+1) ∪ S, term i (a,b) = a.gcd b → wins q a b) := by
  have he : batch h [S] := by intro U hu; rw [List.mem_singleton.mp hu]; exact hs
  obtain ⟨q,hq⟩ := compiled hw hk he true
  let ret : Tree w 2 := .ret 0
  refine ⟨.test 1 ret q,fun a b => ?_⟩
  have h₁ : init a b 1 = b := rfl
  rcases b.eq_zero_or_pos with rfl|hp
  · refine ⟨⟨0,a,.yes h₁ (.ret 0 _),Nat.zero_le _⟩,fun _ _ _ => ?_⟩
    rw [wins,Nat.gcd_zero_right]
    exact ⟨0,.yes h₁ (.ret 0 _)⟩
  obtain ⟨c,z,d,ht,hc,hd⟩ := hq (a,b) hp (init a b) rfl rfl
  have hv : Exec (.test 1 ret q) (init a b) c z := .no (h₁.trans_ne hp.ne') ht
  refine ⟨⟨c,z,hv,?_⟩,?_⟩
  · have := hd.bound rfl
    simp only [toll_cons,toll_nil,fee] at this
    unfold capCost overhead fee
    omega
  intro i hi he
  have hh : z = answer (a,b) := by
    rcases mem_union.mp hi with hi|hi
    · exact (hd.hit [] [S] _ rfl i hi he).1
    exact (hd.hit [terms (h+1)] [] S rfl i hi he).1
  rw [hh] at hv
  exact ⟨c,hv⟩

/-- Insert the designated occurrence into each smaller subset avoiding
it. This supplies the required fraction of choices. -/
lemma incidence {i : ℕ} (hi : i ∈ S) (m : ℕ) :
    (powersetCard m S).card * m ≤
      S.card * ((powersetCard m S).filter fun U => i ∈ U).card := by
  cases m with
  | zero => simp
  | succ m =>
    let D := powersetCard m (S.erase i)
    have ne (U) (hu : U ∈ D) : i ∉ U :=
      fun hn => notMem_erase _ _ ((mem_powersetCard.mp hu).1 hn)
    have hx : D.image (insert i) ⊆ (powersetCard (m+1) S).filter (fun U => i ∈ U) := by
      intro U hu
      obtain ⟨V,hv,rfl⟩ := mem_image.mp hu
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hv
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi (hs.trans (erase_subset ..)),?_⟩,
        mem_insert_self ..⟩
      rw [card_insert_of_notMem (ne V hv),hc]
    have hcard : (D.image (insert i)).card = D.card := by
      apply card_image_of_injOn
      intro U hu V hv he
      simpa only [erase_insert (ne U hu),erase_insert (ne V hv)] using
        congrArg (fun A : Finset ℕ => A.erase i) he
    have hl := card_le_card hx
    rw [hcard] at hl
    apply le_trans _ (Nat.mul_le_mul_left S.card hl)
    have hpos := card_pos.mpr ⟨_,hi⟩
    have hh := Nat.add_one_mul_choose_eq (S.card-1) m
    rw [Nat.sub_add_cancel hpos] at hh
    unfold D
    rw [card_powersetCard,card_powersetCard,card_erase_of_mem hi]
    exact hh.ge

/-- Choose a member of the finite index set uniformly. The cross-multiplied
bound is success probability at least m divided by the level size. -/
theorem sample (hw : w ≤ 1) (hk : (terms h).card ≤ 2^k) (hm : m ≤ (level (h+2)).card) :
    ∃ (U : Finset (Finset ℕ)) (q : Finset ℕ → Tree w 2), U.Nonempty ∧
      (∀ S ∈ U, ∀ a b : ℕ, ∃ c z, Exec (q S) (init a b) c z ∧ c ≤ capCost w h k m) ∧
      ∀ a b : ℕ, 0 < b → G a b ≤ h+2 →
        U.card * m ≤ (level (h+2)).card * (U.filter fun S => wins (q S) a b).card := by
  let U := powersetCard m (level (h+2))
  have : Nonempty (Tree w 2) := ⟨.ret 0⟩
  choose! q hq using fun S (hs : S ∈ U) => subset hw hk (mem_powersetCard.mp hs).1
  refine ⟨U,q,powersetCard_nonempty.mpr hm,?_,?_⟩
  · intro S hs a b
    rw [← (mem_powersetCard.mp hs).2]
    exact (hq S hs a b).1
  intro a b hb hg
  obtain ⟨i,hi,he⟩ := occurrence (a,b) hb (show cost (a,b) ≤ h+2 from hg)
  rw [terms_succ] at hi
  rcases mem_union.mp hi with hi|hi
  · have hall : ∀ S ∈ U, wins (q S) a b := fun S hs =>
      (hq S hs a b).2 i (mem_union_left _ hi) he
    rw [filter_true_of_mem hall,mul_comm U.card]
    exact Nat.mul_le_mul_right _ hm
  apply (incidence hi m).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro S hs
  obtain ⟨hs,hS⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hs,(hq S hs a b).2 i (mem_union_right _ hS) he⟩

end Batch

end ShortGCD.Search
