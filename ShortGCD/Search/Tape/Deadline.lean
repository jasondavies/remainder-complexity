module

public import ShortGCD.Search.Tape.Timeline

@[expose] public section

/-! # Deadlines on a fixed tape with partial success
-/

noncomputable section

namespace ShortGCD.Search

open Finset Real
open scoped Classical

namespace Tape

open Query

def horizon (w h : ℕ) := W h + w * (level h).card

def done (h u : ℕ) (t : ℕ → ℕ) := (level h).filter fun i => t i ≤ u

def gate (w h c : ℕ) := h-1 + (w+1)*c - w

variable {w h n T g u : ℕ} {t a : ℕ → ℕ} {P : Policy w} {F : ∀ d, Chart T d g}

lemma horizon_le (h w : ℕ) : h ≤ horizon w h :=
  (h_le_W h).trans (Nat.le_add_right ..)

lemma gate_le (hh : 0 < h) (hc : n ≤ (level h).card) :
    gate w h n ≤ horizon w h := by
  unfold horizon gate
  rw [add_mul,one_mul]
  have := earlier hh
  have := Nat.mul_le_mul_left w hc
  omega

lemma gate_mono (w h : ℕ) : Monotone (gate w h) :=
  fun _ _ he => Nat.sub_le_sub_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _) _

lemma many (h g : ℕ) (a : ℕ → ℕ) : (hits h g a).card ≤ (level h).card :=
  card_filter_le ..

/-- At each earlier deadline, completed cases all belong to the
tested set, including those that have returned an incorrect answer. -/
lemma Report.early (r : Report w h g u t a) (hh : 0 < h)
    (hn : (hits h g a).Nonempty) (hu : u < gate w h (hits h g a).card) :
    (done h u t).Nonempty → h-1 + (w+1)*(done h u t).card ≤ u := by
  obtain ⟨n,S,L,hnu,m,hs⟩ := r
  rcases hs with ⟨rfl,he⟩ | ⟨hs,hc⟩
  · have hv : done h n t ⊆ L := by
      intro d hd
      obtain ⟨hd,hl⟩ := mem_filter.mp hd
      exact Classical.byContradiction fun hn => (he d hd hn).not_ge hl
    exact fun hh' => (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card hv)) _).trans
      (m.price hh (hh'.mono hv))
  let U := L ∪ hits h g a
  have hl : U ⊆ level h := union_subset m.possible (filter_subset ..)
  have hv : hits h g a ⊆ U := subset_union_right
  have hx := m.nonempty hh hs hl (hn.mono hv)
  have hle := card_le_card hv
  apply False.elim
  unfold gate at hu
  have hw := m.mode
  unfold U at hle
  rcases show w = 0 ∨ w = 1 by omega with rfl|rfl <;> simp only [zero_mul,one_mul] at * <;> omega

lemma Costs.early (r : Costs P h F t a) (hh : 0 < h) (hw : w ≤ 1) (ht : horizon w h ≤ T)
    (hn : (hits h g a).Nonempty) (hu : u < gate w h (hits h g a).card)
    (he : (done h u t).Nonempty) :
    h-1 + (w+1)*(done h u t).card ≤ u :=
  (r.prefix hh hw (hu.trans_le ((gate_le hh (many ..)).trans ht))).early hh hn hu he

lemma done_eq (ht : ∀ i ∈ level h, t i ≤ u) : done h u t = level h :=
  filter_true_of_mem ht

theorem Costs.budget (r : Costs P h F t a) (hh : 0 < h) (hw : w ≤ 1)
    (ht : horizon w h ≤ T) (hn : (hits h g a).Nonempty)
    (hb : ∀ i ∈ level h, t i ≤ u) :
    gate w h (hits h g a).card ≤ u := by
  by_contra! he
  have hh' : (done h u t).Nonempty := by
    rw [done_eq hb]
    exact hn.mono (filter_subset ..)
  have ha := r.early hh hw ht hn he hh'
  rw [done_eq hb] at ha
  apply he.not_ge
  exact (gate_mono w h (many ..)).trans ((Nat.sub_le ..).trans ha)

/-- At zero error, every earlier code must also have been produced, as
every level-h code is either tested or eligible for the final return. -/
theorem Costs.all (r : Costs P h F t a) (hh : 0 < h) (hw : w ≤ 1)
    (ht : horizon w h ≤ T) (ha : ∀ i ∈ level h, a i = g)
    (hb : ∀ i ∈ level h, t i ≤ u) :
    horizon w h ≤ u+w := by
  by_contra! he
  obtain ⟨n,S,L,hnu,m,hs⟩ := r.prefix hh hw (show u < T by omega)
  have hv : level h ⊆ S ∧ (level h).card ≤ L.card + w := by
    rcases hs with ⟨rfl,hs⟩ | ⟨hs,hc⟩
    · have hl : level h ⊆ L := fun i hi => Classical.byContradiction fun e =>
        (hs i hi e).not_ge (hb i hi)
      exact ⟨hl.trans m.tested,(card_le_card hl).trans (Nat.le_add_right ..)⟩
    have hl : level h ⊆ L ∪ hits h g a := fun i hi =>
      mem_union_right _ (mem_filter.mpr ⟨hi, ha i hi⟩)
    exact ⟨hl.trans hs,(card_le_card hl).trans hc⟩
  have hc := m.complete hv.1
  have := hv.2
  unfold horizon at he
  rcases show w = 0 ∨ w = 1 by omega with rfl|rfl <;>
    simp only [zero_mul,one_mul] at * <;> omega

end Tape

end ShortGCD.Search
