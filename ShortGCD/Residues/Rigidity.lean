module

public import ShortGCD.Residues.Closure
public import ShortGCD.Residues.Path

@[expose] public section

/-! # A certificate with only one extra fact is Euclid's path

After reserving a fact for zero, every other output must be new
and indispensable for generating the gcd. Mark the vertices of a
Euclidean suffix. The only way to propagate the marking beyond it
is to supply its immediate predecessor.
-/

namespace ShortGCD.Residues
open Finset Diagram TotalGuess

variable {F : Finset RemFact} {a b x y w v z : ℕ} {U : Cert}

structure Tight (F : Finset RemFact) (a b : ℕ) : Prop where
  lt : b < a
  pos : 0 < b
  sound : SoundRems F
  gen : ∀ f ∈ F, Reach F a b f.1 ∧ Reach F a b f.2.1
  fresh : ∀ f ∈ F, result f ≠ a ∧ result f ≠ b
  unique : Set.InjOn result F
  cost : (interior a b F).card = G a b
  mark : Forces F a b
  last : ∃ x, (x,Nat.gcd a b,0) ∈ F ∧ Nat.gcd a b < x

theorem tight (hu : Checks F a b) (hab : b < a) (hb : 0 < b)
    (hc : F.card ≤ G a b + 1) : Tight F a b := by
  have hp := hb.trans hab
  have hlo := interior_bound hp hu.sound hu.reach
  obtain ⟨x,y,hf,hl⟩ := has_exact hu hab hb
  have h0 : 0 ∉ interior a b F := by simp [Diagram.interior]
  have hsub : insert 0 (interior a b F) ⊆ F.image result :=
    insert_subset (mem_image_of_mem result hf) (filter_subset _ _)
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem h0] at hcard
  have he : (F.image result).card = F.card := le_antisymm card_image_le (by omega)
  have hall := eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem h0]; omega)
  have hi := card_image_iff.mp he
  have ha : Anchor F y := by
    intro w v h _
    have e : (w,v,0) = (x,y,0) := hi h hf rfl
    exact (Prod.mk.inj (Prod.mk.inj e).2).1
  have hy : y ≠ 0 := (hu.sound _ hf).1
  have hg := anchor_eq hu hab hb ha (Nat.pos_of_ne_zero hy)
  subst y
  refine ⟨hab,hb,hu.sound,hu.gen,?_,hi,by omega,forces hu hab hb ha,⟨x,hf,hl⟩⟩
  intro f h
  have hmem := mem_image_of_mem result h
  rw [← hall] at hmem
  rcases mem_insert.mp hmem with hz|hm
  · omega
  · exact (mem_filter.mp hm).2.2

namespace Tight

lemma first (h : Tight F a b) (hy : 0 < y) (ht : facts x y ⊆ F) :
    Reach F a b x ∧ Reach F a b y := by
  rw [facts_step x hy.ne'] at ht
  exact h.gen _ (ht (mem_insert_self ..))

/-- A forward propagation below the second largest vertex cannot
create a new point. Otherwise the new point could be discarded
while preserving the entire suffix and both its inputs. -/
lemma small (h : Tight F a b) (hl : y < x) (hy : 0 < y)
    (ht : facts x y ⊆ F) (hg : Nat.gcd x y = Nat.gcd a b)
    (hf : (w,v,z) ∈ F) (hz : z < y) : z ∈ points x y := by
  by_cases h0 : z = 0
  · exact h0.symm ▸ (endpoints x y).1
  let T := F.filter fun f => y ≤ result f ∨ f ∈ facts x y
  have hsub : T ⊆ F := filter_subset _ _
  have hpath : facts x y ⊆ T := fun _ h => mem_filter.mpr ⟨ht h,.inr h⟩
  have hkeep : ∀ f ∈ F, y ≤ result f → f ∈ T :=
    fun _ h e => mem_filter.mpr ⟨h,.inl e⟩
  obtain ⟨hx,hy'⟩ := h.first hy ht
  have hr := recover hpath (retain h.sound hkeep hx hl.le) (retain h.sound hkeep hy' le_rfl)
  rw [hg] at hr
  have hlo := interior_bound (h.pos.trans h.lt) (fun f e => h.sound f (hsub e)) hr
  have heq : interior a b T = interior a b F :=
    eq_of_subset_of_card_le (filter_subset_filter _ (image_mono _ hsub)) (h.cost.trans_le hlo)
  have hh : z ∈ interior a b F := mem_filter.mpr
    ⟨mem_image_of_mem result hf,Nat.pos_of_ne_zero h0,h.fresh _ hf⟩
  rw [← heq] at hh
  obtain ⟨f,hf',rfl⟩ := mem_image.mp (mem_filter.mp hh).1
  have hm := ((mem_filter.mp hf').2).resolve_left hz.not_ge
  exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem result hm))

/-- If the predecessor is missing, the suffix already has a closed
vertex set. Uniqueness is used for the backward implication. -/
lemma closed (h : Tight F a b) (hl : y < x) (hy : 0 < y)
    (ht : facts x y ⊆ F) (hg : Nat.gcd x y = Nat.gcd a b)
    (hn : ∀ w, (w,x,y) ∈ F → w ≤ x) : Closed F (points x y : Set ℕ) := by
  intro w v z hf hv
  change v ∈ points x y at hv
  change w ∈ points x y ↔ z ∈ points x y
  obtain ⟨hp,he⟩ := h.sound _ hf
  dsimp only at hp he
  have hz := he.trans_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero hp))
  have htop := top hv
  by_cases hw : w < v
  · rw [he,Nat.mod_eq_of_lt hw]
  constructor
  · intro hw'
    rcases Nat.eq_or_lt_of_le (le_of_not_gt hw) with rfl|d
    · rw [he,Nat.mod_self]
      exact (endpoints x y).1
    · have := top hw'
      exact h.small hl hy ht hg hf (by omega)
  · intro hz'
    simp only [points,mem_insert,mem_image] at hz'
    rcases hz' with rfl|rfl|⟨f,ef,hf'⟩
    · omega
    · have ev : v = x := by omega
      subst v
      have ew : w = x := le_antisymm (hn w hf) (le_of_not_gt hw)
      simp [ew,points]
    · have eq : f = (w,v,z) := h.unique (ht ef) hf hf'
      subst f
      exact (operands ef).1

lemma reached (h : Tight F a b) (hl : y < x) (ht : facts x y ⊆ F)
    (hg : Nat.gcd x y = Nat.gcd a b) (hc : Closed F (points x y : Set ℕ)) :
    x = a ∧ y = b := by
  obtain ⟨h0,hg'⟩ := endpoints x y
  rw [hg] at hg'
  obtain ⟨ha,hb⟩ := h.mark _ h0 hg' hc
  change a ∈ points x y at ha
  change b ∈ points x y at hb
  simp only [points,mem_insert,mem_image] at ha hb
  have hab := h.lt
  have h₁ : a = x ∨ a = y := by
    rcases ha with ha|ha|⟨f,hf,he⟩
    · exact .inl ha
    · exact .inr ha
    · exact ((h.fresh _ (ht hf)).1 he).elim
  rcases hb with hb|hb|⟨f,hf,he⟩
  · omega
  · omega
  · exact ((h.fresh _ (ht hf)).2 he).elim

theorem extend (h : Tight F a b) {x y : ℕ} (hl : y < x) (hy : 0 < y)
    (ht : facts x y ⊆ F) (hg : Nat.gcd x y = Nat.gcd a b) : facts a b ⊆ F := by
  by_cases hn : ∀ w, (w,x,y) ∈ F → w ≤ x
  · obtain ⟨rfl,rfl⟩ := h.reached hl ht hg (h.closed hl hy ht hg hn)
    exact ht
  push Not at hn
  obtain ⟨w,hf,hw⟩ := hn
  have he : y = w%x := (h.sound _ hf).2
  have hw' : w ≤ a := bound h.sound h.lt.le (h.gen _ hf).1
  have hx := hy.trans hl
  have ht' : facts w x ⊆ F := by
    rw [facts_step _ hx.ne',← he]
    exact insert_subset hf ht
  have hg' : Nat.gcd w x = Nat.gcd a b := by rw [← gcd_step,← he,hg]
  exact h.extend hw hx ht' hg'
termination_by a-x
decreasing_by omega

theorem contains (h : Tight F a b) : facts a b ⊆ F := by
  obtain ⟨w,hw,hl⟩ := h.last
  have hg := Nat.gcd_pos_of_pos_right a h.pos
  have he : 0 = w % Nat.gcd a b := (h.sound _ hw).2
  apply h.extend hl hg
  · rw [facts_step _ hg.ne',← he,facts_zero]
    simpa using hw
  · rw [← gcd_step,← he,Nat.gcd_zero_right]

end Tight

/-- **Rigidity.** With at most one call beyond generation, the set
of remainder facts is uniquely determined. -/
theorem Checks.rigidity (hu : Checks F a b) (hab : b < a) (hb : 0 < b)
    (hc : F.card ≤ G a b + 1) : F = facts a b := by
  symm
  apply eq_of_subset_of_card_le (tight hu hab hb hc).contains
  rw [facts_card]
  exact hc.trans ((G_lt_callsGcd (hb.trans hab) hb hab.ne').trans_le
    (OptimalPaths.certificate_bound a b))

/-- The same uniqueness for the ordinary zero-test structure. -/
theorem rigidity (hu : U.CertifiesGcd a b) (h1 : U.eq1s = ∅) (hab : b < a) (hb : 0 < b)
    (hc : U.rems.card ≤ G a b + 1) : U.rems = facts a b :=
  (of_cert hu h1 hab.le).rigidity hab hb hc

/-- Even free access to the entire order on the diagram cannot
improve the minimum number of remainder facts. -/
theorem Checks.lower (hu : Checks F a b) (hab : b < a) (hb : 0 < b) :
    Book.callsGcd a b ≤ F.card := by
  rw [Book.callsGcd_eq]
  by_cases hc : F.card ≤ G a b + 1
  · rw [hu.rigidity hab hb hc,facts_card]
    exact OptimalPaths.certificate_bound a b
  · exact (callsGcd_le (hb.trans hab)).trans (by omega)

theorem comparison_cost (hab : b < a) (hb : 0 < b) (n : ℕ) :
    (∃ F, Checks F a b ∧ F.card ≤ n) ↔ Book.callsGcd a b ≤ n := by
  constructor
  · rintro ⟨F,h,hc⟩
    exact (h.lower hab hb).trans hc
  · intro hc
    obtain ⟨U,hU,h1,hk⟩ := Nat.sInf_mem (callsGcd_set_nonempty a b)
    rw [Book.callsGcd_eq] at hc
    exact ⟨_,of_cert hU h1 hab.le,(show U.rems.card = callsGcd a b from hk).trans_le hc⟩

end ShortGCD.Residues

namespace ShortGCD

open TotalGuess (divisions)

/-- **Exact certificate cost.** On distinct positive inputs, use
Euclid's path or generate the gcd and verify both inputs. -/
theorem callsGcd_exact {a b : ℕ} (hab : b < a) (hb : 0 < b) :
    callsGcd a b = min (divisions a b) (G a b + 2) := by
  have ha := hb.trans hab
  refine le_antisymm (le_min (OptimalPaths.certificate_bound _ _) (callsGcd_le ha)) ?_
  by_cases h : G a b + 2 ≤ callsGcd a b
  · exact min_le_of_right_le h
  obtain ⟨U,hU,h1,hk⟩ := Nat.sInf_mem (callsGcd_set_nonempty a b)
  have he : U.rems.card = callsGcd a b := hk
  rw [Residues.rigidity hU h1 hab hb (by omega),Residues.facts_card] at he
  exact min_le_of_left_le he.le

theorem Book.callsGcd_exact {a b : ℕ} (hab : b < a) (hb : 0 < b) :
    Book.callsGcd a b = min (divisions a b) (G a b + 2) := by
  rw [Book.callsGcd_eq,ShortGCD.callsGcd_exact hab hb]

end ShortGCD
