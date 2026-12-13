module

public import ShortGCD.OptimalPaths

@[expose] public section

/-! # The set of remainder facts on a Euclidean path

The first two vertices and the set of outputs recover all vertices,
including the final zero. Use this description to inspect a path
backwards, one predecessor at a time.
-/

namespace ShortGCD.Residues
open Finset Diagram TotalGuess

variable {F : Finset RemFact} {x y z a b : ℕ} {f : RemFact}

/-- Every remainder fact on the run, including the final exact division. -/
def facts (x y : ℕ) : Finset RemFact :=
  if _h : y = 0 then ∅ else insert (x,y,x%y) (facts y (x%y))
termination_by y
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

@[simp] lemma facts_zero (x : ℕ) : facts x 0 = ∅ := by rw [facts,dite_eq_left rfl]

lemma facts_step (x : ℕ) (hy : y ≠ 0) :
    facts x y = insert (x,y,x%y) (facts y (x%y)) := by rw [facts,dite_eq_right hy]

lemma facts_lt (hf : f ∈ facts x y) : f.2.1 ≤ y ∧ result f < y := by
  induction y,x using Nat.gcd.induction with
  | H0 x => simp at hf
  | H1 y x hy ih =>
    have hlt := Nat.mod_lt x hy
    rw [facts_step x hy.ne'] at hf
    rcases mem_insert.mp hf with rfl|hf
    · exact ⟨le_rfl,hlt⟩
    · exact ⟨(ih hf).1.trans hlt.le,(ih hf).2.trans hlt⟩

@[simp] theorem facts_card (x y : ℕ) : (facts x y).card = divisions x y := by
  induction y,x using Nat.gcd.induction with
  | H0 x => simp
  | H1 y x hy ih =>
    have hn : (x,y,x%y) ∉ facts y (x%y) :=
      fun h => (Nat.mod_lt x hy).not_ge (facts_lt h).1
    rw [facts_step x hy.ne',card_insert_of_notMem hn,ih,divisions_step x hy.ne']

/-- The two leading vertices and every result. -/
def points (x y : ℕ) := insert x (insert y ((facts x y).image result))

lemma points_step (x : ℕ) (hy : y ≠ 0) :
    points x y = insert x (points y (x%y)) := by
  simp only [points,facts_step x hy,image_insert,result]

lemma endpoints (x y : ℕ) : 0 ∈ points x y ∧ Nat.gcd x y ∈ points x y := by
  induction y,x using Nat.gcd.induction with
  | H0 x => simp [points]
  | H1 y x hy ih =>
    rw [points_step x hy.ne',← gcd_step x y]
    exact ⟨mem_insert_of_mem ih.1,mem_insert_of_mem ih.2⟩

lemma operands (hf : f ∈ facts x y) : f.1 ∈ points x y ∧ f.2.1 ∈ points x y := by
  induction y,x using Nat.gcd.induction with
  | H0 x => simp at hf
  | H1 y x hy ih =>
    rw [facts_step x hy.ne'] at hf
    rcases mem_insert.mp hf with rfl|hf
    · simp [points]
    · rw [points_step x hy.ne']
      exact ⟨mem_insert_of_mem (ih hf).1,mem_insert_of_mem (ih hf).2⟩

lemma top (hz : z ∈ points x y) : z = x ∨ z = y ∨ z < y := by
  simp only [points,mem_insert,mem_image] at hz
  rcases hz with h|h|⟨f,hf,rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (facts_lt hf).2)

lemma recover (hf : facts x y ⊆ F) (hx : Reach F a b x) (hy : Reach F a b y) :
    Reach F a b (Nat.gcd x y) := by
  induction y,x using Nat.gcd.induction with
  | H0 x => simpa using hx
  | H1 y x hy' ih =>
    rw [facts_step x hy'.ne'] at hf
    rw [← gcd_step x y]
    exact ih ((subset_insert _ _).trans hf) hy (.step (hf (mem_insert_self ..)) hx hy)

/-- Discarding all small outputs preserves reachability of large values. -/
lemma retain (hs : SoundRems F) {T : Finset RemFact}
    (ht : ∀ f ∈ F, y ≤ result f → f ∈ T) (hr : Reach F a b x) (hx : y ≤ x) :
    Reach T a b x := by
  induction hr with
  | left => exact .left
  | right => exact .right
  | step hf _ _ ih ih' =>
    obtain ⟨hv,he⟩ := hs _ hf
    exact .step (ht _ hf hx) (ih (hx.trans (he.trans_le (Nat.mod_le _ _))))
      (ih' (hx.trans (he.trans_le (Nat.mod_lt _ (Nat.pos_of_ne_zero hv)).le)))

end ShortGCD.Residues
