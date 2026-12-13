module

public import ShortGCD.Search.Free

@[expose] public section

/-! # Time and space for a derivation

The live values form a finite set. A single paid instruction may overwrite
an operand and discard other values. Free moves may discard arbitrary
values and reload a single permitted input. Choosing the empty set of
reloads models storage with both inputs initially present and no resets.
-/

namespace ShortGCD.Hierarchy

open Finset Search

abbrev Gate := ℕ → ℕ → ℕ → Prop

inductive Trace (op : Gate) (F : Finset ℕ) (k : ℕ) :
    Finset ℕ → ℕ → Finset ℕ → Prop
  | start (P) : P.card ≤ k → Trace op F k P 0 P
  | drop {A P Q t} : Trace op F k A t P → Q ⊆ P → Trace op F k A t Q
  | read {A P Q t x} : Trace op F k A t P → x ∈ F → Q ⊆ insert x P →
      Q.card ≤ k → Trace op F k A t Q
  | step {A P Q t x y z} : Trace op F k A t P → x ∈ P → y ∈ P → op x y z →
      Q ⊆ insert z P → Q.card ≤ k → Trace op F k A (t+1) Q

/-- At most `t` paid instructions suffice. -/
def Reach (op : Gate) (A F : Finset ℕ) (k t d : ℕ) :=
  ∃ n ≤ t, ∃ P, Trace op F k A n P ∧ d ∈ P

def remGate (x y z : ℕ) : Prop := 0 < y ∧ x%y = z

def graphGate (S : Finset ℕ) (i j z : ℕ) : Prop :=
  i < j ∧ z = node i j ∧ z ∈ S

variable {op op' : Gate} {A F P Q S T : Finset ℕ} {k l n t d x y z : ℕ}

lemma Trace.bound (h : Trace op F k A t P) : P.card ≤ k := by
  induction h with
  | start hp => exact hp
  | drop _ hs ih => exact (card_le_card hs).trans ih
  | read _ _ _ hp => exact hp
  | step _ _ _ _ _ hp => exact hp

lemma Trace.trans (h : Trace op F k A n P) (e : Trace op F k P t Q) :
    Trace op F k A (n+t) Q := by
  induction e with
  | start => exact h
  | drop _ hs ih => exact ih.drop hs
  | read _ hx hs hk ih => exact ih.read hx hs hk
  | step _ hx hy ho hs hk ih => exact ih.step hx hy ho hs hk

lemma Trace.widen (h : Trace op F k A t P) (hk : k ≤ l) :
    Trace op F l A t P := by
  induction h with
  | start hp => exact .start _ (hp.trans hk)
  | drop _ hs ih => exact ih.drop hs
  | read _ hx hs hp ih => exact ih.read hx hs (hp.trans hk)
  | step _ hx hy ho hs hp ih => exact ih.step hx hy ho hs (hp.trans hk)

lemma Trace.keep (h : Trace op F k A t P) (x : ℕ) :
    Trace op F (k+1) (insert x A) t (insert x P) := by
  have room {U : Finset ℕ} (hu : U.card ≤ k) : (insert x U).card ≤ k+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right hu _)
  induction h with
  | start hp => exact .start _ (room hp)
  | drop _ hs ih => exact ih.drop (insert_subset_insert _ hs)
  | read _ hy hs hp ih =>
    refine ih.read hy ?_ (room hp)
    rw [insert_comm]
    exact insert_subset_insert _ hs
  | step _ hy hz ho hs hp ih =>
    refine ih.step (mem_insert_of_mem hy) (mem_insert_of_mem hz) ho ?_ (room hp)
    rw [insert_comm]
    exact insert_subset_insert _ hs

lemma Trace.map (h : Trace op F k A t P) (f : ℕ → ℕ)
    (e : ∀ {i j w}, op i j w → op' (f i) (f j) (f w)) :
    Trace op' (F.image f) k (A.image f) t (P.image f) := by
  induction h with
  | start hp => exact .start _ (card_image_le.trans hp)
  | drop _ hs ih => exact ih.drop (image_mono f hs)
  | read _ hx hs hp ih =>
    refine ih.read (mem_image_of_mem f hx) ?_ (card_image_le.trans hp)
    rw [← image_insert]
    exact image_mono f hs
  | step _ hx hy ho hs hp ih =>
    refine ih.step (mem_image_of_mem f hx) (mem_image_of_mem f hy)
      (e ho) ?_ (card_image_le.trans hp)
    rw [← image_insert]
    exact image_mono f hs

lemma Trace.free (h : Trace op F k A t P) (hf : F ⊆ T) :
    Trace op T k A t P := by
  induction h with
  | start hp => exact .start _ hp
  | drop _ hs ih => exact ih.drop hs
  | read _ hx hs hp ih => exact ih.read (hf hx) hs hp
  | step _ hx hy ho hs hp ih => exact ih.step hx hy ho hs hp

lemma Reach.widen (h : Reach op A F k t d) (hk : k ≤ l) (hf : F ⊆ T) :
    Reach op A T l t d := by
  obtain ⟨n,hn,P,hp,hd⟩ := h
  exact ⟨n,hn,P,(hp.widen hk).free hf,hd⟩

lemma Reach.map (h : Reach op A F k t d) (f : ℕ → ℕ)
    (e : ∀ {i j w}, op i j w → op' (f i) (f j) (f w)) :
    Reach op' (A.image f) (F.image f) k t (f d) := by
  obtain ⟨n,hn,P,hp,hd⟩ := h
  exact ⟨n,hn,_,hp.map f e,mem_image_of_mem f hd⟩


lemma Trace.derives (h : Trace remGate F k A t P) (hf : F ⊆ A) :
    ∃ U, Derives A t U ∧ P ⊆ U := by
  induction h with
  | start => exact ⟨_,.refl _,Subset.refl _⟩
  | drop _ hs ih =>
    obtain ⟨U,hu,he⟩ := ih
    exact ⟨U,hu,hs.trans he⟩
  | read _ hx hs _ ih =>
    obtain ⟨U,hu,he⟩ := ih
    exact ⟨U,hu,hs.trans (insert_subset (hu.subset (hf hx)) he)⟩
  | step _ hx hy ho hs _ ih =>
    obtain ⟨U,hu,he⟩ := ih
    obtain ⟨hy',rfl⟩ := ho
    exact ⟨_,.step hu (he hx) (he hy) hy',hs.trans (insert_subset_insert _ he)⟩

lemma Reach.generates (h : Reach remGate A F k t d) (hf : F ⊆ A) :
    Generates A t d := by
  obtain ⟨n,hn,P,hp,hd⟩ := h
  obtain ⟨U,hu,he⟩ := hp.derives hf
  exact ⟨n,U,hn,hu,he hd⟩

lemma of_derives (h : Derives A t P) : Trace remGate ∅ (A.card+t) A t P := by
  induction h with
  | refl => exact .start _ le_rfl
  | step h hx hy hp ih =>
    refine (ih.widen (Nat.le_succ _)).step hx hy ⟨hp,rfl⟩ (Subset.refl _) ?_
    exact (card_insert_le ..).trans (Nat.add_le_add_right ih.bound _)

lemma of_generates (h : Generates A t d) : Reach remGate A ∅ (A.card+t) t d := by
  obtain ⟨n,U,hn,hu,hd⟩ := h
  exact ⟨n,hn,U,(of_derives hu).widen (Nat.add_le_add_left hn _),hd⟩

lemma Trace.history (h : Trace (graphGate S) F k {0,1} t P) (hf : F ⊆ {0,1}) :
    ∃ U, History t U ∧ P ⊆ U := by
  induction h with
  | start => exact ⟨_,History.start,Subset.refl _⟩
  | drop _ hs ih =>
    obtain ⟨U,hu,he⟩ := ih
    exact ⟨U,hu,hs.trans he⟩
  | read _ hx hs _ ih =>
    obtain ⟨U,hu,he⟩ := ih
    have hh : ({0,1} : Finset ℕ) ⊆ U := insert_subset hu.left (singleton_subset_iff.mpr hu.right)
    exact ⟨U,hu,hs.trans (insert_subset (hh (hf hx)) he)⟩
  | step _ hx hy ho hs _ ih =>
    obtain ⟨U,hu,he⟩ := ih
    obtain ⟨hlt,rfl,_⟩ := ho
    exact ⟨_,hu.push (he hx) (he hy) hlt,hs.trans (insert_subset_insert _ he)⟩

end ShortGCD.Hierarchy
