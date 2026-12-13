module

public import ShortGCD.Deterministic.Verify

@[expose] public section

/-! # Guarded computations with live values

A computation tracks just the values which still have to be present
in the registers. A small expression can also be evaluated with
any specified set of other values retained.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset
open TailProgram (inputs)
open scoped Classical

variable {S T U : Finset ℕ} {a b x y z n m w t : ℕ}

def Keeps (s : Store) (S : Finset ℕ) := ∀ x ∈ S, ∃ i, s i = x

def Plan (z : ℕ) (S : Finset ℕ) (n : ℕ) (T : Finset ℕ) :=
  ∀ s : Store, Keeps s S → ∃ w : Code, w.length ≤ n ∧ Guard z s w ∧ Keeps (run s w) T

lemma Plan.drop (h : T ⊆ S) : Plan z S 0 T :=
  fun _ hs => ⟨[],le_rfl,trivial,fun _ hx => hs _ (h hx)⟩

lemma Plan.trans (h : Plan z S n T) (g : Plan z T m U) : Plan z S (n+m) U := by
  intro s hs
  obtain ⟨p,hp,hg,ht⟩ := h s hs
  obtain ⟨q,hq,hf,hu⟩ := g _ ht
  exact ⟨p++q,by rw [List.length_append]; exact Nat.add_le_add hp hq,
    (guard_append ..).mpr ⟨hg,hf⟩,by rw [run_append]; exact hu⟩

lemma Plan.cost (h : Plan z S n T) (hc : n ≤ m) : Plan z S m T := by
  intro s hs
  obtain ⟨p,hp,hg,ht⟩ := h s hs
  exact ⟨p,hp.trans hc,hg,ht⟩

lemma Plan.finish (h : Plan z S n T) (hu : U ⊆ T) : Plan z S n U :=
  h.trans (.drop hu)

lemma Plan.rem (hc : #S < 22) (hx : x ∈ S) (hy : y ∈ S) (hz : z ≤ y) :
    Plan z S 1 (insert (x%y) S) := by
  intro s hs
  choose f hf using (fun x : S => hs x x.property)
  have hcap : #(univ.image f) < #(univ : Finset Slot) := by
    refine lt_of_le_of_lt card_image_le ?_
    simpa [Slot] using hc
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card hcap
  let i := f ⟨x,hx⟩
  let j := f ⟨y,hy⟩
  have hi : s i = x := hf _
  have hj : s j = y := hf _
  refine ⟨[(i,j,d)],le_rfl,⟨.inr (by change z ≤ s j; rwa [hj]),trivial⟩,?_⟩
  intro v hv
  rcases mem_insert.mp hv with rfl|hm
  · refine ⟨d,?_⟩
    change Function.update s d (s i % s j) d = _
    rw [Function.update_self,hi,hj]
  · have hne : f ⟨v,hm⟩ ≠ d := fun e => hd (mem_image.mpr ⟨⟨v,hm⟩,mem_univ _,e⟩)
    refine ⟨f ⟨v,hm⟩,?_⟩
    change Function.update s d (s i % s j) _ = _
    rw [Function.update_of_ne hne]
    exact hf _

lemma Plan.available (h : Plan z {a,b} n T) (hx : x ∈ T) : Available a b z n x := by
  have hi : Keeps (inputs 22 a b) {a,b} := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact ⟨0,by simp [inputs]⟩
    · exact ⟨1,by simp [inputs]⟩
  obtain ⟨p,hp,hg,ht⟩ := h _ hi
  obtain ⟨i,hi⟩ := ht _ hx
  exact ⟨p,i,hp,hg,hi⟩

def Build (z : ℕ) (S : Finset ℕ) (w n x : ℕ) :=
  ∀ T : Finset ℕ, S ⊆ T → #T + w ≤ 22 → Plan z T n (insert x T)

lemma Build.get (h : x ∈ S) : Build z S 0 0 x := by
  intro T ht _
  exact .drop (insert_subset (ht h) (Subset.refl _))

lemma Build.widen (h : Build z S w n x) (hw : w ≤ t) : Build z S t n x :=
  fun T hs ht => h T hs (by omega)

lemma Build.cost (h : Build z S w n x) (hn : n ≤ m) : Build z S w m x :=
  fun T hs ht => (h T hs ht).cost hn

lemma Build.start (h : Build z S w n x) (ht : S ⊆ T) : Build z T w n x :=
  fun U hu hw => h U (ht.trans hu) hw

lemma Build.rem (h : Build z S w n x) (g : Build z S t m y) (hz : z ≤ y) :
    Build z S (w+t+3) (n+m+1) (x%y) := by
  intro T hs ht
  have hx := card_insert_le x T
  have hy := card_insert_le y (insert x T)
  have h₁ := h T hs (by omega)
  have h₂ := g (insert x T) (hs.trans (subset_insert ..)) (by omega)
  have h₃ := Plan.rem (S:=insert y (insert x T)) (by omega)
    (mem_insert_of_mem (mem_insert_self x T)) (mem_insert_self ..) hz
  exact ((h₁.trans h₂).trans h₃).finish
    (insert_subset_insert _ ((subset_insert ..).trans (subset_insert ..)))

lemma Build.run (h : Build z S w n x) (hw : #S+w ≤ 22) :
    Plan z S n (insert x S) := h S (Subset.refl _) hw

lemma Build.four {c d : ℕ} (ha : Build z S w n a) (hb : Build z S w n b)
    (hc : Build z S w n c) (hd : Build z S w n d) (hw : #S+3+w ≤ 22) :
    Plan z S (4*n) (insert a (insert b (insert c (insert d S)))) := by
  have hd' := card_insert_le d S
  have hc' := card_insert_le c (insert d S)
  have hb' := card_insert_le b (insert c (insert d S))
  have h₁ := hd.run (by omega)
  have hs := subset_insert d S
  have h₂ := hc _ hs (by omega)
  have hs' := hs.trans (subset_insert c _)
  have h₃ := hb _ hs' (by omega)
  have h₄ := ha _ (hs'.trans (subset_insert b _)) (by omega)
  exact (((h₁.trans h₂).trans h₃).trans h₄).cost (by omega)

lemma build_euclid {e : ℕ → ℕ} {N : ℕ} (s : GreedyProbe.Segment e N)
    (hz : z ≤ e N) (hn : n+1 ≤ N) :
    Build z {e 0,e 1} 3 N (e n) := by
  intro T ht hw
  have h (i : ℕ) (hi : i+1 ≤ N) :
      Plan z T i (insert (e (i+1)) (insert (e i) T)) := by
    induction i with
    | zero =>
      refine .drop (insert_subset (ht (by simp)) (insert_subset (ht (by simp)) (Subset.refl _)))
    | succ i ih =>
      have hj := ih (by omega)
      have h₁ := card_insert_le (e i) T
      have h₂ := card_insert_le (e (i+1)) (insert (e i) T)
      have h₃ := Plan.rem (S:=insert (e (i+1)) (insert (e i) T)) (by omega)
        (mem_insert_of_mem (mem_insert_self ..)) (mem_insert_self ..)
        (hz.trans (s.mono (by omega : i+1 ≤ N) le_rfl))
      rw [show i+1+1 = i+2 by omega,s.step i hi]
      apply (hj.trans h₃).finish
      exact insert_subset_insert _ (insert_subset_insert _ (subset_insert ..))
  exact ((h _ hn).finish (subset_insert ..)).cost (by omega)

end ShortGCD.Deterministic.Initialization
