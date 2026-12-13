module

public import ShortGCD.Hierarchy.Safety
public import ShortGCD.TailProgram

@[expose] public section

/-! # Live sets and fixed-width registers

With no free reloads the live-set cost agrees with the cost of generation in
a tuple of work registers. The argument works at every width. In particular
the conventions for overwriting a parent and routing copies agree.
-/

namespace ShortGCD.Hierarchy

open Finset

open TailProgram

variable {k i n a b x y z : ℕ} {A P Q : Finset ℕ} {r s : Registers k}

def stores (r : Registers k) (P : Finset ℕ) := ∀ x ∈ P, ∃ i, r i = x

lemma vacant (h : stores r P) (hQ : Q ⊆ insert z P) (hc : #Q ≤ k) (hz : z ∈ Q) :
    ∃ j, stores (Function.update r j z) Q := by
  classical
  have hk : 0 < k := (card_pos.mpr ⟨z,hz⟩).trans_le hc
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have available (x) (hx : x ∈ Q.erase z) : ∃ i, r i = x := by
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact h x ((mem_insert.mp (hQ hx)).resolve_left hne)
  choose! loc hl using available
  let I := (Q.erase z).image loc
  have hsize : #I < #(univ : Finset (Fin k)) := by
    rw [card_univ,Fintype.card_fin]
    exact card_image_le.trans_lt ((card_erase_lt_of_mem hz).trans_le hc)
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hsize
  refine ⟨j,fun x hx => ?_⟩
  by_cases he : x = z
  · exact ⟨j,by simp [he]⟩
  have hx' := mem_erase.mpr ⟨he,hx⟩
  have hne : loc x ≠ j := fun h' => hj (h' ▸ mem_image_of_mem loc hx')
  exact ⟨_,(Function.update_of_ne hne ..).trans (hl x hx')⟩

/-- Place the live set into the available tuple, skipping any call that
did not contribute a retained result. -/
theorem Trace.realize (h : Trace remGate ∅ k A n P) (hs : stores r A) :
    ∃ i ≤ n, ∃ s : Registers k, stores s P ∧
      ∀ {j z}, Run s j z → Run r (i+j) z := by
  induction h with
  | start =>
    exact ⟨0,le_rfl,r,hs,fun hr => by simpa using hr⟩
  | drop _ hsub ih =>
    obtain ⟨i,hi,s,hg,hr⟩ := ih
    exact ⟨i,hi,s,fun x hx => hg x (hsub hx),hr⟩
  | read _ hx => simp at hx
  | @step P Q n x y z _ hx hy hop hsub hc ih =>
    obtain ⟨i,hi,s,hg,hr⟩ := ih
    by_cases hz : z ∈ Q
    · obtain ⟨j,hj⟩ := hg x hx
      obtain ⟨l,hl⟩ := hg y hy
      obtain ⟨d,hd⟩ := vacant hg hsub hc hz
      refine ⟨i+1,Nat.succ_le_succ hi,_,hd,?_⟩
      intro m t he
      rw [show i+1+m = i+(m+1) by omega]
      apply hr
      apply Run.mod j l d (hl.symm ▸ hop.1)
      rwa [hj,hl,hop.2]
    · refine ⟨i,hi.trans (Nat.le_succ _),s,fun x hx => hg x ?_,hr⟩
      exact (mem_insert.mp (hsub hx)).resolve_left (fun h => hz (h ▸ hx))

def values (r : Registers k) := univ.image r

lemma value_mem (r : Registers k) (i : Fin k) : r i ∈ values r :=
  mem_image_of_mem r (mem_univ i)

lemma values_size (r : Registers k) : #(values r) ≤ k :=
  card_image_le.trans (by simp)

theorem record (h : Run r n z) (hp : Trace remGate ∅ k A i (values r)) :
    ∃ P, Trace remGate ∅ k A (i+n) P ∧ z ∈ P := by
  induction h generalizing i with
  | ret r l => exact ⟨_,hp,value_mem r l⟩
  | @mod r j l d hpos n v _ ih =>
    rw [show i+(n+1) = i+1+n by omega]
    apply ih
    apply hp.step (value_mem r j) (value_mem r l) (show remGate (r j) (r l) (r j%r l)
      from ⟨hpos,rfl⟩) _ (values_size _)
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    by_cases e : u = d
    · simp [e]
    · rw [Function.update_of_ne e]
      exact mem_insert_of_mem (value_mem _ _)
  | route f _ ih =>
    apply ih
    apply hp.drop
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact value_mem _ _

lemma stores_inputs (hk : 2 ≤ k) : stores (inputs k a b) {a,b} := by
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨⟨0,by omega⟩,rfl⟩
  · rw [mem_singleton.mp hx]
    exact ⟨⟨1,by omega⟩,rfl⟩

theorem register_iff (hk : 2 ≤ k) :
    Reach remGate {a,b} ∅ k n z ↔ ∃ i ≤ n, Run (inputs k a b) i z := by
  constructor
  · rintro ⟨t,ht,P,h,hz⟩
    obtain ⟨i,hi,s,hs,he⟩ := h.realize (stores_inputs hk)
    obtain ⟨j,hj⟩ := hs z hz
    exact ⟨i,hi.trans ht,he (j:=0) (z:=z) (hj ▸ Run.ret s j)⟩
  · rintro ⟨t,ht,h⟩
    have hp : Trace remGate ∅ k {a,b} 0 {a,b} :=
      .start _ ((card_insert_le ..).trans (by simpa using hk))
    have hs : values (inputs k a b) ⊆ {a,b} := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      unfold inputs
      split <;> simp
    obtain ⟨P,hP,hz⟩ := record h (hp.drop hs)
    rw [zero_add] at hP
    exact ⟨t,ht,P,hP,hz⟩

theorem can_iff_run (hk : 2 ≤ k) :
    Can a b k n false ↔ ∃ i ≤ n, Run (inputs k a b) i (Nat.gcd a b) :=
  register_iff hk

end ShortGCD.Hierarchy
