module

public import ShortGCD.Hierarchy.Model

@[expose] public section

/-! # What can be live before the deadline?

A deviation requires a first genuine graph computation. Off the graph,
the index can increase by at most one per call. The chain has `r+1`
entries, so even its last entry cannot produce one before call `r+3`.
-/

namespace ShortGCD.Hierarchy

open Finset Search

namespace Model

variable {S P Q : Finset ℕ} {i j u v w d r B a b x y z t : ℕ} (M : Model S d r B)

def Safe (t x : ℕ) : Prop :=
  x = 0 ∨ (∃ i ∈ S, x = M.val i ∧ (t = 0 → i ≤ 1)) ∨
    ∃ u ≤ r, u+2 ≤ t ∧ x = M.E (slot S d+u)

def Valid (t : ℕ) (P : Finset ℕ) : Prop := ∀ ⦃x⦄, x ∈ P → M.Safe t x

def zone (P : Finset ℕ) := S.filter (fun i => M.val i ∈ P)

lemma zone_mem : i ∈ M.zone P ↔ i ∈ S ∧ M.val i ∈ P := mem_filter

lemma zone_size (P : Finset ℕ) : (M.zone P).card ≤ P.card := by
  have f : M.zone P ⊆ S := filter_subset _ _
  rw [← card_image_of_injOn (M.inj.mono f)]
  exact card_le_card (image_subset_iff.mpr fun i hi => (M.zone_mem.mp hi).2)

lemma zone_mono (h : P ⊆ Q) : M.zone P ⊆ M.zone Q := by
  intro i hi
  obtain ⟨he,hh⟩ := M.zone_mem.mp hi
  exact M.zone_mem.mpr ⟨he,h hh⟩

lemma zone_insert (hi : i ∈ S) : M.zone (insert (M.val i) P) = insert i (M.zone P) := by
  ext j
  simp only [zone_mem,mem_insert]
  constructor
  · rintro ⟨hj,he|hv⟩
    · exact Or.inl (M.inj hj hi he)
    exact Or.inr ⟨hj,hv⟩
  rintro (rfl|⟨hj,hv⟩)
  · exact ⟨hi,.inl rfl⟩
  exact ⟨hj,.inr hv⟩

lemma zone_image (hf : P ⊆ S) : M.zone (P.image M.val) = P := by
  ext i
  rw [zone_mem,mem_image]
  constructor
  · rintro ⟨hi,j,hj,he⟩
    rwa [← M.inj (hf hj) hi he]
  exact fun hi => ⟨hf hi,i,hi,rfl⟩

lemma zone_inputs : M.zone {M.E 0,M.E 1} = {0,1} := by
  have hh : ({0,1} : Finset ℕ) ⊆ S :=
    insert_subset M.rooted.left (singleton_subset_iff.mpr M.rooted.right)
  simpa using M.zone_image hh

lemma safe_tick (h : M.Safe t x) : M.Safe (t+1) x := by
  rcases h with h|⟨i,hi,he,_⟩|⟨u,hu,ht,he⟩
  · exact .inl h
  · exact .inr (.inl ⟨i,hi,he,by omega⟩)
  exact .inr (.inr ⟨u,hu,by omega,he⟩)

lemma safe_input (hx : x ∈ ({M.E 0,M.E 1} : Finset ℕ)) : M.Safe t x := by
  right; left
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨0,M.rooted.left,M.val_zero.symm,by omega⟩
  exact ⟨1,M.rooted.right,(mem_singleton.mp hx).trans M.val_one.symm,by omega⟩

lemma inputs (hf : P ⊆ ({0,1} : Finset ℕ)) :
    P.image M.val ⊆ {M.E 0,M.E 1} := by
  simpa using image_mono M.val hf

lemma normal (h : M.Safe t x) (hx : 1 < x) :
    (∃ i ∈ S, x = M.val i ∧ i ≠ d ∧ (t = 0 → i ≤ 1)) ∨
      ∃ u ≤ r, u+2 ≤ t ∧ x = M.E (slot S d+u) := by
  rcases h with h|⟨i,hi,he,ht⟩|h
  · omega
  · refine .inl ⟨i,hi,he,?_,ht⟩
    rintro rfl
    rw [M.val_goal] at he
    omega
  exact .inr h

lemma address (h : M.Safe t x) (hx : 1 < x) :
    ∃ i ≤ slot S d+r, x = M.E i := by
  rcases M.normal h hx with ⟨i,hi,rfl,ne,_⟩|⟨u,hu,_,he⟩
  · exact ⟨slot S i,by have := M.member hi ne; omega,M.val_label ne⟩
  exact ⟨_,by omega,he⟩

lemma before (hi : i ≤ slot S d+r) (hij : M.E j < M.E i) : i < j := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact h
  · exact (lt_irrefl _ hij).elim
  exact ((M.table.order (Nat.zero_le _) h hi).not_ge hij.le).elim

/-- Any new graph label has to be produced by its own incoming edge. -/
def Outcome (P : Finset ℕ) (t z : ℕ) : Prop :=
  M.Safe (t+1) z ∧ ∀ ⦃w⦄, w ∈ S → M.val w = z → w ∉ M.zone P →
    ∃ i ∈ M.zone P, ∃ j ∈ M.zone P, graphGate S i j w

lemma zero_out (P : Finset ℕ) (t : ℕ) : M.Outcome P t 0 :=
  ⟨.inl rfl,fun _ hw e => ((M.pos hw).ne' e).elim⟩

lemma chain_out (hu : u ≤ r) (ht : u+2 ≤ t+1) :
    M.Outcome P t (M.E (slot S d+u)) := by
  refine ⟨.inr (.inr ⟨u,hu,ht,rfl⟩),?_⟩
  intro w hw eq
  exact (M.away (by omega) (by omega) hw eq).elim

lemma both (hi : i ∈ M.zone P) (hj : j ∈ M.zone P) (he : i < j) (hne : j ≠ d)
    (ht : t = 0 → j ≤ 1) : M.Outcome P t (M.val i % M.val j) := by
  by_cases e : node i j ∈ S
  · have hg : graphGate S i j (node i j) := ⟨he,rfl,e⟩
    rw [(M.gate hg).2]
    refine ⟨.inr (.inl ⟨_,e,rfl,by omega⟩),?_⟩
    intro w hw eq _
    rw [M.inj hw e eq]
    exact ⟨_,hi,_,hj,hg⟩
  have hn : 0 < t := by
    by_contra! h
    have ht' := ht (by omega)
    exact e (by rw [show i = 0 by omega,show j = 1 by omega]; exact first_mem M.rooted M.proper)
  rw [M.stray (M.zone_mem.mp hi).1 (M.zone_mem.mp hj).1 he hne e]
  exact M.chain_out (u:=0) (Nat.zero_le _) (by omega)

lemma outcome (h : M.Valid t P) (hx : x ∈ P) (hy : y ∈ P)
    (ht : t+1 < r+3) (hp : 0 < y) : M.Outcome P t (x%y) := by
  rcases lt_trichotomy x y with he|rfl|he
  · rw [Nat.mod_eq_of_lt he]
    refine ⟨M.safe_tick (h hx),?_⟩
    intro w hw eq ne
    exact (ne (M.zone_mem.mpr ⟨hw,eq.symm ▸ hx⟩)).elim
  · rw [Nat.mod_self]
    exact M.zero_out _ _
  rcases (show 1 ≤ y from hp).eq_or_lt with eq|hb
  · subst y
    rw [Nat.mod_one]
    exact M.zero_out _ _
  rcases M.normal (h hy) hb with ⟨j,hj,rfl,hne,hj'⟩|⟨u,hu,hu',rfl⟩
  · rcases M.normal (h hx) (hb.trans he) with ⟨i,hi,rfl,_,_⟩|⟨u,hu,_,rfl⟩
    · have hi' : i < j := by
        rcases lt_trichotomy i j with e|rfl|e
        · exact e
        · exact (lt_irrefl _ he).elim
        exact ((M.order hj hi e).not_ge he.le).elim
      exact M.both (M.zone_mem.mpr ⟨hi,hx⟩) (M.zone_mem.mpr ⟨hj,hy⟩) hi' hne hj'
    rw [M.val_label hne] at he
    have hlt := M.before (by omega) he
    have := M.member hj hne
    omega
  obtain ⟨i,hi,rfl⟩ := M.address (h hx) (hb.trans he)
  rw [M.advance (by omega) (by omega) (M.before hi he)]
  exact M.chain_out (u:=u+1) (by omega) (by omega)

variable {F : Finset ℕ} {k : ℕ}

lemma project (h : Trace remGate (F.image M.val) k {M.E 0,M.E 1} t P)
    (hf : F ⊆ {0,1}) (ht : t < r+3) :
    M.Valid t P ∧ ∃ n ≤ t, Trace (graphGate S) F k {0,1} n (M.zone P) := by
  induction h with
  | start hk =>
    refine ⟨fun _ e => M.safe_input e,0,le_rfl,?_⟩
    have := (M.zone_size {M.E 0,M.E 1}).trans hk
    rw [M.zone_inputs] at this ⊢
    exact .start _ this
  | drop _ hs ih =>
    obtain ⟨hp,n,hn,e⟩ := ih ht
    exact ⟨fun _ h => hp (hs h),n,hn,e.drop (M.zone_mono hs)⟩
  | @read P Q t x h hx hs hk ih =>
    obtain ⟨hp,n,hn,e⟩ := ih ht
    refine ⟨?_,n,hn,?_⟩
    · intro u hu
      rcases mem_insert.mp (hs hu) with rfl|hu
      · exact M.safe_input (M.inputs hf hx)
      exact hp hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi' : i ∈ S :=
      (insert_subset M.rooted.left (singleton_subset_iff.mpr M.rooted.right)) (hf hi)
    refine e.read hi ?_ ((M.zone_size Q).trans hk)
    rw [← M.zone_insert hi']
    exact M.zone_mono hs
  | @step P Q t x y z h hx hy ho hs hk ih =>
    obtain ⟨hp,n,hn,e⟩ := ih (by omega)
    obtain ⟨hy',rfl⟩ := ho
    obtain ⟨hv,hw⟩ := M.outcome hp hx hy ht hy'
    constructor
    · intro u hu
      rcases mem_insert.mp (hs hu) with rfl|hu
      · exact hv
      exact M.safe_tick (hp hu)
    by_cases hh : M.zone Q ⊆ M.zone P
    · exact ⟨n,by omega,e.drop hh⟩
    obtain ⟨w,hw',ne⟩ := not_subset.mp hh
    obtain ⟨hwS,hwQ⟩ := M.zone_mem.mp hw'
    have eq : M.val w = x%y := (mem_insert.mp (hs hwQ)).resolve_right
      (fun hmem => ne (M.zone_mem.mpr ⟨hwS,hmem⟩))
    obtain ⟨i,hi,j,hj,he⟩ := hw hwS eq ne
    refine ⟨n+1,by omega,e.step hi hj he ?_ ((M.zone_size Q).trans hk)⟩
    rw [← M.zone_insert hwS,eq]
    exact M.zone_mono hs

lemma backward (h : Reach remGate {M.E 0,M.E 1} (F.image M.val) k t 1)
    (hf : F ⊆ {0,1}) (ht : t < r+3) : Reach (graphGate S) {0,1} F k t d := by
  obtain ⟨u,hu,Q,hq,he⟩ := h
  obtain ⟨_,n,hn,hp⟩ := M.project hq hf (hu.trans_lt ht)
  exact ⟨n,hn.trans hu,_,hp,M.zone_mem.mpr ⟨M.rooted.root,by rwa [M.val_goal]⟩⟩

end Model

/-- With reloads enabled either input may be reinstated in one free move.
Otherwise both inputs must be retained to be used later. -/
def reload (allow : Bool) (a b : ℕ) : Finset ℕ := if allow then {a,b} else ∅

lemma reload_sub (allow : Bool) (a b : ℕ) : reload allow a b ⊆ {a,b} := by
  cases allow <;> simp [reload]

/-- Feasibility of generating the gcd in `k` registers and at most `t` paid steps. -/
def Can (a b k t : ℕ) (allow : Bool) : Prop :=
  Reach remGate {a,b} (reload allow a b) k t (Nat.gcd a b)

variable {S : Finset ℕ} {d r B i j k t a b : ℕ} {allow : Bool}

lemma Can.lower (h : Can a b k t allow) : G a b ≤ t :=
  G_le (Reach.generates h (reload_sub ..))

lemma Can.expand (h : Can a b k t false) (hw : k ≤ i) (ht : t ≤ j) :
    Can a b i j allow := by
  obtain ⟨n,hn,P,hp,hd⟩ := h
  exact ⟨n,hn.trans ht,P,(hp.widen hw).free (by simp [reload]),hd⟩

theorem Model.equivalence (M : Model S d r B) (allow : Bool) (k : ℕ) (ht : t < r+3) :
    Can (M.E 0) (M.E 1) k t allow ↔
      Reach (graphGate S) {0,1} (reload allow 0 1) k t d := by
  have eq : (reload allow 0 1).image M.val = reload allow (M.E 0) (M.E 1) := by
    cases allow <;> simp [reload]
  rw [Can,M.cop.gcd_eq_one,← eq]
  exact ⟨fun h => M.backward h (reload_sub ..) ht,M.forward⟩

end ShortGCD.Hierarchy
