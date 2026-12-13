module

public import ShortGCD.Space.Clock

@[expose] public section

/-! # From actual registers to pebbles

Allow any control at all, and give the machine free access to both
inputs and any constants up to `B+1`. A successful computation only
has to respect the simultaneous bound on distinct stored values.
-/

namespace ShortGCD.Space
open Search Finset

variable {a b x y z i j N d k B : ℕ} {P Q : Finset ℕ}

/-- Values obtainable in one instruction. Remainder by zero may copy
the dividend. Both the partial and the guarded convention are covered. -/
inductive Source (B a b : ℕ) (P : Finset ℕ) : ℕ → Prop
  | first : Source B a b P a
  | second : Source B a b P b
  | small {x : ℕ} : x ≤ B+1 → Source B a b P x
  | mod {x y : ℕ} : x ∈ P → y ∈ P → Source B a b P (x%y)

/-- Live values after finitely many instructions, with no time bound. -/
inductive Live (B k a b : ℕ) : Finset ℕ → Prop
  | empty : Live B k a b ∅
  | step {P Q : Finset ℕ} {z : ℕ} : Live B k a b P → Source B a b P z →
    Q ⊆ insert z P → Q.card ≤ k → Live B k a b Q

namespace Live

theorem card (h : Live B k a b P) : P.card ≤ k := by
  cases h with
  | empty => simp
  | step _ _ _ h => exact h

lemma thin (h : Live B k a b P) (hs : Q ⊆ P) : Live B k a b Q :=
  h.step .first (hs.trans (subset_insert ..)) ((card_le_card hs).trans h.card)

lemma add (h : Live B k a b P) (he : Source B a b P z) (hk : P.card < k) :
    Live B k a b (insert z P) := h.step he (Subset.refl _) ((card_insert_le ..).trans hk)

lemma inputs (B a b : ℕ) (hk : 2 ≤ k) : Live B k a b {a,b} := by
  have h : Live B k a b {b} := Live.empty.add .second (by simpa using (by omega : 0 < k))
  exact h.add .first (by simp; omega)

lemma raise {A : ℕ} (hp : Live B k a b P) (h : B ≤ A) : Live A k a b P := by
  induction hp with
  | empty => exact .empty
  | step _ he hs hk ih =>
    refine ih.step ?_ hs hk
    cases he with
    | first => exact .first
    | second => exact .second
    | small => exact .small (by omega)
    | mod hx hy => exact .mod hx hy

end Live

namespace Table

variable (C : Table N B d)

/-- Codes of the large values in a store. -/
def codes (P : Finset ℕ) := (range (N+1)).filter fun i => C.val i ∈ P

lemma mem : i ∈ C.codes P ↔ i ≤ N ∧ C.val i ∈ P := by
  simp [codes]

lemma card : (C.codes P).card ≤ P.card := by
  refine card_le_card_of_injOn C.val (fun i hi => (C.mem.mp hi).2) ?_
  exact fun i hi j hj he => C.injective (C.mem.mp hi).1 (C.mem.mp hj).1 he

def Good (P : Finset ℕ) := ∀ x ∈ P, x ≤ B+1 ∨ ∃ i ≤ N, x = C.val i

/-- A large fresh remainder forces the exact two operand codes. -/
lemma new_mod (h : C.Good P) (hx : x ∈ P) (hy : y ∈ P) (hz : x%y ∉ P) (hb : B+1 < x%y) :
    ∃ i ∈ C.codes P, ∃ j ∈ C.codes P, node i j ≤ N ∧ x%y = C.val (node i j) := by
  have hp : 0 < y := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.mod_zero] at hz
    exact hz hx
  obtain ⟨i,hi,rfl⟩ := (h _ hx).resolve_left (hb.trans_le (Nat.mod_le ..)).not_ge
  obtain ⟨j,hj,rfl⟩ := (h _ hy).resolve_left (hb.trans (Nat.mod_lt _ hp)).not_ge
  have hl : i < j := by
    rcases lt_trichotomy i j with he|rfl|he
    · exact he
    · rw [Nat.mod_self] at hb
      omega
    rw [Nat.mod_eq_of_lt (C.order he hi)] at hz
    exact (hz hx).elim
  rw [C.rem hl hj] at hb ⊢
  split at hb
  next he =>
    exact ⟨i,C.mem.mpr ⟨hi,hx⟩,j,C.mem.mpr ⟨hj,hy⟩,he.1,ite_eq_left he⟩
  omega

lemma source (hn : 1 ≤ N) (h : C.Good P) (he : Source B (C.val 0) (C.val 1) P z)
    (hz : z ∉ P) (hb : B+1 < z) :
    ∃ i ≤ N, z = C.val i ∧ (1 < i → ∃ a ∈ C.codes P, ∃ b ∈ C.codes P, i = node a b) := by
  cases he with
  | first => exact ⟨0,by omega,rfl,by omega⟩
  | second => exact ⟨1,hn,rfl,by omega⟩
  | small => omega
  | mod hx hy =>
    obtain ⟨i,hi,j,hj,hl,he⟩ := C.new_mod h hx hy hz hb
    exact ⟨_,hl,he,fun _ => ⟨_,hi,_,hj,rfl⟩⟩

lemma advance (hn : 1 ≤ N) (h : C.Good P) (he : Source B (C.val 0) (C.val 1) P z)
    (hs : Q ⊆ insert z P) : C.Good Q ∧ Move (C.codes P) (C.codes Q) := by
  have fresh {i} (hi : i ∈ C.codes Q) (hu : i ∉ C.codes P) :
      i ≤ N ∧ C.val i = z ∧ z ∉ P := by
    obtain ⟨hl,hx⟩ := C.mem.mp hi
    have hm : C.val i ∉ P := fun hx => hu (C.mem.mpr ⟨hl,hx⟩)
    have hz := (mem_insert.mp (hs hx)).resolve_right hm
    exact ⟨hl,hz,hz ▸ hm⟩
  constructor
  · intro x hx
    by_cases hp : x ∈ P
    · exact h _ hp
    have hq := (mem_insert.mp (hs hx)).resolve_right hp
    subst x
    rcases le_or_gt z (B+1) with hb|hb
    · exact .inl hb
    obtain ⟨i,hi,heq,_⟩ := C.source hn h he hp hb
    exact .inr ⟨i,hi,heq⟩
  constructor
  · intro i j hi hu hj hv
    obtain ⟨hl,he,_⟩ := fresh hi hu
    obtain ⟨hr,he',_⟩ := fresh hj hv
    exact C.injective hl hr (he.trans he'.symm)
  intro i hi hu hp
  obtain ⟨hl,heq,hf⟩ := fresh hi hu
  obtain ⟨j,hj,he',hs'⟩ := C.source hn h he hf (heq ▸ C.large hl)
  obtain rfl := C.injective hl hj (heq.trans he')
  exact hs' hp

theorem walk (hn : 1 ≤ N) (h : Live B k (C.val 0) (C.val 1) P) :
    C.Good P ∧ Walk k ∅ (C.codes P) := by
  induction h with
  | empty =>
    have he : C.codes ∅ = ∅ := by ext; simp [C.mem]
    exact ⟨by simp [Good],he.symm ▸ Walk.refl _ (by simp)⟩
  | step h he hs hk ih =>
    obtain ⟨hg,hm⟩ := C.advance hn ih.1 he hs
    exact ⟨hg,ih.2.trans (.step (C.card.trans h.card) hm (.refl _ (C.card.trans hk)))⟩

end Table


/-- Even with arbitrary tests, nondeterministic choices and an unbounded
number of instructions, there are positive coprime inputs, as large
as desired, on which the output can never be present. -/
theorem inaccessible (k B A : ℕ) :
    ∃ a b : ℕ, a > b ∧ A < b ∧ Nat.Coprime a b ∧
      ∀ P, Live B k a b P → separate a b ∉ P := by
  obtain ⟨C⟩ := table (cap (2*k+1)) (B+A) 0
  have hn := cap_ge (2*k+1)
  refine ⟨C.val 0,C.val 1,C.order Nat.zero_lt_one hn,
    by have := C.large hn; omega,C.cop Nat.zero_lt_one hn,?_⟩
  intro P hp
  have h := hp.raise (Nat.le_add_right B A)
  rw [C.ordinary k]
  intro he
  exact binary k (C.walk hn h).2 (empty_subset _) (C.mem.mpr ⟨bound k,he⟩)

end ShortGCD.Space
