module

public import ShortGCD.Space.Live

@[expose] public section

/-! # Indistinguishable inputs with different recursive answers

Parameter values correspond identically, and large values correspond
by index. To transport an operation we only require its two inputs
to be simultaneously accessible. This distinction is essential when
the operation would expose an exceptional table entry.
-/

namespace ShortGCD.Space
open Search Finset

variable {a b c e x y u v N B k d i j : ℕ} {P : Finset ℕ}

/-- Agreement for computations using at most `k` live values. -/
structure Agreement (B k a b c e : ℕ) where
  rel : ℕ → ℕ → Prop
  first : rel a c
  second : rel b e
  small : ∀ {x}, x ≤ B+1 → rel x x
  le : ∀ {x y u v}, rel x u → rel y v → (x ≤ y ↔ u ≤ v)
  rem : ∀ {P x y u v}, Live B k a b P → x ∈ P → y ∈ P →
    rel x u → rel y v → rel (x%y) (u%v)

namespace Agreement

def refl (B k a b : ℕ) : Agreement B k a b a b where
  rel := Eq
  first := rfl
  second := rfl
  small _ := rfl
  le := by rintro _ _ _ _ rfl rfl; rfl
  rem := by rintro _ _ _ _ _ _ _ _ rfl rfl; rfl

variable (R : Agreement B k a b c e)

lemma eq (h : R.rel x u) (h' : R.rel y v) : x = y ↔ u = v := by
  rw [le_antisymm_iff,le_antisymm_iff,R.le h h',R.le h' h]

lemma zero (h : R.rel x u) : x = 0 ↔ u = 0 := R.eq h (R.small (by omega))

lemma pos (h : R.rel x u) : 0 < x ↔ 0 < u := by
  rw [Nat.pos_iff_ne_zero,Nat.pos_iff_ne_zero,not_iff_not]
  exact R.zero h

def restrict {A : ℕ} (h : A ≤ B) : Agreement A k a b c e where
  rel := R.rel
  first := R.first
  second := R.second
  small := fun hx => R.small (by omega)
  le := R.le
  rem := fun hp => R.rem (hp.raise h)

end Agreement

namespace Table

variable (C : Table N B 0) (D : Table N B d)

/-- The correspondence between two tables. -/
inductive Link : ℕ → ℕ → Prop
  | low {x : ℕ} : x ≤ B+1 → Link x x
  | high {i : ℕ} : i ≤ N → Link (C.val i) (D.val i)

theorem ordered (h : Link C D x u) (h' : Link C D y v) : x ≤ y ↔ u ≤ v := by
  cases h with
  | low hx =>
    cases h' with
    | low => rfl
    | high hi => have := C.large hi; have := D.large hi; omega
  | @high i hi =>
    cases h' with
    | low => have := C.large hi; have := D.large hi; omega
    | @high j hj =>
      rcases lt_trichotomy i j with hl|rfl|hl
      · have := C.order hl hj
        have := D.order hl hj
        omega
      · simp
      have := C.order hl hi
      have := D.order hl hi
      omega

theorem common (hk : 0 < k)
    (hd : ∀ Q, Live B k (C.val 0) (C.val 1) Q → C.val d ∉ Q)
    (hp : Live B k (C.val 0) (C.val 1) P)
    (hx : x ∈ P) (hy : y ∈ P) (h : Link C D x u) (h' : Link C D y v) :
    Link C D (x%y) (u%v) := by
  cases h with
  | low hl =>
    cases h' with
    | low => exact .low ((Nat.mod_le ..).trans hl)
    | high hi =>
      rw [Nat.mod_eq_of_lt (hl.trans_lt (C.large hi)),Nat.mod_eq_of_lt (hl.trans_lt (D.large hi))]
      exact .low hl
  | @high i hi =>
    cases h' with
    | low hl =>
      rcases y.eq_zero_or_pos with rfl|hj
      · rw [Nat.mod_zero,Nat.mod_zero]
        exact .high hi
      rw [C.small hi hj hl,D.small hi hj hl]
      exact .low ((Nat.mod_lt _ hj).le.trans hl)
    | @high j hj =>
      rcases lt_trichotomy i j with hl|rfl|hl
      · rcases le_or_gt (node i j) N with hb|hb
        · have hne : node i j ≠ d := by
            intro he
            have hz : Live B k (C.val 0) (C.val 1) {C.val i % C.val j} :=
              hp.step (.mod hx hy) (singleton_subset_iff.mpr (mem_insert_self ..)) (by rw [card_singleton]; exact hk)
            rw [C.free hl hb,he] at hz
            exact hd _ hz (mem_singleton_self _)
          rw [C.free hl hb,D.strict hl hb hne]
          exact .high hb
        rw [C.drop hl hj hb,D.drop hl hj hb]
        exact .low (by omega)
      · rw [Nat.mod_self,Nat.mod_self]
        exact .low (by omega)
      rw [Nat.mod_eq_of_lt (C.order hl hi),Nat.mod_eq_of_lt (D.order hl hi)]
      exact .high hi

def matchTable (hn : 1 ≤ N) (hk : 0 < k)
    (hd : ∀ Q, Live B k (C.val 0) (C.val 1) Q → C.val d ∉ Q) :
    Agreement B k (C.val 0) (C.val 1) (D.val 0) (D.val 1) where
  rel := Link C D
  first := .high (Nat.zero_le _)
  second := .high hn
  small := Link.low
  le := ordered C D
  rem := common C D hk hd

end Table

/-- This predicate uses only guarded remainder and equality to zero. -/
def bit (a b : ℕ) : Bool := decide (a % separate a b = 0)

/-- A numerical separation that always just returns an input. -/
def pick (a b : ℕ) := if bit a b then a else b

lemma pick_inputs (a b : ℕ) : pick a b = a ∨ pick a b = b := by
  unfold pick
  split <;> simp

/-- Even an unbounded number of observations confined to `k` live
values cannot distinguish these two pairs by order or equality. -/
theorem twins (B : ℕ) (hk : 0 < k) :
    ∃ a b c e : ℕ, B+1 < b ∧ b < a ∧ B+1 < e ∧ e < c ∧
      Nat.Coprime a b ∧ Nat.Coprime c e ∧ Nonempty (Agreement B k a b c e) ∧
      bit a b = false ∧ bit c e = true := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨C⟩ := table (cap (2*(k+1)+1)) B 0
    obtain ⟨D⟩ := table (cap (2*(k+1)+1)) B (root (k+1) 0 1)
    have hn := cap_ge (2*(k+1)+1)
    have hb := bound (k+1)
    have hd : ∀ P, Live B (k+1) (C.val 0) (C.val 1) P → C.val (root (k+1) 0 1) ∉ P :=
      fun _ h hm => binary (k+1) (C.walk hn h).2 (empty_subset _) (C.mem.mpr ⟨hb,hm⟩)
    refine ⟨C.val 0,C.val 1,D.val 0,D.val 1,C.large hn,C.order Nat.zero_lt_one hn,
      D.large hn,D.order Nat.zero_lt_one hn,C.cop Nat.zero_lt_one hn,D.cop Nat.zero_lt_one hn,
      ⟨C.matchTable D hn hk hd⟩,?_,?_⟩
    · rw [bit,C.ordinary]
      apply decide_eq_false
      intro he
      have hl := root_large (k+1) 0 1
      have hc := C.cop (Nat.zero_lt_one.trans hl) hb
      exact (C.big hb).ne' (hc.symm.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero he))
    simp [bit,D.exception,Nat.mod_one]

end ShortGCD.Space
