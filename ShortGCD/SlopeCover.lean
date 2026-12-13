module

public import ShortGCD.SlopeRows

@[expose] public section

/-! # Local enumeration of all productive histories

At resolution H, each operand pair produces only a bounded number of
quotients among the histories under consideration. Enumerate stores,
rather than closing the union of their values under all pairs.
-/
namespace ShortGCD.Slope

open Finset
noncomputable section

variable {t s : ℝ} {x y : Row} {q r H i k : ℕ} {S : Finset Row}

def Cell (H i : ℕ) (t : ℝ) : Prop := (i:ℝ) ≤ H*t ∧ H*t < i+1

structure Allowed (H i : ℕ) (t : ℝ) (x y : Row) (q : ℕ) : Prop where
  cell : Cell H i t
  call : Call t x y q
  den : D y ≤ H * val t y
  num : D (out x y q) ≤ H * val t y

lemma Allowed.close (a : Allowed H i t x y q) (b : Allowed H i s x y r) : r ≤ q+4 := by
  have h : H * |t-s| ≤ (1:ℝ) := by
    rw [← abs_of_nonneg (show (0:ℝ) ≤ H by positivity), ← abs_mul,
      mul_sub, abs_le]
    constructor <;> linarith [a.cell.1,a.cell.2,b.cell.1,b.cell.2]
  have aux (z : Row) (L : ℝ) (hp : 0 < L) (hz : D z ≤ H * L) :
      |val t z - val s z| ≤ L := by
    rw [abs_change]
    calc D z * |t-s| ≤ H * L * |t-s| := by gcongr
         _ = H * |t-s| * L := by ring
         _ ≤ L := mul_le_of_le_one_left hp.le h
  have hy : val t y ≤ 2 * val s y := by
    linarith [(abs_le.mp (aux _ _ b.call.divisor b.den)).2]
  have hx : val s (out x y q) ≤ 4 * val s y := by
    linarith [(abs_le.mp (aux _ _ a.call.divisor a.num)).1,a.call.lt]
  have he : (r:ℝ) ≤ q+4 := by
    apply (mul_le_mul_iff_left₀ b.call.divisor).mp
    linarith [b.call.pos,val_out s x y q,val_out s x y r]
  exact_mod_cast he

lemma quotient_cover (H i : ℕ) (x y : Row) :
    ∃ Q : Finset ℕ, Q.card ≤ 5 ∧ ∀ t q, Allowed H i t x y q → q ∈ Q := by
  classical
  by_cases h : ∃ q, ∃ t, Allowed H i t x y q
  · let m := Nat.find h
    obtain ⟨s,hs⟩ := Nat.find_spec h
    exact ⟨Icc m (m+4),by rw [Nat.card_Icc]; omega,fun t q hq =>
      mem_Icc.mpr ⟨Nat.find_min' h ⟨t,hq⟩,hs.close hq⟩⟩
  · exact ⟨∅,by simp,fun t q hq => (h ⟨q,t,hq⟩).elim⟩

def choices (H i : ℕ) (x y : Row) := (quotient_cover H i x y).choose

def children (H i : ℕ) (S : Finset Row) :=
  insert S ((S ×ˢ S).biUnion fun p =>
    (choices H i p.1 p.2).image fun q => insert (out p.1 p.2 q) S)

def branching (k : ℕ) := 5*(k+2)^2+1

lemma children_card (H i : ℕ) (h : S.card ≤ k+2) :
    (children H i S).card ≤ branching k := by
  unfold children
  apply (card_insert_le _ _).trans
  refine (Nat.add_le_add_right (card_biUnion_le_card_mul _ _ 5 ?_) 1).trans ?_
  · intro p _
    exact card_image_le.trans (quotient_cover H i p.1 p.2).choose_spec.1
  · rw [card_product]
    unfold branching
    nlinarith [Nat.mul_self_le_mul_self h]

def tree (H i : ℕ) : ℕ → Finset (Finset Row)
  | 0 => {base}
  | n+1 => ((tree H i n).filter fun S => S.card ≤ n+2).biUnion (children H i)

lemma tree_card (H i n k : ℕ) (hn : n ≤ k+1) :
    (tree H i n).card ≤ branching k ^ n := by
  induction n with
  | zero => simp [tree]
  | succ n ih =>
    rw [tree,pow_succ]
    refine (card_biUnion_le_card_mul _ _ (branching k) ?_).trans
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (ih (by omega))))
    intro S hS
    have := (mem_filter.mp hS).2
    apply children_card
    omega

lemma grow_tree {n : ℕ} (hm : S ∈ tree H i n) (hS : S.card ≤ n+2)
    (hx : x ∈ S) (hy : y ∈ S) (h : Allowed H i t x y q) :
    insert (out x y q) S ∈ tree H i (n+1) := by
  rw [tree]
  refine mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨hm,hS⟩,mem_insert_of_mem ?_⟩
  refine mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,mem_image.mpr ⟨q,?_,rfl⟩⟩
  exact (quotient_cover H i x y).choose_spec.2 t q h

lemma Path.in_tree {n : ℕ} (h : Path t n S) (hk : n ≤ k) (hi : Cell H i t)
    (hc : Cap t H S) : S ∈ tree H i k := by
  induction k generalizing n S with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    cases h
    simp [tree]
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hk with hl|rfl
    · rw [tree]
      exact mem_biUnion.mpr ⟨S,mem_filter.mpr
        ⟨ih h (by omega) hc,h.size.trans (by omega)⟩,mem_insert_self _ _⟩
    cases h with
    | step hs hx hy c =>
      have hc' : Cap t H _ := fun z hz => hc z (mem_insert_of_mem hz)
      exact grow_tree (ih hs le_rfl hc') hs.size hx hy ⟨hi,c,hc' _ hy,
        (hc _ (mem_insert_self _ _)).trans (mul_le_mul_of_nonneg_left c.lt.le (Nat.cast_nonneg _))⟩

/-- One finite collection covers all possible last outputs in the cell. -/
def outputs (H i k : ℕ) : Finset Row :=
  ((tree H i (k+1)).filter fun S => S.card ≤ k+3).biUnion id

lemma outputs_card (H i k : ℕ) :
    (outputs H i k).card ≤ branching k ^ (k+1) * (k+3) := by
  unfold outputs
  refine (card_biUnion_le_card_mul _ _ (k+3) ?_).trans
    (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (tree_card H i _ k le_rfl)))
  exact fun _ h => (mem_filter.mp h).2

lemma mem_outputs {n : ℕ} (hs : Path t n S) (hn : n ≤ k) (hc : Cap t H S)
    (hx : x ∈ S) (hy : y ∈ S) (h : Allowed H i t x y q) :
    out x y q ∈ outputs H i k := by
  have hm := grow_tree (hs.in_tree hn h.cell hc) (hs.size.trans (show n+2 ≤ k+2 by omega)) hx hy h
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hm,(card_insert_le _ _).trans (by
    have := hs.size; omega)⟩,mem_insert_self _ _⟩

end
end ShortGCD.Slope
