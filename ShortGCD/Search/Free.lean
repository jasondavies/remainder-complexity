module

public import ShortGCD.Search.Diagram
public import ShortGCD.Composition

@[expose] public section

/-! # Independent labels for all terms seen in a finite computation

Codes 0 and 1 denote the two inputs, in decreasing order of value.
A strict remainder has code `node i j`, larger than both operand
codes. Distinct operand pairs have distinct codes. Up to any
prescribed time horizon the only exception we allow is one code
`d` at which the answer is the gcd. Taking `d = 0` suppresses
the exception.
-/

namespace ShortGCD.Search

variable {i j n k l d T g : ℕ}

def node (i j : ℕ) := Nat.pair i j + 2

@[simp] theorem node_eq : node i j = node k l ↔ i = k ∧ j = l := by
  simp [node]

theorem node_gt_left (i j : ℕ) : i < node i j := by
  have := Nat.left_le_pair i j
  unfold node
  omega

theorem node_gt_right (i j : ℕ) : j < node i j := by
  have := Nat.right_le_pair i j
  unfold node
  omega

theorem node_gt_one (i j : ℕ) : 1 < node i j := by
  unfold node
  omega

theorem node_lt {i j k l : ℕ} (h : i < k) (h' : j < l) : node i j < node k l :=
  Nat.add_lt_add_right ((Nat.pair_lt_pair_left j h).trans (Nat.pair_lt_pair_right k h')) _

/-- Largest code needed through `n` calls. -/
def cap : ℕ → ℕ
  | 0 => 1
  | n+1 => node (cap n) (cap n)

theorem cap_mono : Monotone cap := by
  apply monotone_nat_of_le_succ
  intro i
  change cap i ≤ node (cap i) (cap i)
  exact (node_gt_right _ _).le

theorem cap_ge (n : ℕ) : 1 ≤ cap n := cap_mono (Nat.zero_le n)

theorem cap_node (hi : i ≤ cap n) (hj : j ≤ cap n) :
    node i j ≤ cap (n+1) := by
  change node i j ≤ node (cap n) (cap n)
  have h₁ : Nat.pair i j ≤ Nat.pair (cap n) j := by
    rcases hi.eq_or_lt with h|h
    · rw [h]
    · exact (Nat.pair_lt_pair_left _ h).le
  have h₂ : Nat.pair (cap n) j ≤ Nat.pair (cap n) (cap n) := by
    rcases hj.eq_or_lt with h|h
    · rw [h]
    · exact (Nat.pair_lt_pair_right _ h).le
  exact Nat.add_le_add_right (h₁.trans h₂) _

structure Chart (T d g : ℕ) where
  val : ℕ → ℕ
  pos : 0 < g
  large : ∀ {i}, i ≤ cap T → g < val i
  order : ∀ {i j}, i < j → j ≤ cap T → val j < val i
  rem : ∀ {i j}, i < j → node i j ≤ cap T →
    val i % val j = if node i j = d then g else val (node i j)
  gcd : Nat.gcd (val 0) (val 1) = g

theorem chart (T d B : ℕ) (hg : 0 < g) :
    ∃ C : Chart T d g, B < C.val 1 := by
  let R (i j) := if node i j = d then cap T + 1 else node i j
  have hr (i j) (_ : i < j) (hj : j ≤ cap T) : j < R i j := by
    unfold R
    split
    · omega
    · exact node_gt_right ..
  obtain ⟨E,h⟩ := realize B (cap T) R hr
  have hc := (h.cop (Nat.zero_le _) Nat.zero_lt_one (cap_ge T)).gcd_eq_one
  refine ⟨⟨fun i => g*E i,hg,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    have hp := h.large (Nat.zero_le _) hi
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < E i by omega) hg
  · exact fun hij hj => Nat.mul_lt_mul_of_pos_left (h.order (Nat.zero_le _) hij hj) hg
  · intro i j hij hj
    rw [Nat.mul_mod_mul_left,h.rem (Nat.zero_le _) hij ((node_gt_right ..).le.trans hj)]
    by_cases he : node i j = d
    · simp [R,he]
    · simp [R,he,hj]
  · rw [Nat.gcd_mul_left,hc,mul_one]
  · exact lt_of_lt_of_le (lt_trans (by omega) (h.large (Nat.zero_le _) (cap_ge T)))
      (Nat.le_mul_of_pos_left _ hg)

namespace Chart

variable (C : Chart T d g)

lemma input_lt : C.val 1 < C.val 0 := C.order (by decide) (cap_ge _)

lemma positive (hi : i ≤ cap T) : 0 < C.val i := C.pos.trans (C.large hi)

lemma input_pos : 0 < C.val 1 := C.positive (cap_ge _)

lemma injective (hi : i ≤ cap T) (hj : j ≤ cap T) (e : C.val i = C.val j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((C.order h hj).ne e.symm).elim
  · exact h
  · exact ((C.order h hi).ne e).elim

/-- Values before an exceptional call. -/
def Holds (S : Finset ℕ) (x : ℕ) : Prop :=
  x = 0 ∨ ∃ i ∈ S, x = C.val i

end Chart

open Finset
variable {S U : Finset ℕ}

/-- A collection of codes closed under both operands. -/
structure Closed (S : Finset ℕ) : Prop where
  left : 0 ∈ S
  right : 1 ∈ S
  parents : ∀ {i}, i ∈ S → 1 < i → ∃ j ∈ S, ∃ k ∈ S, j < k ∧ i = node j k

lemma Closed.start : Closed {0,1} := by
  refine ⟨by simp,by simp,?_⟩
  intro i hi hi'
  simp at hi
  omega

lemma Closed.push (h : Closed S) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) :
    Closed (insert (node i j) S) := by
  have hs : S ⊆ insert (node i j) S := subset_insert ..
  refine ⟨hs h.left,hs h.right,fun hz hp => ?_⟩
  rcases mem_insert.mp hz with rfl|hz
  · exact ⟨i,hs hi,j,hs hj,hij,rfl⟩
  obtain ⟨i',a,j',b,c,e⟩ := h.parents hz hp
  exact ⟨i',hs a,j',hs b,c,e⟩

lemma Closed.split (h : Closed S) (e : node i j ∈ S) : i ∈ S ∧ j ∈ S ∧ i < j := by
  obtain ⟨i',hi,j',hj,hij,he⟩ := h.parents e (node_gt_one ..)
  obtain ⟨rfl,rfl⟩ := node_eq.mp he
  exact ⟨hi,hj,hij⟩

/-- Record all strict calls made so far, including the inputs. -/
structure History (n : ℕ) (S : Finset ℕ) : Prop extends Closed S where
  bound : ∀ {i}, i ∈ S → i ≤ cap n
  card : S.card ≤ n + 2

theorem History.start : History 0 {0,1} := by
  refine ⟨Closed.start,?_,by simp⟩
  intro i hi
  simp [cap] at hi ⊢
  omega

theorem History.mono (h : History n S) (hl : n ≤ k) : History k S :=
  ⟨h.toClosed,fun e => (h.bound e).trans (cap_mono hl),h.card.trans (Nat.add_le_add_right hl _)⟩

theorem History.push (h : History n S) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) :
    History (n+1) (insert (node i j) S) := by
  refine ⟨h.toClosed.push hi hj hij,?_,?_⟩
  · intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact cap_node (h.bound hi) (h.bound hj)
    exact (h.mono (Nat.le_succ _)).bound hk
  · have := h.card
    have := card_insert_le (node i j) S
    omega

end ShortGCD.Search
