module

public import ShortGCD.Search.Free

@[expose] public section

/-! # Remainder tables closed even under arbitrarily long computations

Every reachable value above a chosen constant bound is a label.
Going beyond the finite table gives 1. All labels have the same
residue modulo every positive integer up to the bound, so no
program with those parameters can distinguish two different
tables by using a parameter as divisor.
-/

namespace ShortGCD.Space
open Search Finset

variable {N B d i j x y : ℕ}

/-- A finite free table with an optional exceptional code `d`.
Taking `d = 0` means there is no exception. -/
structure Table (N B d : ℕ) where
  val : ℕ → ℕ
  large : ∀ {i}, i ≤ N → B+1 < val i
  order : ∀ {i j}, i < j → j ≤ N → val j < val i
  cop : ∀ {i j}, i < j → j ≤ N → Nat.Coprime (val i) (val j)
  rem : ∀ {i j}, i < j → j ≤ N → val i % val j =
    if node i j ≤ N ∧ node i j ≠ d then val (node i j) else 1
  small : ∀ {i m}, i ≤ N → 0 < m → m ≤ B+1 → val i % m = 1 % m

/-- Put an extra modulus `(B+2)!` at the bottom and then hide it.
The residue modulo this modulus is 1 at every genuine label. -/
theorem table (N B d : ℕ) : Nonempty (Table N B d) := by
  let R (i j) := if node i j ≤ N ∧ node i j ≠ d then node i j else N+2
  have hr (i j) (_ : i < j) (hj : j ≤ N+1) : j < R i j := by
    unfold R
    split
    · exact node_gt_right ..
    · omega
  have aux (t) (ht : t ≤ N+1) :
      ∃ E, Diagram R B (N+1) t E ∧ E (N+1) = (B+2).factorial := by
    induction ht using Nat.decreasingInduction with
    | self =>
      refine ⟨fun _ => (B+2).factorial,?_,rfl⟩
      have := Nat.self_le_factorial (B+2)
      constructor <;> intros <;> omega
    | of_succ i hi ih =>
      obtain ⟨E,he,hE⟩ := ih
      obtain ⟨E',he',hE'⟩ := he.extend hr
      exact ⟨E',he',(hE' _ hi).trans hE⟩
  obtain ⟨E,he,hE⟩ := aux 0 (Nat.zero_le _)
  refine ⟨E,fun hi => he.large (Nat.zero_le _) (Nat.le_succ_of_le hi),
    fun hl hj => he.order (Nat.zero_le _) hl (Nat.le_succ_of_le hj),
    fun hl hj => he.cop (Nat.zero_le _) hl (Nat.le_succ_of_le hj),?_,?_⟩
  · intro i j hl hj
    rw [he.rem (Nat.zero_le _) hl (Nat.le_succ_of_le hj)]
    unfold R
    split_ifs <;> first | rfl | omega
  intro i m hi hm hb
  have hs := he.rem (Nat.zero_le _) (show i < N+1 by omega) le_rfl
  have hl : ¬node i (N+1) ≤ N := by have := node_gt_right i (N+1); omega
  have hv : E i ≡ 1 [MOD (B+2).factorial] := by
    have heq : E i % (B+2).factorial = 1 := by simpa [R,hl,hE] using hs
    have hpos : 1 < (B+2).factorial := by have := Nat.self_le_factorial (B+2); omega
    exact heq.trans (Nat.mod_eq_of_lt hpos).symm
  exact hv.of_dvd (Nat.dvd_factorial hm (by omega))

namespace Table

variable (C : Table N B d)

lemma pos (h : i ≤ N) : 0 < C.val i := (Nat.succ_pos B).trans (C.large h)

lemma big (h : i ≤ N) : 1 < C.val i := (Nat.le_add_left 1 B).trans_lt (C.large h)

lemma injective (hi : i ≤ N) (hj : j ≤ N) (e : C.val i = C.val j) : i = j := by
  rcases lt_trichotomy i j with hl|hl|hl
  · exact ((C.order hl hj).ne e.symm).elim
  · exact hl
  exact ((C.order hl hi).ne e).elim

lemma strict (hl : i < j) (he : node i j ≤ N) (hne : node i j ≠ d) :
    C.val i % C.val j = C.val (node i j) := by
  rw [C.rem hl ((node_gt_right ..).le.trans he),ite_eq_left ⟨he,hne⟩]

lemma free (D : Table N B 0) (hl : i < j) (he : node i j ≤ N) :
    D.val i % D.val j = D.val (node i j) :=
  D.strict hl he (by have := node_gt_one i j; omega)

lemma drop (hl : i < j) (hj : j ≤ N) (he : N < node i j) :
    C.val i % C.val j = 1 := by
  rw [C.rem hl hj,ite_eq_right (fun h => he.not_ge h.1)]

end Table

end ShortGCD.Space
