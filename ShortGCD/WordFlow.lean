module

public import ShortGCD.FixedIteration

@[expose] public section

/-! # Bounded computation with two representations of real values

An unscaled displacement (`raw`) and a normalized real word (`word`)
behave differently. In particular multiplication requires one operand
to be an integer word. This file records exactly the operations to be
implemented on the two representations. It also turns calculations of
bounded depth into successive layers with an explicit bound on storage.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset

inductive Item
  | raw (z : ℝ)
  | word (u : ℝ)
  deriving DecidableEq

open Item

structure Device where
  B : ℕ
  Z : ℝ
  consts : Finset ℕ
  cap : ℕ
  table : ℕ → ℕ

namespace Device

variable {M : Device} {S T U : Finset Item} {x y z : Item} {d e w v n : ℕ}

/-- Valid sizes of the two kinds of signals. -/
def Fits (M : Device) : Item → Prop
  | raw z => |z| ≤ M.Z
  | word u => |u| ≤ (M.B:ℝ)^2

def Valid (M : Device) (S : Finset Item) : Prop := ∀ z ∈ S, M.Fits z

/-- Arguments are either ordinary live signals or one of the integer
parameters maintained throughout the stage. -/
def Has (M : Device) (S : Finset Item) (z : Item) : Prop :=
  z ∈ S ∨ ∃ u ∈ M.consts, z = word u

theorem Has.mono (h : M.Has S z) (hs : S ⊆ T) : M.Has T z := h.imp_left (fun hz => hs hz)

/-- The elementary operations for one time step. Unary operations use
the same signal twice. `Op` does not test whether a result fits. -/
inductive Op (M : Device) : Item → Item → Item → Prop
  | addR (x y : ℝ) : Op M (raw x) (raw y) (raw (x+y))
  | subR (x y : ℝ) : Op M (raw x) (raw y) (raw (x-y))
  | addW (x y : ℝ) : Op M (word x) (word y) (word (x+y))
  | subW (x y : ℝ) : Op M (word x) (word y) (word (x-y))
  | mulW (n : ℕ) (x : ℝ) : Op M (word n) (word x) (word (n*x))
  | mulR (n : ℕ) (x : ℝ) (h : 2*(M.B:ℝ)^16*|x| ≤ M.Z) :
      Op M (word n) (raw x) (raw (n*x))
  | timesB (x : ℝ) : Op M (raw x) (raw x) (raw (M.B*x))
  | extract (x : ℝ) (hx : 0 ≤ x) (a : ℕ) (ha : a = 1 ∨ a = M.B) :
      Op M (word x) (word x) (word (⌊x/a⌋₊:ℕ))
  | lookup (j : ℕ) (h : j < M.cap) : Op M (word j) (word j) (word (M.table j))

/-- A circuit of depth at most d for one output. -/
inductive Reach (M : Device) (S : Finset Item) : ℕ → Item → Prop
  | base {d : ℕ} {z : Item} (h : M.Has S z) : Reach M S d z
  | gate {d : ℕ} {x y z : Item} (hx : Reach M S d x) (hy : Reach M S d y)
      (op : M.Op x y z) (hz : M.Fits z) : Reach M S (d+1) z

theorem Reach.mem (h : z ∈ S) : M.Reach S d z := .base (.inl h)
theorem Reach.const (h : n ∈ M.consts) : M.Reach S d (word n) := .base (.inr ⟨n,h,rfl⟩)

theorem Reach.depth (h : M.Reach S d z) (hle : d ≤ e) : M.Reach S e z := by
  induction h generalizing e with
  | base hz => exact .base hz
  | gate _ _ op hz ih ik =>
    cases e with
    | zero => omega
    | succ e => exact .gate (ih (by omega)) (ik (by omega)) op hz

theorem Reach.mono (h : M.Reach S d z) (hst : S ⊆ T) : M.Reach T d z := by
  induction h with
  | base hz => exact .base (hz.mono hst)
  | gate _ _ op hz ih ik => exact .gate ih ik op hz

/-- Substitution of all the needed inputs by circuits. -/
theorem Reach.subst (h : M.Reach T e z) (ht : ∀ y ∈ T, M.Reach S d y) :
    M.Reach S (d+e) z := by
  induction h with
  | @base e z hz =>
    rcases hz with hz|hz
    · exact (ht z hz).depth (by omega)
    · exact .base (.inr hz)
  | gate _ _ op hz ih ik => exact .gate ih ik op hz

theorem Reach.zero (h : M.Reach S 0 z) : M.Has S z := by cases h; assumption

theorem Reach.one (h : M.Reach S 1 z) :
    M.Has S z ∨ ∃ x y, M.Has S x ∧ M.Has S y ∧ M.Op x y z ∧ M.Fits z := by
  cases h with
  | base hz => exact Or.inl hz
  | gate hx hy op hz => exact .inr ⟨_,_,hx.zero,hy.zero,op,hz⟩

theorem Reach.fits (h : M.Reach S d z) (hs : M.Valid S)
    (hc : ∀ n ∈ M.consts, M.Fits (word n)) : M.Fits z := by
  cases h with
  | base hz =>
    rcases hz with hz|⟨n,hn,rfl⟩
    · exact hs _ hz
    · exact hc _ hn
  | gate _ _ _ hz => exact hz

/-- A path of layers, at most w live items at a cut. The initial validity
hypothesis is deferred until physical implementation. -/
inductive Flow (M : Device) (w : ℕ) : Finset Item → ℕ → Finset Item → Prop
  | drop {S T : Finset Item} (hs : ∀ z ∈ T, M.Has S z) : Flow M w S 0 T
  | tick {S T : Finset Item} (hs : #S ≤ w) (ht : #T ≤ w) (h : ∀ z ∈ T, M.Reach S 1 z) : Flow M w S 1 T
  | trans {S T U : Finset Item} {d e : ℕ} (h : Flow M w S d T) (g : Flow M w T e U) : Flow M w S (d+e) U


theorem Flow.width (h : M.Flow w S d T) (hw : w ≤ v) : M.Flow v S d T := by
  induction h with
  | drop hs => exact .drop hs
  | tick hs ht h => exact .tick (hs.trans hw) (ht.trans hw) h
  | trans _ _ ih ik => exact ih.trans ik

theorem Flow.retain (h : M.Flow w S d T) (U : Finset Item) :
    M.Flow (w+#U) (S ∪ U) d (T ∪ U) := by
  induction h with
  | drop hs =>
    refine .drop ?_
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact (hs z hz).mono subset_union_left
    · exact .inl (mem_union_right _ hz)
  | tick hs ht h =>
    refine .tick ((card_union_le ..).trans (Nat.add_le_add_right hs _))
      ((card_union_le ..).trans (Nat.add_le_add_right ht _)) ?_
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact (h z hz).mono subset_union_left
    · exact .mem (mem_union_right _ hz)
  | trans _ _ ih ik => exact ih.trans ik

theorem Flow.start (h : M.Flow w T d U) (hs : T ⊆ S) : M.Flow w S d U := by
  simpa using (Flow.drop (S:=S) (fun z hz => .inl (hs hz))).trans h

theorem Flow.finish (h : M.Flow w S d T) (hu : U ⊆ T) : M.Flow w S d U := by
  simpa using h.trans (.drop (T:=U) (fun z hz => .inl (hu hz)))

theorem Flow.idle (n : ℕ) (hs : #S ≤ w) : M.Flow w S n S := by
  induction n with
  | zero => exact .drop (fun _ hz => .inl hz)
  | succ n ih => exact ih.trans (.tick hs hs (fun _ hz => .mem hz))

theorem Flow.pad (h : M.Flow w S d T) (ht : #T ≤ w) (hle : d ≤ e) :
    M.Flow w S e T := by
  simpa [Nat.add_sub_of_le hle] using h.trans (.idle (e-d) ht)

theorem Flow.valid (h : M.Flow w S d T) (hs : M.Valid S)
    (hc : ∀ n ∈ M.consts, M.Fits (word n)) : M.Valid T := by
  induction h with
  | drop hh => exact fun z hz => (Reach.base (d:=0) (hh z hz)).fits hs hc
  | tick _ _ h => exact fun z hz => (h z hz).fits hs hc
  | trans _ _ ih ik => exact ik (ih hs)

/-- A bounded-depth circuit has a layer of inputs at the preceding depth. -/
private theorem split (h : M.Reach S (d+1) z) :
    ∃ U : Finset Item, #U ≤ 2 ∧ (∀ u ∈ U, M.Reach S d u) ∧ M.Reach U 1 z := by
  cases h with
  | base hz => exact ⟨{z},by simp,by simpa using (Reach.base (d:=d) hz),.mem (by simp)⟩
  | @gate _ x y _ hx hy op hz =>
    refine ⟨{x,y},by simpa using card_insert_le x ({y} : Finset Item),?_,
      .gate (.mem (by simp)) (.mem (by simp)) op hz⟩
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl <;> assumption

/-- Fan-in two and a bound on the number of outputs give a storage bound
independent of the number of bits in the operands. -/
theorem bulk (ht : #T * 2^d ≤ w) (h : ∀ z ∈ T, M.Reach S d z) :
    M.Flow w S d T := by
  induction d generalizing T with
  | zero => exact .drop (fun z hz => (h z hz).zero)
  | succ d ih =>
    choose! F hf hf' hf'' using (fun z (hz : z ∈ T) => split (h z hz))
    let U := T.biUnion F
    have hu : #U ≤ #T * 2 := by
      apply le_trans card_biUnion_le
      simpa using sum_le_sum hf
    have hu' : #U * 2^d ≤ w :=
      (Nat.mul_le_mul_right _ hu).trans (by rwa [Nat.mul_assoc,← pow_succ'])
    have h₁ : ∀ u ∈ U, M.Reach S d u := by
      intro u huu
      obtain ⟨z,hz,he⟩ := mem_biUnion.mp huu
      exact hf' z hz u he
    refine (ih hu' h₁).trans (.tick ?_ ?_ ?_)
    · exact (Nat.le_mul_of_pos_right _ (by positivity)).trans hu'
    · exact (Nat.le_mul_of_pos_right _ (by positivity)).trans ht
    · intro z hz
      exact (hf'' z hz).mono (fun _ h' => mem_biUnion.mpr ⟨z,hz,h'⟩)


/-- Independent calculations can keep the original data and run one
after the other at a small increase in width. -/
theorem collect (hs : #S ≤ v) (ht : #T ≤ n)
    (h : ∀ z ∈ T, M.Flow w S d {z}) :
    M.Flow (w+v+n) S (#T*d) T := by
  induction T using Finset.induction_on generalizing n with
  | empty => simp only [card_empty,zero_mul]; exact .drop (by simp)
  | @insert z T hz ih =>
    rw [card_insert_of_notMem hz] at ht ⊢
    rw [Nat.add_mul,one_mul,Nat.add_comm (#T*d)]
    have hsmall := ih (n:=#T) le_rfl (fun a ha => h a (mem_insert_of_mem ha))
    have h₁ := (h z (mem_insert_self ..)).retain S
    have h₂ := hsmall.retain {z}
    refine ((h₁.width (v:=w+v+n) (by omega)).start (S:=S) (by simp)).trans
      (((h₂.width (by simp; omega)).start ?_).finish ?_)
    · rw [union_comm]
    · simp

theorem Flow.cost_eq (h : M.Flow w S d T) (he : d = e) : M.Flow w S e T := he ▸ h

variable {a b : ℝ} {u j : ℕ}

theorem Reach.addR (h : M.Reach S d (raw a)) (g : M.Reach S d (raw b))
    (hsize : |a+b| ≤ M.Z) : M.Reach S (d+1) (raw (a+b)) :=
  .gate h g (.addR ..) hsize

theorem Reach.subR (h : M.Reach S d (raw a)) (g : M.Reach S d (raw b))
    (hsize : |a-b| ≤ M.Z) : M.Reach S (d+1) (raw (a-b)) :=
  .gate h g (.subR ..) hsize

theorem Reach.addW (h : M.Reach S d (word a)) (g : M.Reach S d (word b))
    (hsize : |a+b| ≤ (M.B:ℝ)^2) : M.Reach S (d+1) (word (a+b)) :=
  .gate h g (.addW ..) hsize

theorem Reach.subW (h : M.Reach S d (word a)) (g : M.Reach S d (word b))
    (hsize : |a-b| ≤ (M.B:ℝ)^2) : M.Reach S (d+1) (word (a-b)) :=
  .gate h g (.subW ..) hsize

theorem Reach.mulW (h : M.Reach S d (word u)) (g : M.Reach S d (word b))
    (hsize : |(u:ℝ)*b| ≤ (M.B:ℝ)^2) : M.Reach S (d+1) (word (u*b)) :=
  .gate h g (.mulW ..) hsize

theorem Reach.mulR (h : M.Reach S d (word u)) (g : M.Reach S d (raw b))
    (hsmall : 2*(M.B:ℝ)^16*|b| ≤ M.Z) (hsize : |(u:ℝ)*b| ≤ M.Z) :
    M.Reach S (d+1) (raw (u*b)) :=
  .gate h g (.mulR _ _ hsmall) hsize

theorem Reach.timesB (h : M.Reach S d (raw a)) (hsize : |(M.B:ℝ)*a| ≤ M.Z) :
    M.Reach S (d+1) (raw (M.B*a)) :=
  .gate h h (.timesB _) hsize

theorem Reach.extract (h : M.Reach S d (word a)) (ha : 0 ≤ a) (hu : u = 1 ∨ u = M.B)
    (hsize : ⌊a/u⌋₊ ≤ M.B^2) : M.Reach S (d+1) (word ⌊a/u⌋₊) := by
  refine .gate h h (.extract _ ha _ hu) ?_
  simp only [Fits,Nat.abs_cast]
  exact_mod_cast hsize

theorem Reach.lookup (h : M.Reach S d (word j)) (hj : j < M.cap)
    (hsize : M.table j ≤ M.B^2) : M.Reach S (d+1) (word (M.table j)) := by
  refine .gate h h (.lookup _ hj) ?_
  simp only [Fits,Nat.abs_cast]
  exact_mod_cast hsize

theorem Reach.absW (h : M.Reach S d (word a)) (g : M.Reach S d (word b))
    (hsize : |a-b| ≤ (M.B:ℝ)^2) : M.Reach S (d+1) (word |a-b|) := by
  rcases le_total a b with hle | hle
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)]
    exact g.subW h (by rwa [abs_sub_comm])
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h.subW g hsize

theorem Reach.absR (h : M.Reach S d (raw a)) (g : M.Reach S d (raw b))
    (hsize : |a-b| ≤ M.Z) : M.Reach S (d+1) (raw |a-b|) := by
  rcases le_total a b with hle | hle
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)]
    exact g.subR h (by rwa [abs_sub_comm])
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact h.subR g hsize

end Device

end ShortGCD.FixedRegister.Pulses
