module

public import ShortGCD.Packed.Storage
public import ShortGCD.Packed.Reciprocal

@[expose] public section

/-! # Bounded arithmetic circuits with a selectable list

The two additional instructions are realized below from the stored
entries and the two reciprocal probes. Every gate has fan-in at most
two. The cost estimates do not depend on the size of the menu.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item FixedRegister.Pulses.Clock

inductive Rule (M : Device) (L : Menu) : Item → Item → Item → Prop
  | ordinary {x y z : Item} (h : M.Op x y z) : Rule M L x y z
  | select {a : ℕ} (h : a ∈ L.items) : Rule M L (word 1) (word 1) (word a)
  | invert {y : ℝ} {q : ℕ} (h : Reciprocal M.B y q) : Rule M L (word y) (word y) (word q)

inductive Circuit (M : Device) (L : Menu) (S : Finset Item) : ℕ → Item → Prop
  | input {d : ℕ} {x : Item} (h : M.Has S x) : Circuit M L S d x
  | gate {d : ℕ} {x y z : Item} (hx : Circuit M L S d x) (hy : Circuit M L S d y)
      (rule : Rule M L x y z) (hz : M.Fits z) : Circuit M L S (d+1) z

variable {M : Device} {A : Archive} {L : Menu} {S T U : Finset Item}
    {n m d e a : ℕ} {x y z : Item}

namespace Circuit

theorem mem (h : z ∈ S) : Circuit M L S d z := .input (.inl h)
theorem const (h : a ∈ M.consts) : Circuit M L S d (word a) := .input (.inr ⟨a,h,rfl⟩)
theorem ordinary (h : M.Reach S d z) : Circuit M L S d z := by
  induction h with
  | base h => exact .input h
  | gate _ _ op hz ih ik => exact .gate ih ik (.ordinary op) hz

theorem depth (h : Circuit M L S d z) (hle : d ≤ e) : Circuit M L S e z := by
  induction h generalizing e with
  | input hz => exact .input hz
  | gate _ _ op hz ih ik =>
    cases e with
    | zero => omega
    | succ e => exact .gate (ih (by omega)) (ik (by omega)) op hz

theorem mono (h : Circuit M L S d z) (hs : S ⊆ T) : Circuit M L T d z := by
  induction h with
  | input hz => exact .input (hz.mono hs)
  | gate _ _ op hz ih ik => exact .gate ih ik op hz

theorem subst (h : Circuit M L T e z) (ht : ∀ y ∈ T, Circuit M L S d y) :
    Circuit M L S (d+e) z := by
  induction h with
  | @input e z hz =>
    rcases hz with hz|hz
    · exact (ht z hz).depth (by omega)
    · exact .input (.inr hz)
  | gate _ _ op hz ih ik => exact .gate ih ik op hz

theorem zero (h : Circuit M L S 0 z) : M.Has S z := by cases h; assumption

theorem fits (h : Circuit M L S d z) (hc : Config M A) (hs : M.Valid S) : M.Fits z := by
  cases h with
  | input hz => exact (Device.Reach.base (d:=0) hz).fits hs hc.consts
  | gate _ _ _ hz => exact hz

theorem split (h : Circuit M L S (d+1) z) :
    ∃ U : Finset Item, #U ≤ 2 ∧ (∀ u ∈ U, Circuit M L S d u) ∧ Circuit M L U 1 z := by
  cases h with
  | input hz => exact ⟨{z},by simp,by simpa using (Circuit.input (d:=d) hz),.mem (by simp)⟩
  | @gate _ x y _ hx hy op hz =>
    refine ⟨{x,y},by simpa using card_insert_le x ({y} : Finset Item),?_,
      .gate (.mem (by simp)) (.mem (by simp)) op hz⟩
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl <;> assumption

end Circuit

namespace Equipped

theorem signal (H : Equipped M A L (n+1)) (hs : M.Valid S) (h : Circuit M L S 1 z) :
    Route (snapshot M A L (n+1) S) 81 (wire M (index n) z) := by
  let T := S ∪ timing (n+1)
  have hv : M.Valid T := by
    intro u hu
    exact (mem_union.mp hu).elim (hs _) (timing_valid H.clock _)
  have hj := H.cfg.jump (i:=index n) (U:=T) (V:=∅)
  have hh : memory M A (index n+64) T ⊆ snapshot M A L (n+1) S := by
    rw [snapshot,index_succ]
    exact subset_union_left
  have hn (z : Item) (f : M.Reach S 1 z) :
      Route (snapshot M A L (n+1) S) 81 (wire M (index n) z) := by
    have h₁ := hj.tick hv H.cfg.consts (fun _ h => wired h) (f.mono subset_union_left)
    exact ((Route.gather fun u hu => Route.get (h₁ u hu)).start hh).cost
      ((Nat.mul_le_mul_right 38 (code_size _)).trans (by decide))
  cases h with
  | input hx => exact hn _ (.base hx)
  | gate hx hy op hz =>
    cases op with
    | ordinary h => exact hn _ (.gate (.base hx.zero) (.base hy.zero) h hz)
    | select h => exact H.fetch h
    | invert h =>
      have hp := prepare_reciprocal hj.source.toFrame h (wired (hx.zero.mono subset_union_left))
      have h₁ := hj.send hp hz
      exact ((Route.gather fun u hu => Route.get (h₁ u hu)).start hh).cost
        ((Nat.mul_le_mul_right 38 (code_size _)).trans (by decide))

theorem timing_step (H : Equipped M A L (n+1)) (S : Finset Item) :
    Route (snapshot M A L (n+1) S) 162 ((timing n).biUnion (wire M (index n))) := by
  let T := S ∪ timing (n+1)
  have hj := H.cfg.jump (i:=index n) (U:=T) (V:=∅)
  have hh : memory M A (index n+64) T ⊆ snapshot M A L (n+1) S := by
    rw [snapshot,index_succ]
    exact subset_union_left
  have h₁ := prepare_timing (H.cfg.equipped (U:=T) (i:=index (n+1))).toFrame H.clock
    (fun _ h => wired (.inl (mem_union_right _ h)))
  rw [index_succ] at h₁
  have h₂ := timing_valid (H.short (Nat.le_succ n)).clock
  refine (Route.collect (n:=81) ?_).cost (Nat.mul_le_mul_right _ (timing_size n))
  intro x hx
  have h₃ := hj.send (h₁ x hx) (h₂ x hx)
  exact ((Route.gather fun u hu => Route.get (h₃ u hu)).start hh).cost
    ((Nat.mul_le_mul_right 38 (code_size _)).trans (by decide))

def overhead := cost (2^80) 0 + 243

theorem layer (H : Equipped M A L (n+1)) (hs : M.Valid S)
    (h : ∀ z ∈ T, Circuit M L S 1 z) :
    Route (snapshot M A L (n+1) S) (overhead*(#T+1)) (snapshot M A L n T) := by
  have hb : Route (snapshot M A L (n+1) S) (cost (2^80) 0) (shelf M A (index n)) := by
    have h₁ := H.cfg.layer H.size (U:=∅) (V:=∅) (w:=0) (by simp) (by simp)
      (index_pos n) (by simp [Device.Valid]) (by simp)
    rw [snapshot,index_succ]
    exact ((route h₁).start ((memory_mono (by simp)).trans subset_union_left)).finish subset_union_left
  have hh := Route.collect (f:=wire M (index n)) (fun z hz => H.signal hs (h z hz))
  have ht := H.timing_step S
  conv_rhs => rw [snapshot,memory,union_biUnion]
  refine ((hb.pair (hh.pair ht)).retain subset_union_right).cost ?_
  unfold overhead
  nlinarith

end Equipped

/-- Depth d and t outputs cost at most a constant times (t+1)3^d.
We will only apply this estimate at bounded depths. -/
theorem bulk (H : Equipped M A L (n+d)) (hs : M.Valid S)
    (h : ∀ z ∈ T, Circuit M L S d z) :
    Route (snapshot M A L (n+d) S) (Equipped.overhead * (3^d*(#T+1)))
      (snapshot M A L n T) := by
  induction d generalizing n T with
  | zero =>
    apply (Route.drop _).cost (Nat.zero_le _)
    apply union_subset_union _ (Subset.refl _)
    apply memory_mono
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact (h _ hz).zero.mono subset_union_left
    · exact .inl (mem_union_right _ hz)
  | succ d ih =>
    choose! F hf hf' hf'' using (fun z (hz : z ∈ T) => (h z hz).split)
    let U := T.biUnion F
    have hu : #U ≤ #T*2 := bi_card le_rfl hf
    have h₁ (u : Item) (hu : u ∈ U) : Circuit M L S d u := by
      obtain ⟨z,hz,he⟩ := mem_biUnion.mp hu
      exact hf' z hz u he
    have h₂ : M.Valid U := fun u hu => (h₁ u hu).fits H.cfg hs
    have h₃ : ∀ z ∈ T, Circuit M L U 1 z :=
      fun z hz => (hf'' z hz).mono (fun _ h' => mem_biUnion.mpr ⟨z,hz,h'⟩)
    have ht := (H.short (by omega : n+1 ≤ n+d.succ)).layer h₂ h₃
    rw [show n+d.succ = n+1+d by omega] at H ⊢
    refine ((ih H h₁).trans ht).cost ?_
    rw [← mul_add,pow_succ]
    apply Nat.mul_le_mul_left
    have hp : 0 < 3^d := by positivity
    nlinarith

end ShortGCD.Packed
