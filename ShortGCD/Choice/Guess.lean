module

public import ShortGCD.Choice.Structure

@[expose] public section

/-! # One register and two choices suffice

At a distinguished point return false. Otherwise go to the root,
then guess a child until the marked vertex is reached. Only the
correct colour can be returned.
-/

namespace ShortGCD.Choice.Guess

def choose (a : Bool) (r : Unit → View) (guess : Bool) : Line Bool Unit :=
  match r () with
  | .inl _ => .halt false
  | .inr m =>
    if a then
      match m with
      | some b => .halt b
      | none => .jump true (fun _ => .down guess ())
    else .jump true (fun _ => .root ())

def rules : Rules Bool Unit := fun a r => Set.range (choose a r)

/-- No stack operation occurs. Each choice is a halt or one elementary
assignment to the single register. -/
theorem primitive (a : Bool) (v : Unit → View) (i : Bool) :
    (∃ b, choose a v i = .halt b) ∨
      choose a v i = .jump true (fun _ => .root ()) ∨
      choose a v i = .jump true (fun _ => .down i ()) := by
  unfold choose
  split
  · exact .inl ⟨_,rfl⟩
  split
  · split
    · exact .inl ⟨_,rfl⟩
    exact .inr (.inr rfl)
  exact .inr (.inl rfl)

def Preserves (r : Unit → Point) : Line Bool Unit → Prop
  | .halt b => b = colour (r ())
  | .jump _ t => colour (update t r ()) = colour (r ())
  | .call .. => False

lemma invariant {a : Bool} {r : Unit → Point} {l : Line Bool Unit}
    (h : l ∈ lookup rules a r) : Preserves r l := by
  obtain ⟨i,rfl⟩ := h
  unfold choose
  cases he : r () with
  | pin b => simp [he,view,Preserves,colour]
  | node w b v =>
    cases a <;> by_cases hl : v = w <;>
      simp [he,view,mark,hl,Preserves,colour,update,Op.eval,reset,child]

theorem sound {a : Bool} {r s : Unit → Point} {b : Bool} (h : Run rules a r b s) :
    b = colour (r ()) := by
  induction h with
  | halt h => exact invariant h
  | jump h _ ih => exact ih.trans (invariant h)
  | call h => exact (show False from invariant h).elim

abbrev one (x : Point) : Unit → Point := fun _ => x

lemma find (b : Bool) (v u : Word) :
    ∃ s, Run rules true (one (.node (v++u) b u)) b s := by
  induction v using List.reverseRecOn generalizing u with
  | nil =>
    refine ⟨_,.halt ⟨false,?_⟩⟩
    simp [choose,view,mark]
  | append_singleton v i ih =>
    have h : u ≠ v ++ i::u := by
      intro he
      have := congrArg List.length he
      simp at this
      omega
    obtain ⟨s,hs⟩ := ih (i::u)
    refine ⟨s,.jump (a' := true) (t := fun _ => .down i ()) ⟨i,?_⟩ ?_⟩
    · simp [choose,view,mark,h]
    rw [List.append_assoc]
    exact hs

theorem total (x : Point) : ∃ s, Run rules false (one x) (colour x) s := by
  cases x with
  | pin b => exact ⟨_,.halt ⟨false,rfl⟩⟩
  | node w b v =>
    obtain ⟨s,hs⟩ := find b w []
    rw [List.append_nil] at hs
    exact ⟨s,.jump (a' := true) (t := fun _ => .root ()) ⟨false,rfl⟩ hs⟩

theorem computes : Computes rules false () (fun _ => false) colour := by
  intro x b
  have he : initial () (fun _ => false) x = one x := by
    funext i
    cases i
    simp [initial,one]
  rw [he]
  constructor
  · rintro ⟨s,hs⟩
    exact sound hs
  rintro rfl
  exact total x

end ShortGCD.Choice.Guess
