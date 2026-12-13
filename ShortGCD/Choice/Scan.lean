module

public import ShortGCD.Choice.Schedule

@[expose] public section

/-! # Exactly which sets of marks permit deterministic search?

For each expression `u v* w` keep the current value `v^n w` and its
probe `u v^n w`. All expressions advance once per pass. This realizes
the converse to the covering theorem by a deterministic program
without a stack, even on inputs away from the root.
-/

namespace ShortGCD.Choice

variable {α ι : Type} {S : Set Word}

def Allowed (S : Set Word) : Point → Prop
  | .pin _ => True
  | .node w _ _ => w ∈ S

def Simple (p : Program α ι) : Prop :=
  ∀ a v c t h, p a v ≠ .call c t h

def Solves [DecidableEq ι] (S : Set Word) (p : Program α ι) (a : α) (i : ι)
    (aux : ι → Bool) : Prop :=
  ∀ x, Allowed S x → ∀ b, (∃ s, Run (deterministic p) a (initial i aux x) b s) ↔ b = colour x

def Searchable (S : Set Word) (stack : Bool) : Prop :=
  ∃ (α ι : Type) (_ : Finite α) (_ : Fintype ι) (_ : DecidableEq ι),
    ∃ (p : Program α ι) (a : α) (i : ι) (aux : ι → Bool),
      (stack = true ∨ Simple p) ∧ Solves S p a i aux

theorem Searchable.necessary {stack : Bool} (h : Searchable S stack) : Covered S := by
  obtain ⟨α,ι,_,_,_,p,a,i,aux,_,he⟩ := h
  apply (cover p a i aux).mono
  intro w hw b
  exact (he (.node w b []) hw b).mpr rfl

namespace Scan

open Schedule

abbrev Index (P : Finset Pattern) := Option (P × Bool)

variable {P : Finset Pattern}

def values (n : ℕ) : Store (Index P)
  | none => []
  | some (p,false) => p.val.base n
  | some (p,true) => p.val.word n

def increment : Store (Index P)
  | none => []
  | some (p,false) => p.val.middle
  | some (p,true) => p.val.left ++ p.val.middle

def prev : Index P → Index P
  | none => none
  | some (p,_) => some (p,false)

lemma next (n : ℕ) : (fun i : Index P => increment i ++ values n (prev i)) = values (n+1) := by
  funext i
  rcases i with _|⟨p,_|_⟩
  · rfl
  · exact (p.val.next n).symm
  simp [prev,increment,values,Pattern.word,Pattern.next]

def boot (P : Finset Pattern) (x : Point) : Index P → Point :=
  initial none (fun _ => false) x

lemma setup (P : Finset Pattern) :
    ∃ A : Code (Index P),
      (∀ c, apply A (boot P (.pin c)) = fun _ => .pin c) ∧
      ∀ w b s, apply A (boot P (.node w b s)) = nodes w b (values 0) := by
  obtain ⟨l,hc,hl⟩ := prepend (values (P := P) 0)
  let t : Index P → Op (Index P) := fun _ => .root none
  have h (x : Point) : update t (boot P x) = fun _ => reset x := by
    funext i
    simp [t,boot,initial,update,Op.eval]
  refine ⟨t::l,fun c => ?_,fun w b s => ?_⟩
  · rw [apply,h]
    exact hc c
  rw [apply,h]
  change apply l (nodes w b (fun _ => [])) = _
  rw [hl]
  simp

lemma pass (P : Finset Pattern) :
    ∃ B : Code (Index P), ∀ w b n,
      apply B (nodes w b (values n)) = nodes w b (values (n+1)) := by
  obtain ⟨l,_,hl⟩ := prepend (increment (P := P))
  refine ⟨(fun i => .copy (prev i))::l,fun w b n => ?_⟩
  change apply l (nodes w b (fun i => values n (prev i))) = _
  rw [hl,next]

def check {ι : Type} [Fintype ι] (v : ι → View) : Option Bool :=
  if ∃ i, v i = .inr (some true) then some true
  else if ∃ i, v i ≠ .inr none then some false else none

lemma safe [Fintype ι] (r : Store ι) (w : Word) (b : Bool) :
    check (fun i => view (nodes w b r i)) = none ∨
      check (fun i => view (nodes w b r i)) = some b := by
  have h (i : ι) : view (nodes w b r i) = Sum.inr (some b) ∨
      view (nodes w b r i) = .inr none := by
    simp [view,nodes,mark]
    exact em _
  unfold check
  split
  next he =>
    obtain ⟨i,hi⟩ := he
    have := h i
    simp_all
  next he =>
    split
    next hn =>
      obtain ⟨i,hi⟩ := hn
      have hp := (h i).resolve_right hi
      cases b
      · simp
      exact (he ⟨i,hp⟩).elim
    exact .inl rfl

lemma hit [Fintype ι] (r : Store ι) (w : Word) (b : Bool) (i : ι) (h : r i = w) :
    check (fun j => view (nodes w b r j)) = some b := by
  apply (safe r w b).resolve_left
  have he : ∃ j, view (nodes w b r j) ≠ Sum.inr none :=
    ⟨i,by simp [view,nodes,mark,h]⟩
  rw [check,ite_eq_left he]
  split <;> simp

theorem sufficient (h : Covered S) (stack : Bool) : Searchable S stack := by
  obtain ⟨P,hp⟩ := h
  obtain ⟨A,hc,ha⟩ := setup P
  obtain ⟨B,hb⟩ := pass P
  let p := program A B check
  refine ⟨Label A B,Index P,inferInstance,inferInstance,inferInstance,p,Schedule.start A B,
    none,fun _ => false,.inr (no_call A B check),?_⟩
  intro x hx b
  have ht : ∃ s, Run (deterministic p) (Schedule.start A B) (boot P x) (colour x) s := by
    cases x with
    | pin c =>
      refine ⟨fun _ => .pin c,execute A (.inl (List.suffix_refl _)) ?_⟩
      rw [hc]
      apply stop
      have : Nonempty (Index P) := ⟨none⟩
      simp [check,view,colour]
    | node w d v =>
      obtain ⟨z,hz,n,hn⟩ := hp w hx
      refine reaches (check := check) (fun j => nodes w d (values j)) (ha w d v)
        (hb w d) (fun j => safe (values j) w d) ⟨n,?_⟩
      exact hit (values n) w d (some (⟨z,hz⟩,true)) hn
  obtain ⟨s,hs⟩ := ht
  constructor
  · rintro ⟨_,hu⟩
    exact (hu.unique hs).1
  rintro rfl
  exact ⟨s,hs⟩

end Scan

/-- The same characterization holds with or without a recursive stack.
Only containment in the finite union is required. -/
theorem classification (S : Set Word) (stack : Bool) : Searchable S stack ↔ Covered S :=
  ⟨Searchable.necessary,fun h => Scan.sufficient h stack⟩

end ShortGCD.Choice
