module

public import ShortGCD.Deterministic.Process
public import Mathlib.Data.Finset.Union

@[expose] public section

/-! # Computing several observables of the same input

The semantic input may include information hidden from the program.
An interface specifies which of its observables are available. A
fixed finite family of computations can be combined with only a
constant factor in time. Loop indices in proofs need no registers
when the corresponding stopping tests are observable.
-/

noncomputable section

namespace ShortGCD.Deterministic

open scoped Classical

variable {X Y Z : Type} {A B C E : Encoding X} {F : Encoding Y}
  {t u : X → ℕ} {q : Y → X}

/-- A change of representation, with a time bound on each input. -/
def Computed (A : Encoding X) (t : X → ℕ) (B : Encoding X) : Prop :=
  Implements A B (fun x n y => t x ≤ n ∧ x = y)

theorem Maps.computed (h : Maps A B _root_.id) (t : X → ℕ) : Computed A t B :=
  h.implements (fun _ _ _ e => e.2)

theorem Maps.calculates (h : Maps F A q) (t : Y → ℕ) : Computed F t (A.pull q) :=
  Maps.computed (A:=F) (B:=A.pull q) h t

theorem Computed.run (h : Computed A t B) :
    ∃ (m : Routine A.shape B.shape) (K : ℕ), 0 < K ∧
      ∀ x, m.Runs (A.store x) (K*t x) (B.store x) := by
  obtain ⟨m,K,hK,hm⟩ := h
  exact ⟨m,K,hK,fun x => hm ⟨le_rfl,rfl⟩⟩

theorem Computed.of_run (m : Routine A.shape B.shape) (K : ℕ) (hK : 0 < K)
    (h : ∀ x, m.Runs (A.store x) (K*t x) (B.store x)) : Computed A t B := by
  refine ⟨m,K,hK,?_⟩
  rintro x n _ ⟨hl,rfl⟩
  exact (h x).mono (Nat.mul_le_mul_left _ hl)

theorem Computed.mono (h : Computed A t B) (hl : ∀ x, t x ≤ u x) : Computed A u B := by
  obtain ⟨m,K,hK,hm⟩ := h.run
  exact .of_run m K hK fun x => (hm x).mono (Nat.mul_le_mul_left _ (hl x))

theorem Computed.scale (h : Computed A t B) (c : ℕ) (hl : ∀ x, t x ≤ c*u x) :
    Computed A u B := by
  obtain ⟨m,K,hK,hm⟩ := h.run
  refine .of_run m (K*(c+1)) (by positivity) (fun x => (hm x).mono ?_)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((hl x).trans (Nat.mul_le_mul_right _ (by omega)))

theorem Computed.pull (h : Computed A t B) (q : Y → X) :
    Computed (A.pull q) (fun y => t (q y)) (B.pull q) := by
  obtain ⟨m,K,hK,hm⟩ := h.run
  exact .of_run m K hK fun y => hm (q y)

theorem Computed.seq (h : Computed A t B) (g : Computed B t C) : Computed A t C := by
  obtain ⟨m,K,hK,hm⟩ := h.run
  obtain ⟨p,L,hL,hp⟩ := g.run
  refine .of_run (m.seq p) (K+L) (by omega) (fun x => ?_)
  rw [Nat.add_mul]
  exact (hm x).seq (hp x)

theorem Computed.before (h : Computed B t C) (g : Maps A B id) : Computed A t C :=
  (g.computed t).seq h

theorem Computed.after (h : Computed A t B) (g : Maps B C id) : Computed A t C :=
  h.seq (g.computed t)

theorem Computed.keep (h : Computed A t B) (C : Encoding X) :
    Computed (A.pair C) t (B.pair C) := by
  obtain ⟨m,K,hK,hm⟩ := h.run
  exact .of_run (m.keep _) K hK fun x => Routine.Done.keep (C.store x) (hm x)

theorem Computed.pair (h : Computed A t B) (g : Computed A t C) : Computed A t (B.pair C) :=
  ((g.keep A).before ((Maps.id _).both (.id _))).seq
    ((h.keep C).before ((Maps.right _ _).both (.left _ _)))


theorem Computed.cases {p : X → Prop} (hp : Test A p)
    (h : Computed (A.restrict p) (fun x => t x) (B.restrict p))
    (g : Computed (A.restrict (fun x => ¬p x)) (fun x => t x)
      (B.restrict (fun x => ¬p x))) : Computed A t B := by
  apply hp.implements
  · exact Implements.after h (Maps.pull B Subtype.val)
      (fun x _ _ e => ⟨x,⟨e.1,rfl⟩,e.2⟩)
  · exact Implements.after g (Maps.pull B Subtype.val)
      (fun x _ _ e => ⟨x,⟨e.1,rfl⟩,e.2⟩)

variable {I : Type} [Finite I] {D : I → Encoding X}

def Encoding.vector (D : I → Encoding X) : Encoding X where
  shape := ⟨fun k => Σ i, (D i).shape.slot k,fun _ => inferInstance⟩
  store x k a := (D a.1).store x k a.2

theorem Maps.component (D : I → Encoding X) (i : I) : Maps (.vector D) (D i) _root_.id :=
  fun _ j => Read.get (.vector D) ⟨i,j⟩

theorem Maps.vector (h : ∀ i, Maps F (D i) q) : Maps F (.vector D) q :=
  fun k j => h j.1 k j.2

theorem Computed.collect (h : ∀ i, Computed A t (D i)) : Computed A t (.vector D) := by
  let _ := Fintype.ofFinite I
  have he (s : Finset I) :
      ∃ B : Encoding X, Computed A t B ∧ ∀ i ∈ s, Maps B (D i) id := by
    induction s using Finset.induction_on with
    | empty => exact ⟨A,(Maps.id _).computed _,by simp⟩
    | insert a s _ ih =>
      obtain ⟨B,hB,h'⟩ := ih
      refine ⟨(D a).pair B,(h a).pair hB,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact .left _ _
      · exact (h' i hi).comp (.right _ _)
  obtain ⟨B,hB,h'⟩ := he .univ
  exact hB.after (.vector (fun i => h' i (Finset.mem_univ i)))

/-- A position in a computation. The slot for the index is optional. -/
structure Position (t : X → ℕ) where
  x : X
  j : ℕ
  le : j ≤ t x

namespace Position

def start (t : X → ℕ) (x : X) : Position t := ⟨x,0,Nat.zero_le _⟩
def last (t : X → ℕ) (x : X) : Position t := ⟨x,t x,le_rfl⟩
def stop (s : Position t) := s.j = t s.x
abbrev Active (t : X → ℕ) := { s : Position t // ¬s.stop }

theorem lt (s : Active t) : s.val.j < t s.val.x := s.val.le.lt_of_ne s.property

def next (s : Active t) : Position t := ⟨s.val.x,s.val.j+1,lt s⟩

def body (t : X → ℕ) (s : Position t) (n : ℕ) (u : Position t) :=
  ∃ h : ¬s.stop, n = 0 ∧ next ⟨s,h⟩ = u

theorem complete (s : Position t) :
    Until stop (body t) s (t s.x - s.j) (last t s.x) := by
  suffices ∀ (n : ℕ) (s : Position t), n+s.j = t s.x → Until stop (body t) s n (last t s.x) from
    this _ s (Nat.sub_add_cancel s.le)
  intro n
  induction n with
  | zero =>
    rintro ⟨x,j,hj⟩ h
    change 0+j = t x at h
    rw [Nat.zero_add] at h
    subst j
    exact .stop rfl
  | succ n ih =>
    intro u hu
    have hh : ¬u.stop := by unfold stop; omega
    rw [show n+1 = 0+1+n by omega]
    exact .more hh (i:=0) (y:=next ⟨u,hh⟩) ⟨hh,rfl,rfl⟩
      (ih _ (by simp only [next]; omega))

end Position


theorem Implements.guard {p : X → Prop} {R : X → ℕ → Y → Prop}
    {R' : Subtype p → ℕ → Y → Prop}
    (h : Implements (A.restrict p) F R') (hs : ∀ ⦃x n y⦄, R x n y → ∃ u, R' ⟨x,u⟩ n y) :
    Implements A F R := by
  obtain ⟨m,K,hK,hm⟩ := h
  exact ⟨m,K,hK,fun _ _ _ hr => (hs hr).elim (fun _ h' => hm h')⟩

theorem Implements.rescale {R P : X → ℕ → Y → Prop} (h : Implements A F R)
    (c : ℕ) (hl : ∀ ⦃x n y⦄, P x n y → ∃ j ≤ c*n, R x j y) : Implements A F P := by
  obtain ⟨m,K,hK,hm⟩ := h
  refine ⟨m,K*(c+1),by positivity,?_⟩
  intro x n y hp
  obtain ⟨j,hj,h⟩ := hl hp
  apply (hm h).mono
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hj.trans (Nat.mul_le_mul_right _ (by omega)))

open Position in
theorem Computed.loop (P : Encoding (Position t)) (hi : Maps A P (start t))
    (ht : Test P stop)
    (hs : Maps (P.restrict (fun s => ¬stop s)) P next)
    (ho : Maps (P.pull (last t)) B id) : Computed A t B := by
  have hb : Implements P P (body t) :=
    (hs.implements (R:=fun s _ u => next s = u) (fun _ _ _ h => h)).guard
      (fun _ _ _ h => h.imp fun _ hu => hu.2)
  have hr := (hb.loop ht).before (Q:=fun x n s => Until stop (body t) (start t x) n s)
    hi (fun _ _ _ h => h)
  have hf : Computed A t (P.pull (last t)) := by
    obtain ⟨m,K,hK,hm⟩ := hr
    exact .of_run m K hK fun x => hm (complete (start t x))
  exact hf.after ho

end ShortGCD.Deterministic
