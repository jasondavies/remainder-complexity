module

public import ShortGCD.Choice.Stack

@[expose] public section

/-! # Finite descriptions of calls on unmarked addresses

At a given control state a successful computation in the absence of
marks is described by finitely many probes and one block of output
expressions. From any state without such a description we can pick
another such state. If finitely many named probes are blank, success
at the first state requires success at the second with smaller cost.
-/

namespace ShortGCD.Choice.Machine

open Finset

variable {α ι β : Type} (p : Machine α ι β)

/-- A uniform computation whenever all the specified probes are blank. -/
def Summary (a : α) (b : β) (s : Block ι) (E : Finset (Atom ι)) : Prop :=
  ∀ o r, Blank o E r → ∃ m, p.Run o a r b (applyBlock s r) m

def Good (a : α) : Prop := ∃ b s E, p.Summary a b s E

abbrev Bad := {a : α // ¬p.Good a}

/-- One step along the first unfinished call in a computation. -/
def Descend (a a' : α) (t : Block ι) (E : Finset (Atom ι)) : Prop :=
  ∀ {o r b q m}, Blank o E r → p.Run o a r b q m →
    ∃ d x j, j < m ∧ p.Run o a' (applyBlock t r) d x j

variable {p} {a a' : α} {b : β} {s t : Block ι}
    {E : Finset (Atom ι)} {h : Resume α ι β}

def join (h : Resume α ι β) (b : β) (t s : Block ι) : Block ι :=
  compose (h b).2 (Sum.elim Atom.var (compose s t))

@[simp] lemma apply_join (h : Resume α ι β) (b : β) (t s : Block ι) (r : Store ι) :
    applyBlock (join h b t s) r = resume h b r (applyBlock s (applyBlock t r)) := by
  rw [join,apply_compose,resume]
  congr 1
  funext i
  cases i with
  | inl i => rfl
  | inr i => exact Atom.sub_eval ..

variable [Fintype ι] [DecidableEq ι]

lemma Good.halt (e : p.blind a = .halt b) : p.Good a := by
  refine ⟨b,Atom.var,inputs ι,fun o r hr => ?_⟩
  exact ⟨_,.halt (hr.read.trans e)⟩

lemma Good.jump (e : p.blind a = .jump a' t) (hu : p.Good a') : p.Good a := by
  obtain ⟨b,s,E,hg⟩ := hu
  refine ⟨b,compose s t,inputs ι ∪ pull t E,fun o r hr => ?_⟩
  obtain ⟨h₁,h₂⟩ := hr.split
  obtain ⟨_,hu'⟩ := hg _ _ h₂.pull
  rw [apply_compose]
  exact ⟨_,.jump (h₁.read.trans e) hu'⟩

lemma Good.call (e : p.blind a = .call a' t h) (hu : p.Summary a' b s E)
    (hv : p.Good (h b).1) : p.Good a := by
  obtain ⟨d,v,F,hg⟩ := hv
  refine ⟨d,compose v (join h b t s),(inputs ι ∪ pull t E) ∪ pull (join h b t s) F,
    fun o r hr => ?_⟩
  obtain ⟨h₀,h₃⟩ := hr.split
  obtain ⟨h₁,h₂⟩ := h₀.split
  obtain ⟨_,hu'⟩ := hu _ _ h₂.pull
  obtain ⟨_,hv'⟩ := hg _ _ h₃.pull
  rw [apply_join] at hv'
  rw [apply_compose,apply_join]
  exact ⟨_,.call (h₁.read.trans e) hu' hv'⟩

lemma descend (v : p.Bad) :
    ∃ w : p.Bad, ∃ t E, p.Descend v.val w.val t E := by
  classical
  cases e : p.blind v.val with
  | halt b => exact (v.property (Good.halt e)).elim
  | jump a' t =>
    have he : ¬p.Good a' := fun h => v.property (Good.jump e h)
    refine ⟨⟨a',he⟩,t,inputs ι,fun hr hu => ?_⟩
    obtain ⟨j,hj,h⟩ := hu.jump_inv (hr.read.trans e)
    exact ⟨_,_,j,hj,h⟩
  | call a' t h =>
    by_cases hg : p.Good a'
    · obtain ⟨b,s,E,hs⟩ := hg
      have hn : ¬p.Good (h b).1 := fun hv => v.property (Good.call e hs hv)
      refine ⟨⟨(h b).1,hn⟩,join h b t s,inputs ι ∪ pull t E,fun hr hu => ?_⟩
      obtain ⟨h₁,h₂⟩ := hr.split
      obtain ⟨_,_,_,k,_,hk,hc,hk'⟩ := hu.call_inv (h₁.read.trans e)
      obtain ⟨_,ht⟩ := hs _ _ h₂.pull
      obtain ⟨rfl,rfl⟩ := hc.unique ht
      rw [apply_join]
      exact ⟨_,_,k,hk,hk'⟩
    refine ⟨⟨a',hg⟩,t,inputs ι,fun hr hu => ?_⟩
    obtain ⟨_,_,j,_,hj,_,hc,_⟩ := hu.call_inv (hr.read.trans e)
    exact ⟨_,_,j,hj,hc⟩

theorem control (p : Machine α ι β) :
    ∃ f : Control p.Bad ι, ∀ v, p.Descend v.val (f.next v).val (f.update v) (f.probes v) := by
  choose w t E h using (descend (p := p))
  exact ⟨⟨w,t,E⟩,h⟩

end ShortGCD.Choice.Machine
