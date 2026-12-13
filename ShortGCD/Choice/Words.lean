module

public import Mathlib

@[expose] public section

/-! # Unary operations on addresses

An address is stored with its most recently added bit first. Each
primitive either starts over or prepends a bit. Any fixed sequence
of such operations is described by a finite prefix and an optional
source register.
-/

namespace ShortGCD.Choice

abbrev Word := List Bool
abbrev Store (ι : Type) := ι → Word

variable {ι κ τ : Type}

/-- A fixed word followed by the contents of at most one register. -/
structure Atom (ι : Type) where
  front : Word
  source : Option ι
  deriving DecidableEq

abbrev Block (ι : Type) := ι → Atom ι

namespace Atom

def var (i : ι) : Atom ι := ⟨[],some i⟩

def const (w : Word) : Atom ι := ⟨w,none⟩

def eval (a : Atom ι) (r : Store ι) : Word :=
  a.front ++ a.source.elim [] r

@[simp] theorem var_eval (i : ι) (r : Store ι) : (var i).eval r = r i := rfl
@[simp] theorem const_eval (w : Word) (r : Store ι) : (const w).eval r = w := by simp [eval,const]

def sub (a : Atom ι) (s : ι → Atom κ) : Atom κ :=
  let t := a.source.elim (const []) s
  ⟨a.front ++ t.front,t.source⟩

@[simp] theorem sub_eval (a : Atom ι) (s : ι → Atom κ) (r : Store κ) :
    (a.sub s).eval r = a.eval (fun i => (s i).eval r) := by
  rcases a with ⟨w,_|i⟩ <;> simp [sub,eval,const]

end Atom

def applyBlock (s : ι → Atom κ) (r : Store κ) : Store ι := fun i => (s i).eval r

def compose (t : τ → Atom ι) (s : ι → Atom κ) : τ → Atom κ := fun i => (t i).sub s

@[simp] theorem apply_var (r : Store ι) : applyBlock Atom.var r = r := rfl

@[simp] theorem apply_compose (t : τ → Atom ι) (s : ι → Atom κ) (r : Store κ) :
    applyBlock (compose t s) r = applyBlock t (applyBlock s r) := by
  funext i
  exact Atom.sub_eval ..

/-- A family of words misses a whole cone of extensions inside each cone. -/
def Thin (S : Set Word) : Prop := ∀ u : Word, ∃ v : Word, ∀ w : Word, u ++ v ++ w ∉ S

namespace Thin

variable {S T : Set Word}

theorem mono (hs : Thin S) (h : T ⊆ S) : Thin T := by
  intro u
  obtain ⟨v,hv⟩ := hs u
  exact ⟨v,fun w h' => hv w (h h')⟩

theorem empty : Thin ∅ := fun _ => ⟨[],by simp⟩

theorem single (z : Word) : Thin {z} := by
  intro u
  refine ⟨false :: z,fun w he => ?_⟩
  have h := congrArg List.length (show u ++ (false :: z) ++ w = z from he)
  simp at h
  omega

theorem union (hs : Thin S) (ht : Thin T) : Thin (S ∪ T) := by
  intro u
  obtain ⟨v,hv⟩ := hs u
  obtain ⟨w,hw⟩ := ht (u++v)
  refine ⟨v++w,fun x h => ?_⟩
  rcases h with h|h
  · exact hv (w++x) (by simpa [List.append_assoc] using h)
  exact hw x (by simpa [List.append_assoc] using h)

theorem many (I : Finset ι) {S : ι → Set Word} (h : ∀ i ∈ I, Thin (S i)) :
    Thin {w | ∃ i ∈ I, w ∈ S i} := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using empty
  | @insert i I hi ih =>
    apply ((h i (Finset.mem_insert_self ..)).union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono
    rintro w ⟨j,hj,hw⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact .inl hw
    exact .inr ⟨j,hj,hw⟩

theorem miss (hs : Thin S) : ∃ w, w ∉ S := by
  obtain ⟨v,hv⟩ := hs []
  exact ⟨_,hv []⟩

end Thin

/-- A family of words in which any two sufficiently long members
agree at each fixed position misses a subcone in every cone. -/
lemma Thin.of_bit {S : Set Word} (L : ℕ)
    (h : ∀ i : ℕ, ∀ x ∈ S, ∀ y ∈ S,
      i + L < x.length → i + L < y.length → x[i]? = y[i]?) : Thin S := by
  intro u
  let v := List.replicate L false
  by_cases he : ∃ w : Word, u ++ (false :: v) ++ w ∈ S
  · obtain ⟨w,hw⟩ := he
    refine ⟨true :: v,fun z hz => ?_⟩
    have ht := h u.length _ hw _ hz (by simp [v]) (by simp [v])
    simp only [List.append_assoc,List.cons_append] at ht
    rw [List.getElem?_append_right le_rfl,List.getElem?_append_right le_rfl] at ht
    simp at ht
  exact ⟨false :: v,not_exists.mp he⟩

lemma Atom.shared {r : Store ι} {L : ℕ} (hr : ∀ i, (r i).length ≤ L)
    (e : Atom ι) (q : Store ι) {i : ℕ} (hl : i+L < (e.eval r).length) :
    (e.eval r)[i]? = (e.eval q)[i]? := by
  have hs : (e.source.elim [] r).length ≤ L := by
    rcases e.source with _|j
    · simp
    exact hr j
  rw [Atom.eval,List.length_append] at hl
  have hi : i < e.front.length := by omega
  rw [Atom.eval,Atom.eval,List.getElem?_append_left hi,List.getElem?_append_left hi]

lemma block_iter (s : Block ι) (m : ℕ) :
    ∃ t : Block ι, ∀ r, (applyBlock s)^[m] r = applyBlock t r := by
  induction m with
  | zero => exact ⟨Atom.var,fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨compose s t,fun r => by rw [Function.iterate_succ_apply',ht,apply_compose]⟩

/-- Under repetition of one block, each register has just one possible
long prefix of any given length, up to a bounded terminal segment. -/
theorem block_thin [Fintype ι] (s : Block ι) (r : Store ι) (e : Atom ι) :
    Thin (Set.range fun n : ℕ => e.eval ((applyBlock s)^[n] r)) := by
  let L := Finset.univ.sup (fun i => (r i).length)
  have hr (i : ι) : (r i).length ≤ L :=
    Finset.le_sup (f := fun j => (r j).length) (Finset.mem_univ i)
  apply Thin.of_bit L
  rintro i x ⟨m,rfl⟩ y ⟨n,rfl⟩ hx hy
  have aux (j k : ℕ) (hle : j ≤ k)
      (h : i+L < (e.eval ((applyBlock s)^[j] r)).length) :
      (e.eval ((applyBlock s)^[j] r))[i]? = (e.eval ((applyBlock s)^[k] r))[i]? := by
    obtain ⟨t,ht⟩ := block_iter s j
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Function.iterate_add_apply,ht,ht]
    rw [ht] at h
    have he := Atom.shared hr (e.sub t) ((applyBlock s)^[l] r) (i := i)
    simp only [Atom.sub_eval] at he
    exact he h
  rcases le_total m n with hl|hl
  · exact aux m n hl hx
  exact (aux n m hl hy).symm

end ShortGCD.Choice
