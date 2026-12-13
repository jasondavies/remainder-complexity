module

public import ShortGCD.Choice.Words

@[expose] public section

/-! # The possible addresses have a single repeated block

A finite cover by languages `u v* w` puts a uniform bound on the
number of words of each length. Iterating one block of substitutions
has such a cover. Following the source register backwards eventually
repeats a register or reaches a constant.
-/

namespace ShortGCD.Choice

open Finset Function

variable {ι : Type} {S T : Set Word}

structure Pattern where
  left : Word
  middle : Word
  right : Word
  deriving DecidableEq, Inhabited

def Pattern.base (p : Pattern) (n : ℕ) := (fun w => p.middle ++ w)^[n] p.right

def Pattern.word (p : Pattern) (n : ℕ) := p.left ++ p.base n

lemma Pattern.next (p : Pattern) (n : ℕ) : p.base (n+1) = p.middle ++ p.base n :=
  iterate_succ_apply' _ _ _

lemma Pattern.length (p : Pattern) (n : ℕ) :
    (p.word n).length = p.left.length + p.middle.length*n + p.right.length := by
  have h : (p.base n).length = p.middle.length*n + p.right.length := by
    induction n with
    | zero => simp [base]
    | succ n ih =>
      rw [p.next,List.length_append,ih,Nat.mul_succ]
      omega
  rw [word,List.length_append,h,add_assoc]

lemma Pattern.same (p : Pattern) {n m : ℕ} (h : (p.word n).length = (p.word m).length) :
    p.word n = p.word m := by
  rcases p with ⟨u,v,w⟩
  by_cases he : v = []
  · simp [he,word,base]
    change id^[n] w = id^[m] w
    simp
  rw [Pattern.length,Pattern.length] at h
  have hp : 0 < v.length := List.length_pos_of_ne_nil he
  simp only [Nat.add_right_cancel_iff,Nat.add_left_cancel_iff] at h
  rw [Nat.eq_of_mul_eq_mul_left hp h]

lemma Pattern.thin (p : Pattern) : Thin (Set.range p.word) := by
  let s : Block Unit := fun _ => ⟨p.middle,some ()⟩
  let r : Store Unit := fun _ => p.right
  have h (n : ℕ) : ((applyBlock s)^[n] r) () = p.base n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',p.next,← ih]; rfl
  apply (block_thin s r ⟨p.left,some ()⟩).mono
  rintro w ⟨n,rfl⟩
  exact ⟨n,congrArg (p.left ++ ·) (h n)⟩

/-- The language can be any subset of the finite union. -/
def Covered (S : Set Word) : Prop :=
  ∃ P : Finset Pattern, ∀ w ∈ S, ∃ p ∈ P, w ∈ Set.range p.word

namespace Covered

theorem mono (hs : Covered S) (h : T ⊆ S) : Covered T := by
  obtain ⟨P,hp⟩ := hs
  exact ⟨P,fun w hw => hp w (h hw)⟩

theorem empty : Covered ∅ := ⟨∅,by simp⟩

theorem single (w : Word) : Covered {w} := by
  let p : Pattern := ⟨[],[],w⟩
  refine ⟨{p},fun x hx => ⟨p,mem_singleton_self p,0,?_⟩⟩
  exact (Set.mem_singleton_iff.mp hx).symm

theorem union (hs : Covered S) (ht : Covered T) : Covered (S ∪ T) := by
  obtain ⟨P,hp⟩ := hs
  obtain ⟨Q,hq⟩ := ht
  refine ⟨P ∪ Q,?_⟩
  rintro w (hw|hw)
  · obtain ⟨p,he,he'⟩ := hp w hw
    exact ⟨p,mem_union_left _ he,he'⟩
  obtain ⟨p,he,he'⟩ := hq w hw
  exact ⟨p,mem_union_right _ he,he'⟩

theorem many (I : Finset ι) {S : ι → Set Word} (h : ∀ i ∈ I, Covered (S i)) :
    Covered {w | ∃ i ∈ I, w ∈ S i} := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using empty
  | @insert i I hi ih =>
    apply ((h i (mem_insert_self ..)).union
      (ih fun j hj => h j (mem_insert_of_mem hj))).mono
    rintro w ⟨j,hj,hw⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact .inl hw
    exact .inr ⟨j,hj,hw⟩

theorem thin (hs : Covered S) : Thin S := by
  obtain ⟨P,hp⟩ := hs
  exact (Thin.many P (S := fun p => Set.range p.word) (fun p _ => p.thin)).mono
    (fun w hw => hp w hw)

/-- Each triple contributes at most one word of a given length. -/
theorem width_of_cover (P : Finset Pattern)
    (hp : ∀ w ∈ S, ∃ p ∈ P, w ∈ Set.range p.word)
    (n : ℕ) (W : Finset Word) (hw : ∀ w ∈ W, w ∈ S ∧ w.length = n) : W.card ≤ P.card := by
  have ha (w : Word) (h : w ∈ W) : ∃ p ∈ P, w ∈ Set.range p.word := hp w (hw _ h).1
  choose! f hf he using ha
  refine card_le_card_of_injOn f (fun x hx => hf x hx) ?_
  intro x hx y hy heq
  obtain ⟨i,hi⟩ := he x hx
  obtain ⟨j,hj⟩ := he y hy
  rw [← heq] at hj
  have hl := (hw x hx).2.trans (hw y hy).2.symm
  rw [← hi,← hj] at hl ⊢
  exact (f x).same hl

theorem width (hs : Covered S) :
    ∃ B : ℕ, ∀ n : ℕ, ∀ W : Finset Word, (∀ w ∈ W, w ∈ S ∧ w.length = n) → W.card ≤ B := by
  obtain ⟨P,hp⟩ := hs
  exact ⟨P.card,width_of_cover P hp⟩

end Covered

namespace Atom

def wrap (u : Word) (a : Atom ι) : Atom ι := ⟨u++a.front,a.source⟩

def advance (s : Block ι) (a : Atom ι) := a.sub s

theorem wrap_eval (u : Word) (a : Atom ι) (r : Store ι) :
    (wrap u a).eval r = u ++ a.eval r := by simp [wrap,eval]

theorem commuting (s : Block ι) (u : Word) (a : Atom ι) (n : ℕ) :
    (advance s)^[n] (wrap u a) = wrap u ((advance s)^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih,iterate_succ_apply']
    simp [advance,wrap,sub]

theorem advance_eval (s : Block ι) (r : Store ι) (a : Atom ι) (n : ℕ) :
    ((advance s)^[n] a).eval r = a.eval ((applyBlock s)^[n] r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',advance,sub_eval,iterate_succ_apply]
    exact ih (applyBlock s r)

theorem repeat_eval (s : Block ι) (r : Store ι) (a : Atom ι) (v : Word)
    {m : ℕ} (he : (advance s)^[m] a = wrap v a) (j n : ℕ) :
    ((advance s)^[j+m*n] a).eval r =
      (fun w => v ++ w)^[n] (((advance s)^[j] a).eval r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,iterate_add_apply,he,commuting,wrap_eval,
      ih,iterate_succ_apply']

theorem cycle (s : Block ι) (r : Store ι) (a : Atom ι)
    {m : ℕ} (hm : 0 < m) (he : ((advance s)^[m] a).source = a.source) :
    Covered (Set.range fun n : ℕ => ((advance s)^[n] a).eval r) := by
  let t : Atom ι := ⟨[],a.source⟩
  let v := ((advance s)^[m] t).front
  have ha : a = wrap a.front t := by simp [wrap,t]
  have hl : (advance s)^[m] t = wrap v t := by
    have ht : ((advance s)^[m] t).source = a.source := by
      rw [ha,commuting] at he
      exact he
    change (advance s)^[m] t = ⟨v ++ [],a.source⟩
    dsimp [v]
    rw [List.append_nil,← ht]
  let p (j : ℕ) : Pattern := ⟨a.front,v,((advance s)^[j] t).eval r⟩
  refine ⟨(range m).image p,?_⟩
  rintro w ⟨n,rfl⟩
  refine ⟨p (n%m),mem_image_of_mem _ (mem_range.mpr (Nat.mod_lt _ hm)),n/m,?_⟩
  have hr := repeat_eval s r t v hl (n%m) (n/m)
  rw [Nat.mod_add_div] at hr
  change a.front ++ (fun w => v ++ w)^[n/m] (((advance s)^[n%m] t).eval r) = ((advance s)^[n] a).eval r
  conv => rhs; rw [ha,commuting,wrap_eval]
  rw [hr]

theorem tail (s : Block ι) (r : Store ι) (a : Atom ι) (m : ℕ)
    (h : Covered (Set.range fun n : ℕ => ((advance s)^[n] ((advance s)^[m] a)).eval r)) :
    Covered (Set.range fun n : ℕ => ((advance s)^[n] a).eval r) := by
  induction m generalizing a with
  | zero => exact h
  | succ m ih =>
    simp only [iterate_succ_apply (advance s) m] at h
    apply ((Covered.single (a.eval r)).union (ih _ h)).mono
    rintro w ⟨_|n,rfl⟩
    · exact .inl rfl
    exact .inr ⟨n,by dsimp only; rw [iterate_succ_apply (advance s) n a]⟩

end Atom

open Atom

theorem block_covered [Finite ι] (s : Block ι) (r : Store ι) (e : Atom ι) :
    Covered (Set.range fun n : ℕ => e.eval ((applyBlock s)^[n] r)) := by
  simp only [← advance_eval]
  obtain ⟨i,j,hne,he⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => ((advance s)^[i] e).source)
  have aux (u v : ℕ) (hl : u < v)
      (h : ((advance s)^[v] e).source = ((advance s)^[u] e).source) :
      Covered (Set.range fun n : ℕ => ((advance s)^[n] e).eval r) := by
    apply Atom.tail s r e u
    apply Atom.cycle _ _ _ (Nat.sub_pos_of_lt hl)
    rw [← iterate_add_apply,Nat.sub_add_cancel hl.le,h]
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux i j h he.symm
  exact aux j i h he

end ShortGCD.Choice
