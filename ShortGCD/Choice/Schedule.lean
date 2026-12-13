module

public import ShortGCD.Choice.Translate

@[expose] public section

/-! # Compiling a finite initialization followed by a repeated list

The operations are ordinary single-letter operations and copies.
One assignment can update all the registers. A finite list of these
assignments can prepend any prescribed tuple of fixed words.
-/

namespace ShortGCD.Choice

open List

variable {ι α : Type}

lemma Run.unique {p : Program α ι} {a : α} {r s q : ι → Point} {b d : Bool}
    (hu : Run (deterministic p) a r b s) (hv : Run (deterministic p) a r d q) :
    b = d ∧ s = q := by
  induction hu generalizing d q with
  | halt he =>
    cases hv with
    | halt he' =>
      have h := (Set.mem_singleton_iff.mp he).trans (Set.mem_singleton_iff.mp he').symm
      cases h
      exact ⟨rfl,rfl⟩
    | jump he' => cases (Set.mem_singleton_iff.mp he).trans (Set.mem_singleton_iff.mp he').symm
    | call he' => cases (Set.mem_singleton_iff.mp he).trans (Set.mem_singleton_iff.mp he').symm
  | jump he _ ih =>
    cases hv with
    | halt he' => cases (Set.mem_singleton_iff.mp he).trans (Set.mem_singleton_iff.mp he').symm
    | jump he' hr =>
      cases (Set.mem_singleton_iff.mp he).trans (Set.mem_singleton_iff.mp he').symm
      exact ih hr
    | call he' => cases (Set.mem_singleton_iff.mp he).trans (Set.mem_singleton_iff.mp he').symm
  | call he _ _ ih ih' =>
    cases hv with
    | halt he' => cases (Set.mem_singleton_iff.mp he).trans (Set.mem_singleton_iff.mp he').symm
    | jump he' => cases (Set.mem_singleton_iff.mp he).trans (Set.mem_singleton_iff.mp he').symm
    | call he' hr hs =>
      cases (Set.mem_singleton_iff.mp he).trans (Set.mem_singleton_iff.mp he').symm
      obtain ⟨rfl,rfl⟩ := ih hr
      exact ih' hs

namespace Schedule

abbrev Code (ι : Type) := List (ι → Op ι)

def apply : Code ι → (ι → Point) → (ι → Point)
  | [],r => r
  | t::l,r => apply l (update t r)

lemma append (l k : Code ι) (r : ι → Point) : apply (l++k) r = apply k (apply l r) := by
  induction l generalizing r <;> simp_all [apply]

def nodes (w : Word) (b : Bool) (r : Store ι) : ι → Point := fun i => .node w b (r i)

lemma prepend_aux (m : ℕ) (u : Store ι) (h : ∀ i, (u i).length ≤ m) :
    ∃ l : Code ι, (∀ c, apply l (fun _ => .pin c) = fun _ => .pin c) ∧
      ∀ (w : Word) (b : Bool) (r : Store ι),
      apply l (nodes w b r) = nodes w b (fun i => u i ++ r i) := by
  induction m generalizing u with
  | zero =>
    refine ⟨[],fun _ => rfl,fun w b r => ?_⟩
    have he (i : ι) : u i = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (h i))
    simp [he,apply]
  | succ m ih =>
    obtain ⟨l,hc,hl⟩ := ih (fun i => (u i).tail) (fun i => by
      rw [List.length_tail]; have := h i; omega)
    let t (i : ι) : Op ι := match u i with
      | [] => .copy i
      | b::_ => .down b i
    refine ⟨l++[t],?_,fun w b r => ?_⟩
    · intro c
      rw [append,hc]
      funext i
      simp only [apply,update,t]
      cases u i <;> rfl
    rw [append,hl]
    funext i
    simp only [apply,update,t,nodes]
    cases he : u i <;> simp [nodes,Op.eval,he,child]

lemma prepend [Fintype ι] (u : Store ι) :
    ∃ l : Code ι, (∀ c, apply l (fun _ => .pin c) = fun _ => .pin c) ∧
      ∀ (w : Word) (b : Bool) (r : Store ι),
      apply l (nodes w b r) = nodes w b (fun i => u i ++ r i) :=
  prepend_aux (Finset.univ.sup (fun i => (u i).length)) u fun i =>
    Finset.le_sup (f := fun j => (u j).length) (Finset.mem_univ i)

variable (A B : Code ι)

abbrev Label := {l : Code ι // l <:+ A ∨ l <:+ B}

instance : Finite (Label A B) := by
  have h : {l : Code ι | l <:+ A ∨ l <:+ B}.Finite :=
    ((List.finite_toSet (A.tails ++ B.tails))).subset fun l h => by
      change l ∈ A.tails ++ B.tails
      rw [mem_append,mem_tails,mem_tails]
      exact h
  exact h

def start : Label A B := ⟨A,.inl (List.suffix_refl _)⟩
def loop : Label A B := ⟨B,.inr (List.suffix_refl _)⟩
def test : Label A B := ⟨[],.inl List.nil_suffix⟩

variable {A B} (check : (ι → View) → Option Bool)

lemma tail {t : ι → Op ι} {l : Code ι} (h : t::l <:+ A ∨ t::l <:+ B) :
    l <:+ A ∨ l <:+ B :=
  h.imp (fun he => (List.suffix_cons ..).trans he) (fun he => (List.suffix_cons ..).trans he)

def program (A B : Code ι) (check : (ι → View) → Option Bool) : Program (Label A B) ι
  | ⟨t::l,h⟩,_ => .jump ⟨l,tail h⟩ t
  | ⟨[],_⟩,v => match check v with
    | none => .jump (loop A B) Op.copy
    | some b => .halt b

variable {check} {b : Bool} {r s : ι → Point}

theorem no_call (A B : Code ι) (check : (ι → View) → Option Bool)
    (a : Label A B) (v : ι → View) (c : Label A B) (t : ι → Op ι)
    (h : After (Label A B) ι) : program A B check a v ≠ .call c t h := by
  rcases a with ⟨_|l,ha⟩
  · rw [program]
    split <;> simp
  rw [program]
  simp

lemma execute (l : Code ι) (hl : l <:+ A ∨ l <:+ B)
    (h : Run (deterministic (program A B check)) (test A B) (apply l r) b s) :
    Run (deterministic (program A B check)) ⟨l,hl⟩ r b s := by
  induction l generalizing r with
  | nil => exact h
  | cons t l ih => exact .jump (Set.mem_singleton _) (ih (tail hl) h)

lemma stop (A B : Code ι) (h : check (fun i => view (r i)) = some b) :
    Run (deterministic (program A B check)) (test A B) r b r := by
  apply Run.halt
  apply Set.mem_singleton_iff.mpr
  rw [test,program,h]

lemma again (h : check (fun i => view (r i)) = none)
    (hu : Run (deterministic (program A B check)) (test A B) (apply B r) b s) :
    Run (deterministic (program A B check)) (test A B) r b s := by
  apply Run.jump (a' := loop A B) (t := Op.copy)
  · apply Set.mem_singleton_iff.mpr
    rw [test,program,h]
  exact execute B (.inr (List.suffix_refl _)) hu

lemma reaches (rs : ℕ → ι → Point) (hs : apply A r = rs 0)
    (ha : ∀ n, apply B (rs n) = rs (n+1))
    (hc : ∀ n, check (fun i => view (rs n i)) = none ∨
      check (fun i => view (rs n i)) = some b)
    (hd : ∃ n, check (fun i => view (rs n i)) = some b) :
    ∃ s, Run (deterministic (program A B check)) (start A B) r b s := by
  obtain ⟨n,hn⟩ := hd
  have aux (i : ℕ) (hi : i ≤ n) :
      ∃ s, Run (deterministic (program A B check)) (test A B) (rs i) b s := by
    induction hi using Nat.decreasingInduction with
    | self => exact ⟨_,stop A B hn⟩
    | of_succ i _ ih =>
      rcases hc i with h|h
      · obtain ⟨s,hu⟩ := ih
        exact ⟨s,again h ((ha i).symm ▸ hu)⟩
      exact ⟨_,stop A B h⟩
  obtain ⟨s,hu⟩ := aux 0 (Nat.zero_le _)
  exact ⟨s,execute A (.inl (List.suffix_refl _)) (hs.symm ▸ hu)⟩

end Schedule

end ShortGCD.Choice
