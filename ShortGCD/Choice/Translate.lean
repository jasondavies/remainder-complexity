module

public import ShortGCD.Choice.Guess

@[expose] public section

/-! # Simulation on a single component

Starting from a vertex all other nonconstant values are vertices
of the same tree. Which registers are distinguished points is
finite information. After recording it in the control, the only
other observations are queries about the marked address.
-/

namespace ShortGCD.Choice

variable {α ι κ : Type} {w : Word} {b : Bool}

abbrev Flags (ι : Type) := ι → Option Bool

def decode (w : Word) (b : Bool) (f : Flags ι) (r : Store ι) (i : ι) : Point :=
  (f i).elim (.node w b (r i)) Point.pin

def observe (f : Flags ι) (g : ι → Option Bool) (i : ι) : View :=
  (f i).elim (.inr (g i)) Sum.inl

lemma obs (f : Flags ι) (r : Store ι) :
    (fun i => view (decode w b f r i)) = observe f (fun i => mark w b (r i)) := by
  funext i
  simp only [decode,observe]
  cases f i <;> rfl

def flag (f : Flags ι) : Op ι → Option Bool
  | .pin c => some c
  | .copy i | .down _ i | .root i => f i

def code : Op ι → Atom ι
  | .pin _ | .root _ => .const []
  | .copy i => .var i
  | .down c i => ⟨[c],some i⟩

def flags (t : κ → Op ι) (f : Flags ι) : Flags κ := fun i => flag f (t i)

def block (t : κ → Op ι) : κ → Atom ι := fun i => code (t i)

lemma shift (f : Flags ι) (r : Store ι) (t : κ → Op ι) :
    update t (decode w b f r) = decode w b (flags t f) (applyBlock (block t) r) := by
  funext i
  simp only [update,decode,flags,applyBlock,block]
  cases t i with
  | pin => rfl
  | copy => rfl
  | down c j => simp only [flag,Op.eval,decode]; cases f j <;> rfl
  | root j => simp only [flag,Op.eval,decode]; cases f j <;> rfl

lemma pair (f g : Flags ι) (r s : Store ι) :
    Sum.elim (decode w b f r) (decode w b g s) =
      decode w b (Sum.elim f g) (Sum.elim r s) := by
  funext i
  cases i <;> rfl

abbrev State (α ι : Type) := α × Flags ι
abbrev Exit (ι : Type) := Bool × Flags ι
abbrev Program (α ι : Type) := α → (ι → View) → Line α ι

def follow (f : Flags ι) (h : After α ι) : Resume (State α ι) ι (Exit ι) :=
  fun e => (((h e.1).1,flags (h e.1).2 (Sum.elim f e.2)),block (h e.1).2)

def translate (f : Flags ι) : Line α ι → Command (State α ι) ι (Exit ι)
  | .halt d => .halt (d,f)
  | .jump a t => .jump (a,flags t f) (block t)
  | .call a t h => .call (a,flags t f) (block t) (follow f h)

def machine (p : Program α ι) : Machine (State α ι) ι (Exit ι) where
  act z g := translate z.2 (p z.1 (observe z.2 g))

variable {p : Program α ι} {a : α} {d : Bool} {x y : ι → Point}

lemma select {l : Line α ι} {f : Flags ι} {r : Store ι}
    (he : l ∈ lookup (deterministic p) a x) (hx : x = decode w b f r) :
    (machine p).read (mark w b) (a,f) r = translate f l := by
  subst x
  change l = p a (fun i => view (decode w b f r i)) at he
  rw [obs] at he
  rw [he]
  rfl

theorem simulate (h : Run (deterministic p) a x d y)
    {f : Flags ι} {r : Store ι} (hx : x = decode w b f r) :
    ∃ g s m, y = decode w b g s ∧
      (machine p).Run (mark w b) (a,f) r (d,g) s m := by
  induction h generalizing f r with
  | halt he => exact ⟨_,_,_,hx,.halt (select he hx)⟩
  | jump he _ ih =>
    have hu := select he hx
    rw [hx] at ih
    obtain ⟨_,_,_,hy,hr⟩ := ih (shift ..)
    exact ⟨_,_,_,hy,.jump hu hr⟩
  | @call a a' x y z d e t h he _ _ ih ih' =>
    have hu := select he hx
    subst x
    obtain ⟨g,s,_,hz,hc⟩ := ih (shift ..)
    subst z
    have hh : update (h e).2 (Sum.elim (decode w b f r) (decode w b g s)) =
        decode w b (flags (h e).2 (Sum.elim f g)) (applyBlock (block (h e).2) (Sum.elim r s)) := by
      rw [pair,shift]
    obtain ⟨_,_,_,hy,hd⟩ := ih' hh
    exact ⟨_,_,_,hy,.call hu hc hd⟩

variable [Fintype ι] [DecidableEq ι]

def startFlags (i : ι) (aux : ι → Bool) : Flags ι :=
  fun j => if j = i then none else some (aux j)

omit [Fintype ι] in
lemma start (i : ι) (aux : ι → Bool) (w : Word) (b : Bool) :
    initial i aux (.node w b []) = decode w b (startFlags i aux) (fun _ => []) := by
  funext j
  simp only [initial,decode,startFlags]
  split <;> rfl

def success (p : Program α ι) (a : α) (i : ι) (aux : ι → Bool) : Set Word :=
  {w | ∀ b : Bool, ∃ s, Run (deterministic p) a (initial i aux (.node w b [])) b s}

theorem cover [Finite α] (p : Program α ι) (a : α) (i : ι) (aux : ι → Bool) :
    Covered (success p a i aux) := by
  apply ((machine p).cover_answers (a,startFlags i aux) (fun _ => []) Prod.fst).mono
  intro w hw b
  obtain ⟨s,hs⟩ := hw b
  obtain ⟨g,r,m,_,hr⟩ := simulate hs (start ..)
  exact ⟨_,_,m,hr,rfl⟩

theorem bounded [Finite α] (p : Program α ι) (a : α) (i : ι) (aux : ι → Bool) :
    ∃ B : ℕ, ∀ n : ℕ, ∀ W : Finset Word,
      (∀ w ∈ W, w ∈ success p a i aux ∧ w.length = n) → W.card ≤ B :=
  (cover p a i aux).width

/-- In every cone some entire subcone lies outside the success set. -/
theorem sparse [Finite α] (p : Program α ι) (a : α) (i : ι) (aux : ι → Bool) :
    Thin (success p a i aux) := (cover p a i aux).thin

theorem impossible [Finite α] (p : Program α ι) (a : α) (i : ι) (aux : ι → Bool) :
    ¬Computes (deterministic p) a i aux colour := by
  intro h
  obtain ⟨w,hw⟩ := (sparse p a i aux).miss
  exact hw fun b => (h _ b).mpr rfl

/-- Moschovakis x2G.4. The left side uses one register and no calls.
The right side even allows deterministic recursion with saved stores. -/
theorem separation :
    Computes Guess.rules false () (fun _ => false) colour ∧
    ∀ {α ι : Type} [Finite α] [Fintype ι] [DecidableEq ι],
      ∀ (p : Program α ι) (a : α) (i : ι) (aux : ι → Bool),
        ¬Computes (deterministic p) a i aux colour :=
  ⟨Guess.computes,fun p a i aux => impossible p a i aux⟩

end ShortGCD.Choice
