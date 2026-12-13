module

public import ShortGCD.Choice.Blind

@[expose] public section

/-! # A countable total pointed structure

Each infinite binary tree has exactly one marked vertex, with a
Boolean colour. The primitives are the two distinguished points,
two child operations, reset to the root, tests for each point,
and tests for each colour of mark. There is no binary equality
test. All operations and predicates are total.
-/

namespace ShortGCD.Choice

inductive Point where
  | pin : Bool → Point
  | node (target : Word) (colour : Bool) (address : Word) : Point
  deriving DecidableEq, Countable

instance : Infinite Point := Infinite.of_injective
  (fun w : Word => Point.node w true [])
  (by intro x y h; cases h; rfl)

theorem pointed : Point.pin false ≠ Point.pin true := by decide

def child (i : Bool) : Point → Point
  | .pin b => .pin b
  | .node w b v => .node w b (i::v)

def reset : Point → Point
  | .pin b => .pin b
  | .node w b _ => .node w b []

/-- One read of the four unary predicates. -/
abbrev View := Bool ⊕ Option Bool

def view : Point → View
  | .pin b => .inl b
  | .node w b v => .inr (mark w b v)

/-- The total unary function. -/
def colour : Point → Bool
  | .pin _ => false
  | .node _ b _ => b

/-- One primitive operation or a copy. -/
inductive Op (ι : Type) where
  | pin : Bool → Op ι
  | copy : ι → Op ι
  | down : Bool → ι → Op ι
  | root : ι → Op ι

variable {ι κ α : Type}

def Op.eval (r : ι → Point) : Op ι → Point
  | .pin b => .pin b
  | .copy i => r i
  | .down x i => child x (r i)
  | .root i => reset (r i)

def update (t : ι → Op κ) (r : κ → Point) : ι → Point := fun i => (t i).eval r

abbrev After (α ι : Type) := Bool → α × (ι → Op (ι ⊕ ι))

/-- A register language closed under simultaneous assignments. Optional
calls return a Boolean and a store to the caller. -/
inductive Line (α ι : Type) where
  | halt : Bool → Line α ι
  | jump : α → (ι → Op ι) → Line α ι
  | call : α → (ι → Op ι) → After α ι → Line α ι

abbrev Rules (α ι : Type) := α → (ι → View) → Set (Line α ι)

def deterministic (p : α → (ι → View) → Line α ι) : Rules α ι := fun a v => {p a v}

def lookup (p : Rules α ι) (a : α) (r : ι → Point) := p a (fun i => view (r i))

/-- Successful runs, with arbitrary finite choice of instructions.
No rule requires unsuccessful branches to terminate. -/
inductive Run (p : Rules α ι) : α → (ι → Point) → Bool → (ι → Point) → Prop
  | halt {a : α} {r : ι → Point} {b : Bool} :
    .halt b ∈ lookup p a r → Run p a r b r
  | jump {a a' : α} {r s : ι → Point} {b : Bool} {t : ι → Op ι} :
    .jump a' t ∈ lookup p a r → Run p a' (update t r) b s → Run p a r b s
  | call {a a' : α} {r s q : ι → Point} {b d : Bool} {t : ι → Op ι} {h : After α ι} :
    .call a' t h ∈ lookup p a r → Run p a' (update t r) d q →
    Run p (h d).1 (update (h d).2 (Sum.elim r q)) b s → Run p a r b s

variable [DecidableEq ι]

def initial (i : ι) (aux : ι → Bool) (x : Point) : ι → Point :=
  fun j => if j = i then x else .pin (aux j)

def Computes (p : Rules α ι) (a : α) (i : ι) (aux : ι → Bool) (f : Point → Bool) : Prop :=
  ∀ x b, (∃ s, Run p a (initial i aux x) b s) ↔ b = f x

end ShortGCD.Choice
