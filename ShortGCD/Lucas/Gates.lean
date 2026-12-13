module

public import ShortGCD.Lucas.Search
public import ShortGCD.Deterministic.Meters

@[expose] public section

/-! # Straight-line remainder expressions for the Lucas search

These are ordinary deterministic data expressions. In particular
comparison and equality expand into zero tests and remainders.
-/

namespace ShortGCD.Lucas

open Deterministic

namespace Gates

variable {c g i j k m n r s t x y z : ℕ}

variable {I : Type}

abbrev Wires (I : Type) := Form I × Form I

def read (s : I → ℕ) (a : Wires I) := ((a.1.eval s),(a.2.eval s))

def mux (z : Form I) (a b : Wires I) : Wires I :=
  (.mux z a.1 b.1,.mux z a.2 b.2)

def turnF (a : Wires I) : Wires I := mux a.2 a (a.2,.mod a.1 a.2)

def firstF (a p : Wires I) : Wires I := mux p.2 p a

def startF (a : Wires I) : Wires I := firstF a (turnF^[10] a)

def jumpF (a p : Wires I) : Wires I :=
  let z := Form.mod p.1 (.mod a.1 p.1)
  (z,.mod (.mod a.2 p.1) z)

def acceptF (a p : Wires I) (yes no : Form I) : Form I :=
  .le (.mod a.1 p.1) p.2 no (.le p.2 (.mod a.2 p.1) no (.mux (jumpF a p).2 no yes))

def advanceF (a b d e : Wires I) (yes no : Form I) : Form I :=
  let w := jumpF b e
  acceptF b e (acceptF a e (acceptF e w (acceptF d w yes no) no) no) no

def backF (z y : Form I) : Form I := .mux (.mod z y) y (.mod z y)

def projectF (a : Wires I) (z : Form I) : Form I :=
  let x := Form.mod a.1 z
  let y := Form.mod a.2 z
  .mux y (.mux x z (backF z x)) (.le x y (backF z y) y)

def shrinkF (a d : Wires I) (z : Form I) : Form I :=
  let x := projectF a z
  let y := projectF d z
  .le x y x y

def reduceF (a d : Wires I) (z : Form I) := shrinkF a d z
def finishF (a : Wires I) (z : Form I) :=
  reduceF a (turnF^[3] a) (reduceF a (turnF^[6] a) z)

variable (s : I → ℕ) (a b d e : Wires I) (z y : Form I)

lemma eval_mux : read s (mux z a b) = if z.eval s = 0 then read s a else read s b := by
  simp only [mux,read,Form.eval]
  split <;> rfl

lemma eval_turn : read s (turnF a) = turn (read s a) := by
  rw [turnF,eval_mux,turn]
  rfl

lemma eval_skip (i : ℕ) : read s (turnF^[i] a) = turn^[i] (read s a) :=
  Function.Semiconj.iterate_right (f:=read s) (ga:=turnF) (gb:=turn) (eval_turn s) i a

lemma eval_first : read s (firstF a b) =
    if (read s b).2 = 0 then read s b else read s a := eval_mux s b a b.2

lemma eval_start : read s (startF a) = start (read s a) := by
  rw [startF,eval_first,eval_skip]
  rfl

lemma eval_jump : read s (jumpF a b) = jump (read s a) (read s b) := by
  simp only [jumpF,jump,read,Form.eval]

instance (p q : Pair) : Decidable (Accept p q) := by unfold Accept; infer_instance
instance (p q u v : Pair) : Decidable (Advance p q u v) := by unfold Advance; infer_instance

private lemma checks (x y q w t f : ℕ) :
    (if x ≤ q then f else if q ≤ y then f else if w = 0 then f else t) =
    (if q < x ∧ y < q ∧ 0 < w then t else f) := by
  split_ifs <;> omega

lemma eval_accept : (acceptF a b z y).eval s =
    if Accept (read s a) (read s b) then z.eval s else y.eval s := by
  have hj := congrArg Prod.snd (eval_jump s a b)
  simp only [read] at hj
  simp only [acceptF,Form.eval_le,Form.eval,read,hj]
  exact checks _ _ _ _ _ _

lemma eval_advance : (advanceF a b d e z y).eval s =
    if Advance (read s a) (read s b) (read s d) (read s e) then z.eval s else y.eval s := by
  simp only [advanceF,eval_accept,eval_jump,Advance,ite_and]

lemma eval_project : (projectF a z).eval s = project (z.eval s) (read s a).1 (read s a).2 := by
  simp only [projectF,backF,Form.eval,Form.eval_le,project,read,choose,back]
  simp only [← not_le,ite_not]
  rfl

lemma eval_shrink : (shrinkF a d z).eval s =
    shrink (read s a).1 (read s a).2 (read s d).1 (read s d).2 (z.eval s) := by
  simp only [shrinkF,Form.eval_le,eval_project,shrink,min_def]

lemma eval_reduce : (reduceF a d z).eval s = reduce (read s a) (read s d) (z.eval s) :=
  eval_shrink s a d z

lemma eval_finish : (finishF a z).eval s = finish (read s a) (z.eval s) := by
  rw [finishF,eval_reduce,eval_skip,eval_reduce,eval_skip,finish]

end Gates
end ShortGCD.Lucas
