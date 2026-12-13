module

public import ShortGCD.Lucas.Gates

@[expose] public section

/-! # A deterministic fixed-register accelerator for repeated quotients

The nine data entries of the search are simultaneous assignments.
Additional scratch space for their fixed expressions is supplied
by the compiler. The enclosing gcd computation will check every
proposed output.
-/

namespace ShortGCD.Lucas

open Deterministic Gates

namespace Circuit

variable {c g i j k m n r s t x y z : ℕ}

inductive Reg
  | a (i : Bool)
  | b (i : Bool)
  | d (i : Bool)
  | e (i : Bool)
  | z
  deriving Fintype

def pack {α : Type} (a b d e : α × α) (z : α) : Reg → α
  | .a i => if i then a.2 else a.1
  | .b i => if i then b.2 else b.1
  | .d i => if i then d.2 else d.1
  | .e i => if i then e.2 else e.1
  | .z => z

def wires (r : Bool → Reg) : Wires Reg := (.get (r false),.get (r true))

variable {I : Type}

def values (s : I → ℕ) (f : Reg → Form I) : Reg → ℕ := fun i => (f i).eval s

lemma values_pack (s : I → ℕ) (a b d e : Wires I) (z : Form I) :
    values s (pack a b d e z) = pack (read s a) (read s b) (read s d) (read s e) (z.eval s) := by
  ext r
  cases r with
  | z => rfl
  | _ i => cases i <;> rfl

def beginF (a : Wires I) :=
  pack (startF a) (turnF^[2] a) (turnF^[4] a) (turnF^[6] a) (Form.mod a.1 a.1)

def stopF (a d : Wires I) (z : Form I) : Form I :=
  .mux a.2 a.2 (.mux z a.2 (.same (turnF^[4] a).1 d.1 (.mod z z) z))

def outF (a d : Wires I) (z : Form I) : Form I :=
  .mux a.2 a.1 (finishF a (reduceF a d z))

def moveF (a b d e : Wires I) (z : Form I) (i : Reg) : Form I :=
  .mux z
    (advanceF a b d e (pack a d e (jumpF b e) z i) (pack a b d e (jumpF b e).1 i))
    (pack d b e (jumpF a d) (reduceF a e z) i)

variable (s : I → ℕ) (a b d e : Wires I) (z : Form I)

lemma eval_begin : values s (beginF a) =
    pack (start (read s a)) (turn^[2] (read s a)) (turn^[4] (read s a)) (turn^[6] (read s a)) 0 := by
  rw [beginF,values_pack,eval_start,eval_skip,eval_skip,eval_skip,Form.eval,Nat.mod_self]

lemma eval_stop : (stopF a d z).eval s =
    if (read s a).2 = 0 then (read s a).2 else if z.eval s = 0 then (read s a).2 else
      if (turn^[4] (read s a)).1 = (read s d).1 then 0 else z.eval s := by
  have ht := congrArg Prod.fst (eval_skip s a 4)
  change (turnF^[4] a).1.eval s = _ at ht
  rw [stopF,Form.eval,Form.eval,Form.eval_same,ht,Form.eval,Nat.mod_self]
  rfl

lemma eval_out : (outF a d z).eval s =
    if (read s a).2 = 0 then (read s a).1 else finish (read s a) (reduce (read s a) (read s d) (z.eval s)) := by
  rw [outF,Form.eval,eval_finish,eval_reduce]
  rfl

lemma eval_move : values s (moveF a b d e z) =
    let A := read s a
    let B := read s b
    let D := read s d
    let E := read s e
    if z.eval s = 0 then
      if Advance A B D E then pack A D E (jump B E) (z.eval s) else pack A B D E (jump B E).1
    else pack D B E (jump A D) (reduce A E (z.eval s)) := by
  funext i
  change (moveF a b d e z i).eval s = _
  rw [moveF,Form.eval,eval_advance]
  simp only [ite_apply]
  have hv (a b d e : Wires I) (x : Form I) :
      (pack a b d e x i).eval s = pack (read s a) (read s b) (read s d) (read s e) (x.eval s) i :=
    congrFun (values_pack s a b d e x) i
  have hj := congrArg Prod.fst (eval_jump s b e)
  change (jumpF b e).1.eval s = _ at hj
  rw [hv,hv,hv,eval_jump,eval_jump,eval_reduce,hj]

def loop : Deterministic.Cycle Reg where
  init := beginF (.get false,.get true)
  done := stopF (wires .a) (wires .d) (.get .z)
  read := outF (wires .a) (wires .e) (.get .z)
  step := moveF (wires .a) (wires .b) (wires .d) (wires .e) (.get .z)


section

variable (A B D E : Pair) (Z : ℕ)

lemma boot :
    loop.boot A.1 A.2 = pack (start A) (turn^[2] A) (turn^[4] A) (turn^[6] A) 0 :=
  eval_begin (Cycle.input A.1 A.2) (.get false,.get true)

lemma done : loop.done.eval (pack A B D E Z) =
    if A.2 = 0 then A.2 else if Z = 0 then A.2 else
      if (turn^[4] A).1 = D.1 then 0 else Z :=
  eval_stop (pack A B D E Z) (wires .a) (wires .d) (.get .z)

lemma out : loop.read.eval (pack A B D E Z) =
    if A.2 = 0 then A.1 else finish A (reduce A E Z) :=
  eval_out (pack A B D E Z) (wires .a) (wires .e) (.get .z)

lemma next : loop.next (pack A B D E Z) =
    if Z = 0 then
      if Advance A B D E then pack A D E (jump B E) Z else pack A B D E (jump B E).1
    else pack D B E (jump A D) (reduce A E Z) :=
  eval_move (pack A B D E Z) (wires .a) (wires .b) (wires .d) (wires .e) (.get .z)

end

theorem simulate {z t g : ℕ} {a b d e : Pair} (h : Run a b d e z t g) :
    loop.Finishes (pack a b d e z) t g := by
  induction h with
  | early h =>
    exact .stop (by rw [done,ite_eq_left h,h]) (by rw [out,ite_eq_left h])
  | last h hp he =>
    exact .stop (by rw [done,ite_eq_right h,ite_eq_right hp.ne',ite_eq_left he])
      (by rw [out,ite_eq_right h])
  | rise h hp he _ ih =>
    apply Cycle.Finishes.more
    · rw [done,ite_eq_right h,ite_eq_right hp.ne',ite_eq_right he]
      exact hp.ne'
    rw [next,ite_eq_right hp.ne']
    exact ih
  | pivot h he _ ih =>
    apply Cycle.Finishes.more
    · rw [done,ite_eq_right h,ite_eq_left rfl]; exact h
    rw [next,ite_eq_left rfl,ite_eq_right he]
    exact ih
  | down h he _ ih =>
    apply Cycle.Finishes.more
    · rw [done,ite_eq_right h,ite_eq_left rfl]; exact h
    rw [next,ite_eq_left rfl,ite_eq_left he]
    exact ih

theorem returns (hc : 0 < c) (hn : 0 < n) :
    ∃ t, t ≤ 4*(Nat.log 2 n+1) ∧ loop.Returns (U c n) (U c (n-1)) t 1 := by
  obtain ⟨t,ht,hr⟩ := search hc hn
  refine ⟨t,ht,?_⟩
  change loop.Returns (pair c n).1 (pair c n).2 t 1
  rw [Cycle.Returns,boot]
  exact simulate hr

end Circuit
end ShortGCD.Lucas
