module

public import ShortGCD.Lucas.Gates
public import ShortGCD.Deterministic.Combine

@[expose] public section

/-! # Restarting on Euclidean suffixes with a fixed number of registers

Start a fresh copy of a search at positions d = 0,1,3,7,... and
give it d+1 passes. Replay the first d Euclidean divisions to tell
when the pass budget ends. A separate walk keeps advancing on
every tick and supplies the next starting pair.
-/

namespace ShortGCD.Lucas

open Gates Deterministic

namespace Restart

variable {c g i j k m n r s t x y z : ℕ}

variable {I : Type}

inductive Slot (I : Type)
  | original (i : Bool)
  | walk (i : Bool)
  | mark (i : Bool)
  | goal
  | cell (i : I)
  deriving Fintype

def pack {α : Type} (a x y : α × α) (b : α) (u : I → α) : Slot I → α
  | .original i => if i then a.2 else a.1
  | .walk i => if i then x.2 else x.1
  | .mark i => if i then y.2 else y.1
  | .goal => b
  | .cell i => u i

def wires (f : Bool → Slot I) : Wires (Slot I) := (.get (f false),.get (f true))
def current (s : Slot I → ℕ) := (s (.walk false),s (.walk true))

variable (P : Deterministic.Cycle I)

def fresh {J : Type} (a x : Wires J) (i : Slot I) :=
  pack a x a x.2 (fun j => (P.init j).subst (fun b => if b then x.2 else x.1)) i

def candidate (x : Wires (Slot I)) : Form (Slot I) :=
  .mux x.2 x.1 (P.read.subst (fun j => .get (.cell j)))

def advance (a x y : Wires (Slot I)) (i : Slot I) : Form (Slot I) :=
  .same y.2 (.get .goal) (fresh P a (turnF x) i)
    (pack a (turnF x) (turnF y) (.get .goal)
      (fun j => (P.step j).subst (fun l => .get (.cell l))) i)

def delay : Deterministic.Cycle (Slot I) where
  init := fresh P (.get false,.get true) (.get false,.get true)
  done := .get (.walk true)
  read := candidate P (wires .walk)
  step := advance P (wires .original) (wires .walk) (wires .mark)

def beginAt (a x : Pair) := pack a x a x.2 (P.boot x.1 x.2)

lemma eval_fresh {J : Type} (s : J → ℕ) (a x : Wires J) (i : Slot I) :
    (fresh P a x i).eval s = beginAt P (read s a) (read s x) i := by
  cases i with
  | goal => rfl
  | cell j =>
    simp only [fresh,pack,Form.eval_subst,beginAt,Cycle.boot]
    have he : (fun i : Bool => (if i then x.2 else x.1).eval s) =
        Cycle.input (read s x).1 (read s x).2 := by ext i; cases i <;> rfl
    rw [he]
  | _ j => cases j <;> rfl

lemma boot (a : Pair) : (delay P).boot a.1 a.2 = beginAt P a a :=
  funext (eval_fresh P (Cycle.input a.1 a.2) (.get false,.get true) (.get false,.get true))

lemma read_pack (a x y : Pair) (b : ℕ) (u : I → ℕ) :
    (delay P).read.eval (pack a x y b u) = if x.2 = 0 then x.1 else P.read.eval u := by
  simp only [delay,candidate,Form.eval,Form.eval_subst]
  rfl

lemma eval_advance (s : Slot I → ℕ) (a x y : Wires (Slot I)) (i : Slot I) :
    (advance P a x y i).eval s =
      if (read s y).2 = s .goal then beginAt P (read s a) (turn (read s x)) i
      else pack (read s a) (turn (read s x)) (turn (read s y)) (s .goal)
        (P.next (fun j => s (.cell j))) i := by
  rw [advance,Form.eval_same,eval_fresh,eval_turn]
  change (if (read s y).2 = s .goal then _ else _) = _
  split
  · rfl
  rw [← eval_turn s x,← eval_turn s y]
  cases i with
  | goal => rfl
  | cell j => exact Form.eval_subst s (fun l => .get (.cell l)) (P.step j)
  | _ j => cases j <;> rfl

lemma next_pack (a x y : Pair) (b : ℕ) (u : I → ℕ) :
    (delay P).next (pack a x y b u) =
      if y.2 = b then beginAt P a (turn x)
      else pack a (turn x) (turn y) b (P.next u) := by
  ext i
  rw [ite_apply]
  exact eval_advance P (pack a x y b u) (wires .original) (wires .walk) (wires .mark) i

lemma current_next (s : Slot I → ℕ) : current ((delay P).next s) = turn (current s) := by
  unfold current Deterministic.Cycle.next
  simp only [delay,eval_advance]
  split <;> rfl

lemma exhausted (s : Slot I → ℕ) (h : (current s).2 = 0) :
    (delay P).read.eval s = (current s).1 := by
  simp only [delay,candidate,Form.eval]
  exact ite_eq_left h


variable {a : Pair} {d : ℕ}

lemma second (a : Pair) : Antitone fun i => (turn^[i] a).2 := by
  apply antitone_nat_of_succ_le
  intro i
  rw [Function.iterate_succ_apply',turn]
  split
  · exact le_rfl
  next h => exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).le

lemma before (hp : 0 < (turn^[d] a).2) (hi : i < d) :
    (turn^[i] a).2 ≠ (turn^[d] a).2 := by
  have hv := hp.trans_le (second a hi.le)
  have he : (turn^[i+1] a).2 < (turn^[i] a).2 := by
    rw [Function.iterate_succ_apply',turn,ite_eq_right hv.ne']
    exact Nat.mod_lt _ hv
  exact ((second a hi).trans_lt he).ne'

def state (a : Pair) (i : ℕ) := (delay P).next^[i] ((delay P).boot a.1 a.2)

lemma state_succ (a : Pair) (i : ℕ) : state P a (i+1) = (delay P).next (state P a i) :=
  Function.iterate_succ_apply' ..

lemma walk (a : Pair) (i : ℕ) : current (state P a i) = turn^[i] a := by
  induction i with
  | zero => rw [state,Function.iterate_zero_apply,boot]; rfl
  | succ i ih => rw [state_succ,current_next,ih,Function.iterate_succ_apply']

lemma within (hp : 0 < (turn^[d] a).2) (hs : state P a d = beginAt P a (turn^[d] a))
    (hi : i ≤ d) :
    state P a (d+i) =
      pack a (turn^[d+i] a) (turn^[i] a) (turn^[d] a).2
        (P.next^[i] (P.boot (turn^[d] a).1 (turn^[d] a).2)) := by
  induction i with
  | zero => exact hs
  | succ i ih =>
    rw [← add_assoc,state_succ,ih (by omega),next_pack,ite_eq_right (before hp hi)]
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply']

lemma starts (h : ℕ) (hp : 0 < (turn^[2^h-1] a).2) :
    state P a (2^h-1) = beginAt P a (turn^[2^h-1] a) := by
  induction h with
  | zero => exact boot P a
  | succ h ih =>
    let d := 2^h-1
    have he : 2^(h+1)-1 = d+d+1 := by
      have hh : 0 < 2^h := by positivity
      unfold d
      rw [pow_succ]
      omega
    rw [he] at hp ⊢
    have ht := hp.trans_le (second a (show d ≤ d+d+1 by omega))
    rw [state_succ,within P ht (ih ht) le_rfl,next_pack,ite_eq_left rfl,Function.iterate_succ_apply']


/-- A sufficient condition for success. At every Euclidean position
past m (until exhaustion) the specialized search can find the gcd
in at most m passes. The program is not supplied with m. -/
theorem schedule (hm : 0 < m)
    (hs : ∀ d ≥ m, 0 < (turn^[d] a).2 →
      ∃ j ≤ m, P.Returns (turn^[d] a).1 (turn^[d] a).2 j (Nat.gcd a.1 a.2)) :
    (delay P).Hit ((delay P).boot a.1 a.2) (3*m) (Nat.gcd a.1 a.2) := by
  let h := Nat.log 2 m+1
  let d := 2^h-1
  have hl : m ≤ d := Nat.le_sub_one_of_lt (Nat.lt_pow_succ_log_self (by decide) m)
  have hu : d ≤ 2*m := by
    have := Nat.pow_log_le_self 2 hm.ne'
    unfold d h
    rw [pow_succ]
    omega
  have hg (i : ℕ) (hi : (turn^[i] a).2 = 0) :
      (delay P).read.eval (state P a i) = Nat.gcd a.1 a.2 := by
    rw [exhausted _ _ (by rw [walk,hi]),walk,← turns_gcd a i,hi,Nat.gcd_zero_right]
  by_cases hd : (turn^[d] a).2 = 0
  · exact ⟨d,by omega,hg d hd⟩
  have hp := Nat.pos_of_ne_zero hd
  obtain ⟨t,ht,hr⟩ := hs d hl hp
  obtain ⟨i,hi,he⟩ := Cycle.Finishes.hit hr
  refine ⟨d+i,by omega,?_⟩
  by_cases hw : (turn^[d+i] a).2 = 0
  · exact hg _ hw
  change (delay P).read.eval (state P a (d+i)) = _
  rw [within P hp (starts P h hp) (by omega : i ≤ d),read_pack,ite_eq_right hw]
  exact he

end Restart
end ShortGCD.Lucas
