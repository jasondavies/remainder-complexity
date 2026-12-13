module

public import ShortGCD.Residues.Schedule
public import ShortGCD.RegisterEuclid
public import ShortGCD.TransitionCount

@[expose] public section

/-! # A finite deterministic program for a given generation plan

On a zero divisor, fall back to Euclid on the original inputs.
A completed plan leaves the first remainder `r`, the second input
`b` and a candidate `c`. In place of two fallible checks, compute
`gcd(b,gcd(r,c))`. When `c` is the answer, each inner loop takes
exactly one division.
-/

namespace ShortGCD.Residues.Plan
open Finset Register TotalGuess

variable {k a b c r z n m : ℕ} {p q : Plan k}

def nodes : Plan k → Finset (Plan k)
  | .last i j => {.last i j}
  | .more i j d t => insert (.more i j d t) t.nodes

lemma self (p : Plan k) : p ∈ p.nodes := by cases p <;> simp [nodes]

lemma closed (h : q ∈ p.nodes) : q.nodes ⊆ p.nodes := by
  induction p with
  | last => simp [nodes] at h; rw [h]
  | more i j d p ih =>
    rw [nodes] at h
    rcases mem_insert.mp h with rfl|h
    · exact Subset.refl _
    · exact (ih h).trans (subset_insert ..)

abbrev Node (p : Plan k) := {q // q ∈ p.nodes}

def addr (p q : Plan k) : p.Node := if h : q ∈ p.nodes then ⟨q,h⟩ else ⟨p,p.self⟩

lemma addr_val (h : q ∈ p.nodes) : (p.addr q).val = q := by simp [addr,h]

inductive Label (k : ℕ) (ι : Type)
  | begin
  | first
  | guard (q : ι)
  | write (q : ι)
  | test (u : Bool) (i j : Slot k)
  | step (u : Bool) (i j : Slot k)
  | out (i : Slot k)
  deriving Fintype

abbrev PC (p : Plan k) := Label k p.Node

def finish (p : Plan k) (u : Bool) (i : Slot k) : p.PC :=
  if u then .out i else .step true 1 i

def dest : Plan k → Slot k
  | .last .. => 0
  | .more _ _ d _ => d

def after (p : Plan k) : Plan k → p.PC
  | .last .. => .test false 2 0
  | .more _ _ _ t => .guard (p.addr t)

def table (p : Plan k) : p.PC → Line (k+3) p.PC
  | .begin => .cmds [.branch (.eq0 1) (.out 0) .first]
  | .first => .cmds [.assign 2 (.rem 0 1) (.guard (p.addr p))]
  | .guard q => .cmds [.branch (.eq0 q.val.right) (.test true 0 1) (.write q)]
  | .write q => .cmds [.assign q.val.dest (.rem q.val.left q.val.right) (p.after q.val)]
  | .test u i j => .cmds [.branch (.eq0 j) (p.finish u i) (.step u i j)]
  | .step u i j => .cmds [.assign i (.rem i j) (.test u j i)]
  | .out i => .halt (.reg i)

def loop (p : Plan k) (u : Bool) : Register.Euclid p.table where
  test := .test u
  step := .step u
  exit := p.finish u
  at_test _ _ := rfl
  at_step _ _ := rfl

noncomputable def program (p : Plan k) := ofLabels p.table .begin

theorem single (p : Plan k) : p.program.Deterministic := by
  apply deterministic_labels
  intro l
  cases l <;> simp [table,Single]

def credit : p.PC → ℕ
  | .first | .write .. | .step .. => 1
  | _ => 0

lemma no_credit (p q : Plan k) : credit (p:=p) (p.after q) = 0 := by
  cases q <;> rfl

lemma spaced {s : p.PC × Store k} (h : Run p.table s n c m z) :
    2*c ≤ n + credit (p:=p) s.1 := by
  induction h with
  | @halt l u t z hl hv =>
    cases l <;> simp [table] at hl
    subst t
    simp [Term.calls]
  | @assign l u cs i t l' v n c d z hl hc hv hr ih =>
    have he : credit (p:=p) l = 1 ∧ credit (p:=p) l' = 0 := by
      cases l <;> simp [table] at hl <;> subst cs <;> simp at hc <;>
        rcases hc with ⟨rfl,rfl,rfl⟩ <;> exact ⟨rfl,by first | rfl | apply no_credit⟩
    have : t.calls ≤ 1 := by cases t <;> simp [Term.calls]
    simp only [he.1,he.2] at ih ⊢
    omega
  | @branch l u cs t l' l'' n c d z hl hc hr ih =>
    have hu (l : p.PC) : credit (p:=p) l ≤ 1 := by cases l <;> simp [credit]
    have := hu (cond (t.value u) l' l'')
    dsimp only at ih ⊢
    omega

theorem fallback (p : Plan k) (u : Store k) :
    All p.table (Nat.gcd (u 0) (u 1)) (2*divisions (u 0) (u 1)+1+1)
      (.test true 0 1,u) :=
  ((p.loop true).run u 0 1 (by simp) (fun _ _ _ he _ => All.halt rfl he)).1

def cost (b r c : ℕ) :=
  2*divisions r c + (2*divisions b (Nat.gcd r c) + 1) + 1

lemma cheap (hr : 0 < c) (hrc : c ∣ r) (hbc : c ∣ b) : cost b r c = 6 := by
  rw [cost,Nat.gcd_eq_right hrc,divisions_step _ hr.ne',Nat.mod_eq_zero_of_dvd hrc,
    divisions_zero,divisions_step _ hr.ne',Nat.mod_eq_zero_of_dvd hbc,divisions_zero]

lemma ne20 : (2 : Slot k) ≠ 0 := fun e => (by decide : (2:ℕ) ≠ 0) (congrArg Fin.val e)

lemma ne12 : (1 : Slot k) ≠ 2 := fun e => (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val e)

lemma verify (p : Plan k) (u : Store k) (hp : 0 < u 2) :
    All p.table (Nat.gcd (u 1) (Nat.gcd (u 2) (u 0))) (cost (u 1) (u 2) (u 0))
      (.test false 2 0,u) := by
  unfold cost
  apply ((p.loop false).run u 2 0 ne20 ?_).1
  intro v i hi hv he
  have hw := he 1 ne12 (by simp)
  have hn : (1 : Slot k) ≠ i := by rcases hi with rfl|rfl <;> simp [ne12]
  have hg : 0 < v i := hv.symm ▸ Nat.gcd_pos_of_pos_left _ hp
  rw [← hv,← hw]
  exact ((p.loop true).run v 1 i hn (m:=1) (fun _ _ _ he _ => All.halt rfl he)).2 hg.ne'


lemma preserved (u : Store k) (h : u 2 = u 0%u 1) (hc : Nat.gcd (u 0) (u 1) ∣ c) :
    Nat.gcd (u 1) (Nat.gcd (u 2) c) = Nat.gcd (u 0) (u 1) := by
  rw [← Nat.gcd_assoc,h,gcd_step,Nat.gcd_eq_left hc]

lemma ended (p : Plan k) {u : Store k} (hr : u 2 = u 0 % u 1) (hp : 0 < u 2)
    (hc : Nat.gcd (u 0) (u 1) ∣ c) :
    All p.table (Nat.gcd (u 0) (u 1)) (cost (u 1) (u 2) c)
      (.test false 2 0,Function.update u 0 c) := by
  have h1 : (1 : Slot k) ≠ 0 := by simp
  simpa only [Function.update_of_ne ne20,Function.update_of_ne h1,Function.update_self,
    preserved u hr hc] using p.verify (Function.update u 0 c) (by
      rw [Function.update_of_ne ne20]; exact hp)

lemma fail (h : q ∈ p.nodes) {u : Store k} (hz : u q.right = 0) :
    All p.table (Nat.gcd (u 0) (u 1)) (2*divisions (u 0) (u 1)+1+1+1)
      (.guard (p.addr q),u) := by
  apply All.test rfl
  rw [addr_val h,ite_eq_left hz]
  exact p.fallback u

lemma go (h : q ∈ p.nodes) {u : Store k} (hz : u q.right ≠ 0)
    (ht : All p.table z n (p.after q,Function.update u q.dest (u q.left % u q.right))) :
    All p.table z (n+2) (.guard (p.addr q),u) := by
  apply All.test rfl
  rw [addr_val h,ite_eq_right hz]
  apply All.rem rfl
  · rwa [addr_val h]
  · rw [addr_val h]
    exact ht

end ShortGCD.Residues.Plan
