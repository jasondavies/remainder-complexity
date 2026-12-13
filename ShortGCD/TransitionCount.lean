module

public import ShortGCD.RegisterRecursion
public import ShortGCD.TotalGuess

@[expose] public section

/-! # Exact time for the translation to the two-stack machine

A register execution using `n` instructions (including the halt),
`c` remainders and `d` zero tests corresponds to an execution with
`(k+2)*n + 3*c + 5*d + 1` transitions on the recursive machine.
The type of labels and the program are arbitrary. With a single
body at each call, the estimate also controls every prefix.
-/

namespace ShortGCD.Recursive.Machine

variable {F : Type} {ar : F → ℕ} {B : (f : F) → Set (Expr ar (ar f))}

/-- The transition relation of the two-stack machine, recording both
the number of remainder calls and the total number of transitions. -/
inductive Timed (B : (f : F) → Set (Expr ar (ar f))) :
    State ar → ℕ → ℕ → State ar → Prop
  | refl (s) : Timed B s 0 0 s
  | cons {s t u c d n} : Step B s c t → Timed B t d n u → Timed B s (c+d) (n+1) u

variable {s t u : State ar} {c d n m : ℕ}

namespace Timed

theorem single (h : Step B s c t) : Timed B s c 1 t := by
  simpa using Timed.cons h (.refl t)

theorem trans (h : Timed B s c n t) (h' : Timed B t d m u) :
    Timed B s (c+d) (n+m) u := by
  induction h with
  | refl => simpa using h'
  | cons hs ht ih => simpa [Nat.add_assoc,Nat.succ_add] using Timed.cons hs (ih h')

theorem steps (h : Timed B s c n t) : Steps B s c t := by
  induction h with
  | refl => exact .refl _
  | cons hs _ ih => exact .cons hs ih

theorem calls_le (h : Timed B s c n t) : c ≤ n := by
  induction h with
  | refl => exact le_rfl
  | cons hs _ ih => cases hs <;> omega

theorem of_steps (h : Steps B s c t) : ∃ n, Timed B s c n t := by
  induction h with
  | refl => exact ⟨0,.refl _⟩
  | cons hs _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,.cons hs hn⟩

end Timed

theorem Step.unique (hb : ∀ f, ∃ e, B f = {e}) (h : Step B s c t) (g : Step B s d u) :
    c = d ∧ t = u := by
  cases h with
  | call f r body hm cs vs =>
    generalize he : List.ofFn (fun i => Value.nat (r i)) ++ vs = v at g
    cases g with
    | call _ r' body' hm' _ vs' =>
      obtain ⟨rfl,rfl⟩ := values_append_inj he
      obtain ⟨e,hf⟩ := hb f
      rw [hf,Set.mem_singleton_iff] at hm hm'
      rw [hm,hm']
      exact ⟨rfl,rfl⟩
  | _ => cases g; exact ⟨rfl,rfl⟩

/-- In a deterministic machine every prefix of a terminating run
extends to the same result with exactly the outstanding budget. -/
theorem Timed.complete (hb : ∀ f, ∃ e, B f = {e}) (h : Timed B s c n t)
    (ht : t.control = []) (g : Timed B s d m u) :
    ∃ a b, d+a = c ∧ m+b = n ∧ Timed B u a b t := by
  induction h generalizing d m u with
  | refl =>
    cases g with
    | refl => exact ⟨0,0,rfl,rfl,.refl _⟩
    | cons hs _ => exact (hs.control_ne_nil ht).elim
  | cons hs he ih =>
    cases g with
    | refl => exact ⟨_,_,zero_add _,zero_add _,.cons hs he⟩
    | cons gs gt =>
      obtain ⟨rfl,rfl⟩ := hs.unique hb gs
      obtain ⟨a,b,hc,hn,hr⟩ := ih ht gt
      exact ⟨a,b,by omega,by omega,hr⟩

theorem Timed.prefix (hb : ∀ f, ∃ e, B f = {e}) (h : Timed B s c n t)
    (ht : t.control = []) (g : Timed B s d m u) : m ≤ n ∧ d ≤ c := by
  obtain ⟨_,_,hc,hn,_⟩ := h.complete hb ht g
  omega

theorem timed_arguments {j k} {r : Fin j → ℕ} {args : Fin k → Expr ar j}
    {costs times values : Fin k → ℕ}
    (h : ∀ i cs vs, Timed B ⟨.eval (.mk r (args i)) :: cs, vs⟩ (costs i) (times i)
      ⟨cs, .nat (values i) :: vs⟩) (cs vs) :
    Timed B ⟨arguments r args ++ cs, vs⟩ (∑ i, costs i) (∑ i, times i)
      ⟨cs, List.ofFn (fun i => Value.nat (values i)) ++ vs⟩ := by
  induction k generalizing vs with
  | zero => simpa [arguments] using Timed.refl (B := B) (⟨cs, vs⟩ : State ar)
  | succ k ih =>
    have hlast := h (Fin.last k) (arguments r (fun i => args i.castSucc) ++ cs) vs
    have hrest := ih (args := fun i => args i.castSucc) (times := fun i => times i.castSucc)
      (costs := fun i => costs i.castSucc) (values := fun i => values i.castSucc)
      (fun i => h i.castSucc) (.nat (values (Fin.last k)) :: vs)
    simpa only [arguments, List.cons_append, Fin.sum_univ_castSucc, List.ofFn_succ',
      List.concat_eq_append, List.append_assoc, List.singleton_append, List.nil_append,
      Nat.add_comm] using hlast.trans hrest

end ShortGCD.Recursive.Machine

namespace ShortGCD.Register

open Recursive
open Recursive.Machine (Timed Value State)

variable {k : ℕ} {ι : Type} {P : ι → Line k ι}

def Test.checks : Test k → ℕ
  | .eq0 _ => 1
  | _ => 0

/-- Record exactly the number of nonhalting commands, remainders
and nonconstant tests on one convergent execution. -/
inductive Run (P : ι → Line k ι) : ι × (Fin k → ℕ) → ℕ → ℕ → ℕ → ℕ → Prop
  | halt {l u t z} (hl : P l = .halt t) (hv : t.value u = some z) :
      Run P (l,u) 0 t.calls 0 z
  | assign {l u cs i t l' v j c d z} (hl : P l = .cmds cs)
      (hc : Cmd.assign i t l' ∈ cs) (hv : t.value u = some v)
      (h : Run P (l',Function.update u i v) j c d z) :
      Run P (l,u) (j+1) (t.calls+c) d z
  | branch {l u cs t l' l'' j c d z} (hl : P l = .cmds cs)
      (hc : Cmd.branch t l' l'' ∈ cs)
      (h : Run P (cond (t.value u) l' l'',u) j c d z) :
      Run P (l,u) (j+1) c (t.checks+d) z

variable {l : ι} {u : Fin k → ℕ} {s : ι × (Fin k → ℕ)} {n j c d z : ℕ}

theorem Run.halts (h : Run P s j c d z) : Halts P s c z := by
  induction h with
  | halt hl hv => exact ⟨_,_,_,0,.refl _,hl,hv,(zero_add _).symm⟩
  | assign hl hc hv _ ih => exact halts_cons P (.assign hl hc hv) ih
  | branch hl hc _ ih => simpa only [zero_add] using halts_cons P (.branch hl hc) ih


theorem Trace.run {s' c'} (h : Trace P s c s') (r : Run P s' j c' d z) :
    ∃ j d, Run P s j (c+c') d z := by
  induction h with
  | refl => exact ⟨j,d,by rw [zero_add]; exact r⟩
  | cons hs _ ih =>
    obtain ⟨j,d,h⟩ := ih r
    rw [Nat.add_assoc]
    cases hs with
    | assign hl hc hv => exact ⟨_,_,.assign hl hc hv h⟩
    | branch hl hc => rw [zero_add]; exact ⟨_,_,.branch hl hc h⟩

theorem Halts.run (h : Halts P s c z) : ∃ j d, Run P s j c d z := by
  obtain ⟨f,w,t,b,ht,hl,hv,rfl⟩ := h
  exact ht.run (.halt hl hv)

theorem Run.instructions (h : Run P s j c d z) {w} (ht : All P w n s) : j+1 ≤ n := by
  induction h generalizing n with
  | halt hl hv =>
    cases n with
    | zero => exact False.elim ht
    | succ => omega
  | assign hl hc hv _ ih =>
    cases n with
    | zero => exact False.elim ht
    | succ => exact Nat.succ_le_succ (ih (ht.step (.assign hl hc hv)).1)
  | branch hl hc _ ih =>
    cases n with
    | zero => exact False.elim ht
    | succ => exact Nat.succ_le_succ (ih (ht.step (.branch hl hc)).1)

theorem Run.charge (h : Run P s j c d z) : 3*c+5*d ≤ 5*j+3 := by
  induction h with
  | @halt _ _ t _ _ _ =>
    cases t <;> simp [Term.calls]
  | @assign _ _ _ _ t _ _ _ _ _ _ _ _ _ _ ih =>
    have : t.calls ≤ 1 := by cases t <;> simp [Term.calls]
    omega
  | @branch _ _ _ t _ _ _ _ _ _ _ _ _ ih =>
    have : t.checks ≤ 1 := by cases t <;> simp [Test.checks]
    omega

def waiting (k : ℕ) (l : ι) (u : Fin k → ℕ) : State (arity k ι) :=
  ⟨[.call l],List.ofFn (fun i => Value.nat (u i))⟩

def finalState (k : ℕ) (ι : Type) (z : ℕ) : State (arity k ι) := ⟨[],[.nat z]⟩

theorem timed_term {t : Term k} (hv : t.value u = some z) (cs vs) :
    Timed (compile P) ⟨.eval (.mk u t.toExpr) :: cs, vs⟩ t.calls (1+3*t.calls)
      ⟨cs,.nat z :: vs⟩ := by
  cases t with
  | reg i =>
    simp only [Term.value,Option.some.injEq] at hv
    subst z
    exact .single (.var u i cs vs)
  | rem i j =>
    simp only [Term.value] at hv
    split at hv
    · cases hv
    · rename_i h
      obtain rfl := Option.some.inj hv
      have a := Machine.Step.compRem (B:=compile P) u (.var i) (.var j) cs vs
      have b := Machine.Step.rem (B:=compile P) (u i) (u j) (Nat.pos_of_ne_zero h) cs vs
      exact .cons a (.cons (.var ..) (.cons (.var ..) (.single b)))

theorem timed_head {a : ℕ} {r : Fin a → ℕ} {σ : Fin k → Fin a} :
    Timed (compile P) ⟨[.eval (.mk r (head l σ))], []⟩ 0 (k+1)
      (waiting k l (r ∘ σ)) := by
  have h := Machine.timed_arguments (B:=compile P) (r:=r) (args:=fun i => .var (σ i))
    (values:=r ∘ σ) (costs:=fun _ => 0) (times:=fun _ => 1)
    (fun i cs vs => .single (.var r (σ i) cs vs)) [.call l] []
  simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul,mul_one,List.append_nil] at h
  exact .cons (.compCall ..) h


theorem timed_assign {i : Fin k} {t : Term k} {v} (hv : t.value u = some v) :
    Timed (compile P) ⟨[.eval (.mk u (Cmd.assign i t l).toExpr)], []⟩
      t.calls (k+1+3*t.calls) (waiting k l (Function.update u i v)) := by
  let cs := fun x : Fin k => if x = i then t.calls else 0
  let args : Fin k → RExpr k ι k := fun x => if x = i then t.toExpr else .var x
  have h (x : Fin k) (vs ws) :
      Timed (compile P) ⟨.eval (.mk u (args x)) :: vs, ws⟩ (cs x) (1+3*cs x)
        ⟨vs,.nat (Function.update u i v x) :: ws⟩ := by
    by_cases hx : x = i
    · subst x
      simpa [cs,args] using timed_term (P:=P) hv vs ws
    · simp only [cs,args,ite_eq_right hx,Function.update_of_ne hx]
      exact .single (.var ..)
  have ha := Machine.timed_arguments h [.call l] []
  have hc : ∑ x, cs x = t.calls := by simp [cs]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    mul_one,← Finset.mul_sum,hc,List.append_nil] at ha
  have step := Machine.Step.compCall (B:=compile P) u l args [] []
  simpa only [zero_add,Nat.add_right_comm k 1,waiting,Cmd.toExpr,args] using Timed.cons step ha


theorem timed_jump (P : ι → Line k ι) (l : ι) (u : Fin k → ℕ) :
    Timed (compile P) ⟨[.eval (.mk u (jump l))], []⟩ 0 (k+1) (waiting k l u) :=
  timed_head (σ:=id)

theorem timed_branch (t : Test k) (l r : ι) (u : Fin k → ℕ) :
    Timed (compile P) ⟨[.eval (.mk u (Cmd.branch t l r).toExpr)], []⟩ 0
      (k+1+5*t.checks) (waiting k (cond (t.value u) l r) u) := by
  cases t with
  | tt => exact timed_jump P l u
  | ff => exact timed_jump P r u
  | eq0 i =>
    have h :
        Timed (compile P) ⟨[.branch (.mk u (jump l)) (.mk u (jump r))],
          [.bool (decide (u i = 0))]⟩ 0 (k+1+1) (waiting k (cond (decide (u i = 0)) l r) u) := by
      cases (decide (u i = 0)) with
      | true => exact .cons (.branchTrue ..) (timed_jump P l u)
      | false => exact .cons (.branchFalse ..) (timed_jump P r u)
    exact .cons (.compZero ..) (.cons (.compTest ..)
      (.cons (.var ..) (.cons (.eq0 ..) h)))

theorem timed_enter {e : RExpr k ι k} (h : e ∈ compile P l) (u : Fin k → ℕ) :
    Machine.Step (compile P) (waiting k l u) 0 ⟨[.eval (.mk u e)], []⟩ := by
  simpa [waiting] using Machine.Step.call l u e h [] []

theorem Run.body (h : Run P s j c d z) :
    Timed (compile P) (waiting k s.1 s.2) c ((k+2)*j+3*c+5*d+2) (finalState k ι z) := by
  induction h with
  | @halt l u t z hl hv =>
    have he : t.toExpr ∈ compile P l := by simp [compile,hl]
    have hh := Timed.cons (timed_enter he u) (timed_term hv [] [])
    simpa [finalState,add_comm 1] using hh
  | @assign l u cs i t l' v j c d z hl hc hv h ih =>
    have he : (Cmd.assign i t l').toExpr ∈ compile P l := by
      simp only [compile,hl]
      exact ⟨_,hc,rfl⟩
    have hh := Timed.cons (timed_enter he u) ((timed_assign hv).trans ih)
    rw [zero_add] at hh
    rw [show (k+2)*(j+1)+3*(t.calls+c)+5*d+2 =
        (k+1+3*t.calls+((k+2)*j+3*c+5*d+2))+1 by ring]
    exact hh
  | @branch l u cs t l' l'' j c d z hl hc h ih =>
    have he : (Cmd.branch t l' l'').toExpr ∈ compile P l := by
      simp only [compile,hl]
      exact ⟨_,hc,rfl⟩
    have hh := Timed.cons (timed_enter he u) ((timed_branch t l' l'' u).trans ih)
    rw [zero_add,zero_add] at hh
    rw [show (k+2)*(j+1)+3*c+5*(t.checks+d)+2 =
        (k+1+5*t.checks+((k+2)*j+3*c+5*d+2))+1 by ring]
    exact hh


/-- Each register line needs k arguments and two transitions for
the internal call. A remainder in place of a variable costs three
additional transitions. A conditional with a zero test costs five.
The final one is the return of a variable. -/
theorem Run.timing {a : ℕ} {r : Fin a → ℕ} {σ : Fin k → Fin a}
    (h : Run P (l,r ∘ σ) j c d z) :
    Timed (compile P) ⟨[.eval (.mk r (head l σ))], []⟩ c
      ((k+2)*(j+1)+3*c+5*d+1) (finalState k ι z) := by
  have ht := (timed_head (P:=P) (l:=l) (r:=r) (σ:=σ)).trans h.body
  rw [zero_add] at ht
  rw [show (k+2)*(j+1)+3*c+5*d+1 = k+1+((k+2)*j+3*c+5*d+2) by ring]
  exact ht

theorem Run.time_le (h : Run P s j c d z) {w} (ht : All P w n s) :
    (k+2)*(j+1)+3*c+5*d+1 ≤ (k+7)*n := by
  have hu := Nat.mul_le_mul_left (k+7) (h.instructions ht)
  apply le_trans _ hu
  have hh := h.charge
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem Halts.timed {a : ℕ} {r : Fin a → ℕ} {σ : Fin k → Fin a}
    (h : Halts P (l,r ∘ σ) c z) (ht : All P z n (l,r ∘ σ)) :
    ∃ m ≤ (k+7)*n, Timed (compile P) ⟨[.eval (.mk r (head l σ))], []⟩ c m
       (finalState k ι z) := by
  obtain ⟨j,d,hr⟩ := h.run
  exact ⟨_,hr.time_le ht,hr.timing⟩

end ShortGCD.Register
