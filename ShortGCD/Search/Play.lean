module

public import ShortGCD.Deterministic.Blocks

@[expose] public section

/-! # Exact call costs for finite blocks

The existing compiler from blocks to register programs bounds
total time. Here we also want the exact number of remainders,
since the other instructions are free in the search problem.
-/

namespace ShortGCD.Search
open Register Deterministic Deterministic.Block
open Finset Function
open scoped Classical

inductive Play (body : Block) : Block → Tape → ℕ → ℕ → Prop
  | ret (i s) : Play body (.ret i) s 0 (s i)
  | again {s c z} : Play body body s c z → Play body .again s c z
  | copy {i j t s c z} : Play body t (update s i (s j)) c z →
      Play body (.copy i j t) s c z
  | mod {i j k t s c z} : 0 < s k → Play body t (update s i (s j % s k)) c z →
      Play body (.mod i j k t) s (c+1) z
  | yes {i t u s c z} : s i = 0 → Play body t s c z → Play body (.test i t u) s c z
  | no {i t u s c z} : s i ≠ 0 → Play body u s c z → Play body (.test i t u) s c z

namespace Play

variable {k c d z : ℕ} {ι : Type} {P : ι → Line k ι} {a b : ι × (Fin k → ℕ)}
variable {L : Layout} {t : Block} {s : Tape}

lemma before (h : Step P a d b) (q : Halts P b c z) : Halts P a (d+c) z := by
  obtain ⟨l,u,r,n,ht,hl,hv,rfl⟩ := q
  exact ⟨l,u,r,_,.cons h ht,hl,hv,(Nat.add_assoc ..).symm⟩

lemma branch {l l' l'' : ι} {v : Fin k → ℕ} {t : Test k}
    (hl : P l = .cmds [.branch t l' l''])
    (hq : Halts P (cond (t.value v) l' l'',v) c z) : Halts P (l,v) c z := by
  simpa using before (Step.branch hl (List.mem_singleton_self _)) hq

lemma compile (h : Play L.body t s c z) (ht : t ∈ L.all) (hw : t.high < L.width) :
    Halts L.line (L.addr t,L.load s) c z := by
  induction h with
  | ret i s =>
    refine ⟨_,_,.reg (L.reg i),0,.refl _,?_,?_,rfl⟩
    · rw [Layout.line,Layout.addr_val ht]
    · change some (s (L.reg i).val) = some (s i)
      rw [Layout.reg_val (show i < L.width from hw)]
  | again _ ih =>
    have hb : L.body ∈ L.all := mem_union_right _ (self_mem _)
    have hL : L.addr L.body = L.restart := Subtype.ext (Layout.addr_val hb)
    have hv : L.body.high < L.width := by unfold Layout.width; omega
    have e := ih hb hv
    rw [hL] at e
    apply branch (show L.line (L.addr .again) =
      .cmds [.branch .tt L.restart L.restart] by rw [Layout.line,Layout.addr_val ht])
    exact e
  | @copy i j t s c z _ ih =>
    rw [high] at hw
    have hi : i < L.width := by omega
    have hj : L.load s (L.reg j) = s j := congrArg s (Layout.reg_val (by omega : j < L.width))
    have hl : L.line (L.addr (.copy i j t)) =
        .cmds [.assign (L.reg i) (.reg (L.reg j)) (L.addr t)] := by
      rw [Layout.line,Layout.addr_val ht]
    have step := Step.assign (u := L.load s) hl (List.mem_singleton_self _)
      (show (Term.reg (L.reg j)).value (L.load s) = some (s j) from congrArg some hj)
    rw [Layout.load_update hi] at step
    simpa only [Term.calls,zero_add] using
      before step (ih (Layout.sub ht (by simp [nodes,self_mem])) (by omega))
  | @mod i j k t s c z hp _ ih =>
    rw [high] at hw
    have hi : i < L.width := by omega
    have hj : L.load s (L.reg j) = s j := congrArg s (Layout.reg_val (by omega : j < L.width))
    have hk : L.load s (L.reg k) = s k := congrArg s (Layout.reg_val (by omega : k < L.width))
    have hl : L.line (L.addr (.mod i j k t)) =
        .cmds [.assign (L.reg i) (.rem (L.reg j) (L.reg k)) (L.addr t)] := by
      rw [Layout.line,Layout.addr_val ht]
    have step := Step.assign (u := L.load s) hl (List.mem_singleton_self _)
      (show (Term.rem (L.reg j) (L.reg k)).value (L.load s) = some (s j % s k) by
        simp [Term.value,hj,hk,hp.ne'])
    rw [Layout.load_update hi] at step
    simpa only [Term.calls,add_comm] using
      before step (ih (Layout.sub ht (by simp [nodes,self_mem])) (by omega))
  | @yes i t u s c z hz _ ih | @no i t u s c z hz _ ih =>
    rw [high] at hw
    have hi : L.load s (L.reg i) = s i := congrArg s (Layout.reg_val (by omega : i < L.width))
    apply branch (show L.line (L.addr (.test i t u)) =
      .cmds [.branch (.eq0 (L.reg i)) (L.addr t) (L.addr u)] by
        rw [Layout.line,Layout.addr_val ht])
    simp only [Test.value,hi,hz,decide_true,decide_false,Bool.cond_true,Bool.cond_false]
    exact ih (Layout.sub ht (by simp [nodes,self_mem])) (by omega)

theorem returns (h : Play L.body L.entry s c z) : L.program.Returns (L.load s) c z := by
  have ht : L.entry ∈ L.all := mem_union_left _ (self_mem _)
  have hL : L.addr L.entry = L.start := Subtype.ext (Layout.addr_val ht)
  have hv : L.entry.high < L.width := by unfold Layout.width; omega
  rw [Layout.program,ofLabels_returns,← hL]
  exact compile h ht hv

end Play

open TotalGuess

/-- Test the second argument, take one Euclidean step and restart.
When entered at the original pair this is a total fallback. -/
def fallback : Block :=
  .test 1 (.ret 0) (.mod 2 0 1 (.copy 0 1 (.copy 1 2 .again)))

theorem ordinary (s : Tape) :
    Play fallback fallback s (divisions (s 0) (s 1)) (Nat.gcd (s 0) (s 1)) := by
  by_cases h : s 1 = 0
  · rw [h,divisions_zero,Nat.gcd_zero_right]
    exact .yes h (.ret ..)
  let r := update s 2 (s 0 % s 1)
  let u := update r 0 (r 1)
  let v := update u 1 (u 2)
  have e0 : v 0 = s 1 := by simp [v,u,r]
  have e1 : v 1 = s 0 % s 1 := by simp [v,u,r]
  have hrec := ordinary v
  rw [e0,e1,gcd_step] at hrec
  rw [divisions_step _ h]
  exact .no h (.mod (Nat.pos_of_ne_zero h) (.copy (.copy (.again hrec))))
termination_by s 1
decreasing_by exact e1.trans_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero h))

end ShortGCD.Search
