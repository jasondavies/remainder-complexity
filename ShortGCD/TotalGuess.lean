module

public import ShortGCD.ReducedCost

@[expose] public section

/-! # A generator with termination on every branch

Run a Euclidean division after every guessed assignment or failed
verification. The two registers of this Euclidean computation double
as the pair on which the next guess is verified. One additional
temporary register suffices. Each choice, including an attempt to
use a zero divisor, has a defined continuation.

`Register.All` bounds the full computation tree at the level of the
book's register programs. It requires every offered command to be
defined, rules out dead ends and bounds even the number of transitions
at zero cost.
-/

namespace ShortGCD.Register

variable {k n z : ℕ} {ι κ : Type} {P : ι → Line k ι}

/-- For an assignment the term must be defined. For a test follow the
branch selected by its actual value. -/
def Follows (u : Fin k → ℕ) (F : ι × (Fin k → ℕ) → Prop) : Cmd k ι → Prop
  | .assign i t l => ∃ v, t.value u = some v ∧ F (l, Function.update u i v)
  | .branch t l r => F (cond (t.value u) l r, u)

/-- Every choice terminates with `z` in fewer than `n` transitions,
with no empty command lists or undefined commands on any path. -/
def All (P : ι → Line k ι) (z : ℕ) : ℕ → ι × (Fin k → ℕ) → Prop
  | 0, _ => False
  | n+1, (l,u) =>
    match P l with
    | .halt t => t.value u = some z
    | .cmds cs => cs ≠ [] ∧ ∀ c ∈ cs, Follows u (All P z n) c

lemma All.weaken {s m} (h : All P z n s) (hm : n ≤ m) : All P z m s := by
  induction n generalizing m s with
  | zero => exact False.elim h
  | succ n ih =>
    obtain ⟨l,u⟩ := s
    cases m with
    | zero => omega
    | succ m =>
      simp only [All] at h ⊢
      cases hl : P l <;> rw [hl] at h
      · exact h
      rename_i cs
      refine ⟨h.1, ?_⟩
      intro c hc
      have ha := h.2 c hc
      cases c with
      | assign =>
        obtain ⟨v,hv,h'⟩ := ha
        exact ⟨v,hv,ih h' (by omega)⟩
      | branch => exact ih ha (by omega)

lemma All.step {s t c} (h : All P z (n+1) s) (hs : Step P s c t) :
    All P z n t ∧ c ≤ 1 := by
  cases hs with
  | @assign l u cs i a l' v hl hc hv =>
    rw [All,hl] at h
    obtain ⟨v',hv',h'⟩ := h.2 _ hc
    rw [hv] at hv'
    cases hv'
    exact ⟨h', by cases a <;> simp [Term.calls]⟩
  | branch hl hc =>
    rw [All,hl] at h
    exact ⟨h.2 _ hc, by decide⟩

lemma All.trace {s t c} (h : All P z n s) (ht : Trace P s c t) :
    ∃ m, All P z m t ∧ c+m ≤ n := by
  induction ht generalizing n with
  | refl => exact ⟨_,h,by omega⟩
  | cons hs _ ih =>
    cases n with
    | zero => exact False.elim h
    | succ n =>
      obtain ⟨h',hc⟩ := h.step hs
      obtain ⟨m,hm,hb⟩ := ih h'
      exact ⟨m,hm,by omega⟩

lemma All.correct {s c y} (h : All P z n s) (hh : Halts P s c y) :
    y = z ∧ c ≤ n := by
  obtain ⟨l,u,t,c',ht,hl,hv,rfl⟩ := hh
  obtain ⟨m,hm,hb⟩ := h.trace ht
  cases m with
  | zero => exact False.elim hm
  | succ m =>
    rw [All,hl] at hm
    have hc : t.calls ≤ 1 := by cases t <;> simp [Term.calls]
    exact ⟨Option.some.inj (hv.symm.trans hm), by omega⟩

lemma All.rename (e : ι ≃ κ) {l u} (h : All P z n (l,u)) :
    All (relabel P e) z n (e l,u) := by
  induction n generalizing l u with
  | zero => exact False.elim h
  | succ n ih =>
    rw [All] at h ⊢
    simp only [relabel, Equiv.symm_apply_apply]
    cases hl : P l with
    | halt => simpa [hl,Line.map] using h
    | cmds cs =>
      rw [hl] at h
      simp only [Line.map]
      refine ⟨by simpa using h.1,?_⟩
      intro c hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      have ha := h.2 d hd
      cases d with
      | assign =>
        obtain ⟨v,hv,h'⟩ := ha
        exact ⟨v,hv,ih h'⟩
      | branch t l r =>
        simp only [Cmd.map,Follows] at ha ⊢
        cases he : t.value u <;> simp [he] at ha ⊢ <;> exact ih ha

lemma All.number [Fintype ι] {l u} (h : All P z n (l,u)) :
    All (ofLabels P l).line z n (0,u) := by
  have hn := h.rename (numbering l)
  rw [numbering_start] at hn
  exact hn

end ShortGCD.Register


namespace ShortGCD.TotalGuess

open TailProgram Register
open TailSource (inA inB)

variable {w g a b n : ℕ}

/-- Number of divisions through the exact division. -/
def divisions (a b : ℕ) : ℕ :=
  if h : b = 0 then 0 else divisions b (a%b) + 1
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

@[simp] lemma divisions_zero (a : ℕ) : divisions a 0 = 0 := by rw [divisions, dite_eq_left rfl]

lemma divisions_step (a : ℕ) (hb : b ≠ 0) : divisions a b = divisions b (a%b) + 1 := by
  rw [divisions, dite_eq_right hb]

theorem divisions_le (n : ℕ) {a b : ℕ} (h : b ≤ 2^n) : divisions a b ≤ 2*n+1 := by
  induction n generalizing a b with
  | zero =>
    simp only [pow_zero] at h
    interval_cases b
    · simp
    · rw [divisions_step _ (by decide), Nat.mod_one, divisions_zero]
  | succ n ih =>
    by_cases hb : b = 0
    · simp [hb]
    rw [divisions_step _ hb]
    have hr : a%b < b := Nat.mod_lt _ (by omega)
    by_cases hs : a%b ≤ 2^n
    · have := ih (a := b) hs
      omega
    have hr' : b%(a%b) ≤ 2^n := by
      rw [Nat.mod_eq_sub_mod hr.le]
      apply (Nat.mod_le _ _).trans
      rw [pow_succ] at h
      omega
    rw [divisions_step _ (show a%b ≠ 0 by omega)]
    have := ih (a := a%b) hr'
    omega

inductive Label (w : ℕ) where
  | head
  | ret
  | run
  | write (i j d : Fin w)
  | tick
  | shift
  | store
  | left (i : Fin w)
  | leftTest (i : Fin w)
  | right (i : Fin w)
  | rightTest (i : Fin w)
  | done (i : Fin w)
  deriving DecidableEq, Fintype

abbrev Slots (w : ℕ) := Fin (2+(w+1))
abbrev Values (w : ℕ) := Slots w → ℕ
abbrev State (w : ℕ) := Label w × Values w

def work (i : Fin w) : Slots w := TailSource.work i.castSucc
def tmp : Slots w := TailSource.work (Fin.last w)

def choices (w : ℕ) : List (Cmd (2+(w+1)) (Label w)) :=
  .branch .tt .tick .tick ::
  ((List.finRange w).flatMap (fun i => (List.finRange w).flatMap fun j =>
    (List.finRange w).map fun d => .branch (.eq0 (work j)) .tick (.write i j d)) ++
  (List.finRange w).map fun i => .branch (.eq0 (work i)) .tick (.left i))

def lines (w : ℕ) : Label w → Line (2+(w+1)) (Label w)
  | .head => .cmds [.branch (.eq0 inB) .ret .run]
  | .ret => .halt (.reg inA)
  | .run => .cmds (choices w)
  | .write i j d => .cmds [.assign (work d) (.rem (work i) (work j)) .tick]
  | .tick => .cmds [.assign tmp (.rem inA inB) .shift]
  | .shift => .cmds [.assign inA (.reg inB) .store]
  | .store => .cmds [.assign inB (.reg tmp) .head]
  | .left i => .cmds [.assign tmp (.rem inA (work i)) (.leftTest i)]
  | .leftTest i => .cmds [.branch (.eq0 tmp) (.right i) .tick]
  | .right i => .cmds [.assign tmp (.rem inB (work i)) (.rightTest i)]
  | .rightTest i => .cmds [.branch (.eq0 tmp) (.done i) .tick]
  | .done i => .halt (.reg (work i))

noncomputable def program (w : ℕ) := ofLabels (lines w) .head

def init (w a b : ℕ) : Values w := TailSource.init (w+1) a b

def Executes (w a b c z : ℕ) : Prop := (program w).Returns (init w a b) c z


lemma work_injective : Function.Injective (@work w) :=
  TailSource.work_injective.comp (Fin.castSucc_injective w)

@[simp] lemma work_ne_tmp (i : Fin w) : work i ≠ tmp :=
  TailSource.work_injective.ne (Fin.castSucc_ne_last i)

@[simp] lemma tmp_ne_work (i : Fin w) : tmp ≠ work i := (work_ne_tmp i).symm

@[simp] lemma work_ne_inA (i : Fin w) : work i ≠ inA := TailSource.work_ne_inA _
@[simp] lemma work_ne_inB (i : Fin w) : work i ≠ inB := TailSource.work_ne_inB _
@[simp] lemma inA_ne_work (i : Fin w) : inA ≠ work i := (work_ne_inA i).symm
@[simp] lemma inB_ne_work (i : Fin w) : inB ≠ work i := (work_ne_inB i).symm

@[simp] lemma tmp_ne_inA : (tmp : Slots w) ≠ inA := TailSource.work_ne_inA _
@[simp] lemma tmp_ne_inB : (tmp : Slots w) ≠ inB := TailSource.work_ne_inB _
@[simp] lemma inA_ne_tmp : inA ≠ (tmp : Slots w) := tmp_ne_inA.symm
@[simp] lemma inB_ne_tmp : inB ≠ (tmp : Slots w) := tmp_ne_inB.symm
@[simp] lemma inA_ne_inB : (inA : Slots w) ≠ inB := TailSource.inA_ne_inB
@[simp] lemma inB_ne_inA : (inB : Slots w) ≠ inA := inA_ne_inB.symm

def next (u : Values w) : Values w :=
  Function.update (Function.update (Function.update u tmp (u inA % u inB))
    inA (u inB)) inB (u inA % u inB)

@[simp] lemma next_a (u : Values w) : next u inA = u inB := by simp [next]
@[simp] lemma next_b (u : Values w) : next u inB = u inA % u inB := by simp [next]
@[simp] lemma next_work (u : Values w) (i : Fin w) : next u (work i) = u (work i) := by
  simp [next]

lemma gcd_step (a b : ℕ) : Nat.gcd b (a%b) = Nat.gcd a b := by
  rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

@[simp] lemma next_gcd (u : Values w) :
    Nat.gcd (next u inA) (next u inB) = Nat.gcd (u inA) (u inB) := by
  simp only [next_a,next_b,gcd_step]

@[simp] lemma init_a : init w a b inA = a := by simp [init,TailSource.init,inA]
@[simp] lemma init_b : init w a b inB = b := by simp [init,TailSource.init,inB]
@[simp] lemma init_work (i : Fin w) : init w a b (work i) = inputs w a b i := by
  have h := congrFun (TailSource.init_work (w+1) a b) i.castSucc
  simpa only [init, work, Function.comp, inputs, Fin.val_castSucc] using h


/-! ## Every choice halts -/

private lemma one {l : Label w} {u : Values w} {c : Cmd (2+(w+1)) (Label w)}
    (hl : lines w l = .cmds [c]) (hc : Follows u (All (lines w) g n) c) :
    All (lines w) g (n+1) (l,u) := by
  rw [All,hl]
  exact ⟨by simp,fun d hd => (List.mem_singleton.mp hd).symm ▸ hc⟩

private lemma tick {u : Values w} (hb : u inB ≠ 0)
    (h : All (lines w) g n (.head,next u)) :
    All (lines w) g (n+3) (.tick,u) := by
  refine one rfl ⟨u inA % u inB,by simp [Term.value,hb],?_⟩
  refine one rfl ⟨u inB,by simp [Term.value],?_⟩
  exact one rfl ⟨u inA % u inB,by simp [Term.value],h⟩

/-- The Euclidean pair has the original gcd, which divides all work
values. The temporary register is unrestricted. -/
structure Valid (u : Values w) (g : ℕ) : Prop where
  gcd : Nat.gcd (u inA) (u inB) = g
  dvd : ∀ i, g ∣ u (work i)

lemma valid_init (w a b : ℕ) : Valid (init w a b) (Nat.gcd a b) where
  gcd := by simp
  dvd := by
    intro i
    simp only [init_work,inputs]
    split_ifs
    · exact Nat.gcd_dvd_right _ _
    · exact Nat.gcd_dvd_left _ _

variable {u : Values w}

lemma Valid.next (h : Valid u g) : Valid (next u) g :=
  ⟨(next_gcd _).trans h.gcd, fun i => by simpa using h.dvd i⟩

lemma Valid.temp (h : Valid u g) (v : ℕ) : Valid (Function.update u tmp v) g :=
  ⟨by simpa using h.gcd, fun i => by simpa using h.dvd i⟩

lemma Valid.write (h : Valid u g) (i j d : Fin w) :
    Valid (Function.update u (work d) (u (work i) % u (work j))) g := by
  refine ⟨by simpa using h.gcd,?_⟩
  intro k
  by_cases hd : work k = work d
  · rw [hd,Function.update_self]
    exact (Nat.dvd_mod_iff (h.dvd j)).mpr (h.dvd i)
  · rw [Function.update_of_ne hd]
    exact h.dvd k

lemma Valid.verify (h : Valid u g) (i : Fin w)
    (ha : u inA % u (work i) = 0) (hb : u inB % u (work i) = 0) :
    u (work i) = g := by
  apply Nat.dvd_antisymm _ (h.dvd i)
  rw [← h.gcd]
  exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)


private def Continue (u : Values w) (g n : ℕ) : Prop :=
  ∀ v : Values w, Valid v g → v inA = u inA → v inB = u inB →
    All (lines w) g n (.tick,v)

private lemma left (i : Fin w) (hu : Valid u g) (hi : u (work i) ≠ 0)
    (hc : Continue u g (n+1)) : All (lines w) g (n+5) (.left i,u) := by
  let v := Function.update u tmp (u inA % u (work i))
  have hv : Valid v g := hu.temp _
  have hvi : v (work i) = u (work i) := by simp [v]
  have hvt : v tmp = u inA % u (work i) := by simp [v]
  have hva : v inA = u inA := by simp [v]
  have hvb : v inB = u inB := by simp [v]
  refine one rfl ⟨u inA % u (work i),by simp [Term.value,hi],?_⟩
  refine one rfl ?_
  change All (lines w) g (n+3) (cond ((Test.eq0 tmp).value v) (.right i) .tick,v)
  by_cases ha : u inA % u (work i) = 0
  · simp only [Test.value,hvt,ha,decide_true,Bool.cond_true]
    let v' := Function.update v tmp (u inB % u (work i))
    have hv't : v' tmp = u inB % u (work i) := by simp [v']
    refine one rfl ⟨u inB % u (work i),by simp [Term.value,hvb,hvi,hi],?_⟩
    refine one rfl ?_
    change All (lines w) g (n+1) (cond ((Test.eq0 tmp).value v') (.done i) .tick,v')
    by_cases hb : u inB % u (work i) = 0
    · simp only [Test.value,hv't,hb,decide_true,Bool.cond_true]
      rw [All]
      change some (v' (work i)) = some g
      simp [v',hvi,hu.verify i ha hb]
    · simp [Test.value,hv't,hb]
      exact hc v' (hv.temp _) (by simp [v',hva]) (by simp [v',hvb])
  · simp [Test.value,hvt,ha]
    exact (hc v hv hva hvb).weaken (by omega)

private lemma all_run (hu : Valid u g) (hc : Continue u g (n+1)) :
    All (lines w) g (n+6) (.run,u) := by
  rw [All]
  refine ⟨by simp [choices],?_⟩
  intro c h
  simp only [choices,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_finRange,
    List.mem_map,true_and] at h
  have ht : All (lines w) g (n+5) (.tick,u) := (hc u hu rfl rfl).weaken (by omega)
  rcases h with rfl | ⟨i,j,d,rfl⟩ | ⟨i,rfl⟩
  · exact ht
  · by_cases hj : u (work j) = 0
    · simpa only [Follows,Test.value,hj,decide_true,Bool.cond_true] using ht
    · simp [Follows,Test.value,hj]
      exact one rfl ⟨_,by simp [Term.value,hj],
        (hc _ (hu.write i j d) (by simp) (by simp)).weaken (by omega)⟩
  · by_cases hi : u (work i) = 0
    · simpa only [Follows,Test.value,hi,decide_true,Bool.cond_true] using ht
    · simpa [Follows,Test.value,hi] using left i hu hi hc

lemma all_head (hu : Valid u g) :
    All (lines w) g (9 * divisions (u inA) (u inB) + 2) (.head,u) := by
  generalize he : divisions (u inA) (u inB) = m
  induction m generalizing u with
  | zero =>
    have hb : u inB = 0 := by
      by_contra hn
      rw [divisions_step _ hn] at he
      omega
    refine one rfl ?_
    have ha := hu.gcd
    simp [hb] at ha
    simpa [Follows,Test.value,hb,All,lines,Term.value] using ha
  | succ m ih =>
    have hb : u inB ≠ 0 := by
      intro hz
      simp [hz] at he
    rw [divisions_step _ hb] at he
    rw [Nat.mul_succ, Nat.add_assoc]
    refine one rfl ?_
    simp [Follows,Test.value,hb]
    apply all_run (n := 9*m+4) hu
    intro v hv ha hb'
    exact tick (hb' ▸ hb) (ih hv.next (by simpa [ha,hb'] using Nat.succ.inj he))

theorem all_branches (w a b : ℕ) :
    All (program w).line (Nat.gcd a b) (9 * divisions a b + 2) (0,init w a b) := by
  have h := (all_head (valid_init w a b)).number
  rw [init_a,init_b] at h
  exact h


theorem all_costs {c z : ℕ} (h : Executes w a b c z) :
    z = Nat.gcd a b ∧ c ≤ 9 * divisions a b + 2 :=
  (all_branches w a b).correct h

/-! ## A fast branch

Replay any generating run of the original program. If the clock
expires during the replay, we are already done. -/

private def Quick (z n : ℕ) (l : Label w) (u : Values w) : Prop :=
  ∃ c, Halts (lines w) (l,u) c z ∧ c ≤ n

variable {l l' l'' : Label w} {z : ℕ} {v : Values w}

private lemma Quick.push {k} (hs : Step (lines w) (l,u) k (l',v))
    (h : Quick z n l' v) : Quick z (n+k) l u := by
  obtain ⟨c,⟨r,y,t,c',ht,hl,hv,hc⟩,hb⟩ := h
  exact ⟨k+c,⟨r,y,t,k+c',.cons hs ht,hl,hv,by omega⟩,by omega⟩

private lemma Quick.assign {i : Slots w} {t : Term (2+(w+1))} {x : ℕ}
    (hl : lines w l = .cmds [.assign i t l']) (hv : t.value u = some x)
    (h : Quick z n l' (Function.update u i x)) : Quick z (n+t.calls) l u :=
  Quick.push (.assign hl (List.mem_singleton_self _) hv) h

private lemma Quick.branch {cs} {t : Test (2+(w+1))}
    (hl : lines w l = .cmds cs) (hc : Cmd.branch t l' l'' ∈ cs)
    (h : Quick z n (cond (t.value u) l' l'') u) : Quick z n l u :=
  Quick.push (.branch hl hc) h

private lemma Quick.stop {i : Slots w} (hl : lines w l = .halt (.reg i)) (hi : u i = z) :
    Quick z n l u :=
  ⟨0,⟨l,u,.reg i,0,.refl _,hl,congrArg some hi,rfl⟩,Nat.zero_le _⟩

private lemma quick_tick (hb : u inB ≠ 0) (h : Quick z n .head (next u)) :
    Quick z (n+1) .tick u := by
  refine Quick.assign (n := n) (l := .tick) rfl (x := u inA % u inB) (by simp [Term.value,hb]) ?_
  refine Quick.assign (n := n) (l := .shift) rfl (x := u inB) (by simp [Term.value]) ?_
  exact Quick.assign (n := n) (l := .store) rfl (x := u inA % u inB) (by simp [Term.value]) h

private lemma quick_head (hg : Nat.gcd (u inA) (u inB) = z)
    (h : u inB ≠ 0 → Quick z n .run u) : Quick z n .head u := by
  refine Quick.branch rfl (List.mem_singleton_self _) ?_
  by_cases hb : u inB = 0
  · simp [Test.value,hb]
    exact Quick.stop rfl (by simpa [hb] using hg)
  · simpa [Test.value,hb] using h hb

private lemma quick_verify (i : Fin w) (hi : u (work i) = z)
    (hz : 0 < z) (hg : Nat.gcd (u inA) (u inB) = z) :
    Quick z 2 .run u := by
  have ha : u inA % z = 0 :=
    Nat.mod_eq_zero_of_dvd (hg ▸ Nat.gcd_dvd_left _ _)
  have hb : u inB % z = 0 :=
    Nat.mod_eq_zero_of_dvd (hg ▸ Nat.gcd_dvd_right _ _)
  refine Quick.branch (cs := choices w) (t := .eq0 (work i)) (l' := .tick)
    (l'' := .left i) rfl (by simp [choices]) ?_
  simp [Test.value,hi,hz.ne']
  refine Quick.assign (n := 1) (l := .left i) rfl (x := 0) (by simp [Term.value,hi,hz.ne',ha]) ?_
  refine Quick.branch rfl (List.mem_singleton_self _) ?_
  simp [Test.value]
  refine Quick.assign (n := 0) (l := .right i) rfl (x := 0) (by simp [Term.value,hi,hz.ne',hb]) ?_
  refine Quick.branch rfl (List.mem_singleton_self _) ?_
  simp [Test.value]
  exact Quick.stop rfl (by simp [hi])


private lemma quick_run {r : Registers w} (h : Run r n z) (hz : 0 < z) :
    ∀ (σ : Fin w → Fin w) (u : Values w), Nat.gcd (u inA) (u inB) = z →
      r = (u ∘ work) ∘ σ → Quick z (2*n+2) .head u := by
  induction h with
  | ret r i =>
    intro σ u hg hr
    refine quick_head hg fun _ => ?_
    exact quick_verify (σ i) (by rw [hr]; rfl) hz hg
  | route f h ih =>
    intro σ u hg hr
    exact ih hz (σ ∘ f) u hg (by rw [hr]; rfl)
  | @mod r i j d hp n z h ih =>
    intro σ u hg hr
    refine quick_head hg fun hb => ?_
    obtain ⟨p,hl⟩ := TailSource.exists_target σ d
    have hi : u (work (σ i)) = r i := by rw [hr]; rfl
    have hj : u (work (σ j)) = r j := by rw [hr]; rfl
    let v := Function.update u (work p) (r i % r j)
    have hv : Nat.gcd (next v inA) (next v inB) = z := by
      rw [next_gcd]
      simpa [v] using hg
    have hnew : Function.update r d (r i % r j) =
        (next v ∘ work) ∘ Function.update σ d p := by
      funext k
      by_cases hk : k = d
      · subst k; simp [v]
      · simp [v,Function.update_of_ne hk,Function.update_of_ne
          (work_injective.ne (hl k hk)),hr]
    have hs := quick_tick (u := v) (by simpa [v] using hb)
      (ih hz (Function.update σ d p) (next v) hv hnew)
    rw [Nat.mul_succ]
    refine Quick.branch (cs := choices w) (t := .eq0 (work (σ j))) (l' := .tick)
      (l'' := .write (σ i) (σ j) p) rfl (by simp [choices]) ?_
    simp only [Test.value,hj,decide_eq_false hp.ne',Bool.cond_false]
    exact Quick.assign (n := 2*n+2+1) (l := .write (σ i) (σ j) p) rfl
      (x := r i % r j) (by simp [Term.value,hi,hj,hp.ne']) hs

/-- At most twice as many calls as any successful computation of
the generator without the Euclidean time limit. -/
theorem replay {c} (h : TailSource.Executes w a b c z) :
    ∃ c', Executes w a b c' z ∧ c' ≤ 2*c := by
  have hg := TailSource.executes_correct h
  have hq : Quick z (2*c) .head (init w a b) := by
    cases (TailSource.executes_iff ..).mp h with
    | zero =>
      refine quick_head (by simp) ?_
      simp
    | @checked b n z hb hr hz ha hb' =>
      obtain ⟨c',hc,hc'⟩ := quick_run hr hz id (init w a b)
        (by simp [hg]) (by funext i; simp)
      exact ⟨_,hc,by omega⟩
  obtain ⟨c',hc,hc'⟩ := hq
  exact ⟨c',(ofLabels_returns (lines w) .head _ _ _).mpr hc,hc'⟩


open FixedRegister

/-- The true minimum for the numbered register program. -/
noncomputable def minimum (w a b : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ z, Executes w a b c z}

theorem minimum_le {c} (h : Executes w a b c z) : minimum w a b ≤ c :=
  Nat.sInf_le ⟨z,h⟩

theorem minimum_attained (hw : 2 ≤ w) (a b : ℕ) :
    Executes w a b (minimum w a b) (Nat.gcd a b) := by
  obtain ⟨c,hc,_⟩ := replay (TailSource.executes_total hw a b).choose_spec
  have hn : {k : ℕ | ∃ y, Executes w a b k y}.Nonempty := ⟨c,_,hc⟩
  obtain ⟨y,hy⟩ : ∃ y, Executes w a b (minimum w a b) y := Nat.sInf_mem hn
  rwa [(all_costs hy).1] at hy

theorem minimum_le_twice (hw : 2 ≤ w) (a b : ℕ) :
    minimum w a b ≤ 2 * calls w a b := by
  have h := (TailRecursive.executes_iff_steps ..).mpr
    (calls_attained (TailSource.executes_total hw a b))
  obtain ⟨c,hc,hle⟩ := replay h
  exact (minimum_le hc).trans hle

theorem minimum_reduced (hw : 2 ≤ w) (hr : ReducedBound w) (p : ℕ) :
    ∃ C : ℕ, ∀ a b : ℕ, 0 < a → 0 < b →
      2^(p*(minimum w a b-C)) ≤ reduced a b := by
  obtain ⟨C,hC⟩ := hr (p*2)
  refine ⟨2*C,?_⟩
  intro a b ha hb
  have := minimum_le_twice hw a b
  apply le_trans _ (hC a b ha hb)
  rw [mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem minimum_exceptions (hw : 2 ≤ w) (h : Sublogarithmic w) {r : ℝ} (hr : 0 < r) :
    {p : ℕ × ℕ | p.1 > p.2 ∧ p.2 ≥ 1 ∧
      (minimum w p.1 p.2:ℝ) ≥ r*Real.logb 2 p.1}.Finite := by
  refine (finite_exceptions h (half_pos hr)).subset ?_
  rintro ⟨a,b⟩ ⟨hab,hb,hc⟩
  have ht : (minimum w a b:ℝ) ≤ 2 * calls w a b := by
    exact_mod_cast minimum_le_twice hw a b
  change (minimum w a b:ℝ) ≥ r*Real.logb 2 a at hc
  exact ⟨hab,hb,show (calls w a b:ℝ) ≥ r/2*Real.logb 2 a by linarith⟩

set_option exponentiation.threshold 512

/-- The same finite register program works at every positive rate.
Every branch is defined and terminates. The minimum cost includes the
time limit and all verification calls. -/
theorem total_counterexample :
    let W := workRegisters
    2+(W+1) ≤ 2^454 ∧
    (∀ a b, All (program W).line (Nat.gcd a b) (9 * divisions a b + 2) (0,init W a b)) ∧
    (∀ a b c z, Executes W a b c z →
      z = Nat.gcd a b ∧ minimum W a b ≤ c ∧ c ≤ 9 * divisions a b + 2) ∧
    (∀ a b, Executes W a b (minimum W a b) (Nat.gcd a b)) ∧
    (∀ p : ℕ, ∃ C : ℕ, ∀ a b : ℕ, 0 < a → 0 < b →
      2^(p*(minimum W a b-C)) ≤ reduced a b) ∧
    (∀ r : ℝ, 0 < r → {p : ℕ × ℕ | p.1 > p.2 ∧ p.2 ≥ 1 ∧
      (minimum W p.1 p.2:ℝ) ≥ r*Real.logb 2 p.1}.Finite) := by
  have hw : 2 ≤ workRegisters := by unfold workRegisters; omega
  exact ⟨by decide, all_branches _, fun _ _ _ _ h =>
    ⟨(all_costs h).1, minimum_le h, (all_costs h).2⟩, minimum_attained hw,
    minimum_reduced hw (bound_of_pairs width_ge pair_rates),
    fun _ hr => minimum_exceptions hw (sublogarithmic_of_pairs width_ge pair_rates) hr⟩

end ShortGCD.TotalGuess
