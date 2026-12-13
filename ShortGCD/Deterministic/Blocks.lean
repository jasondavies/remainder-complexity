module

public import ShortGCD.TotalGuess

@[expose] public section

/-! # Compiling straight-line blocks with branches

A block may return or jump back to a single common entry point.
The program uses only the finitely many register indices mentioned
in its two blocks. Every non-halting line has exactly one command.
-/

noncomputable section

namespace ShortGCD.Register

variable {k n z : ℕ} {ι κ : Type} {P : ι → Line k ι}

/-- Syntactic determinism, including at lines never visited. -/
def Single : Line k ι → Prop
  | .halt _ => True
  | .cmds cs => ∃ c, cs = [c]

def Program.Deterministic (p : Program k) : Prop := ∀ l, Single (p.line l)

theorem Single.map {l : Line k ι} (h : Single l) (e : ι → κ) : Single (l.map e) := by
  cases l with
  | halt => trivial
  | cmds cs =>
    obtain ⟨c,rfl⟩ := h
    exact ⟨_,rfl⟩

theorem deterministic_labels [Fintype ι] {l : ι} (h : ∀ i, Single (P i)) :
    (ofLabels P l).Deterministic := fun _ => (h _).map _

theorem All.exists {s} (h : All P z n s) : ∃ c, Halts P s c z := by
  induction n generalizing s with
  | zero => exact False.elim h
  | succ n ih =>
    obtain ⟨l,u⟩ := s
    rw [All] at h
    cases he : P l with
    | halt t =>
      rw [he] at h
      exact ⟨_,l,u,t,0,.refl _,he,h,rfl⟩
    | cmds cs =>
      rw [he] at h
      obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil cs h.1
      have ha := h.2 _ hc
      have hs : ∃ b v, Step P (l,u) b v ∧ All P z n v := by
        cases c with
        | assign i t j =>
          obtain ⟨x,hx,hv⟩ := ha
          exact ⟨_,_,.assign he hc hx,hv⟩
        | branch => exact ⟨_,_,.branch he hc,ha⟩
      obtain ⟨b,v,hs,hv⟩ := hs
      obtain ⟨_,m,w,t,d,ht,he,hw,rfl⟩ := ih hv
      exact ⟨_,m,w,t,_,.cons hs ht,he,hw,rfl⟩

end ShortGCD.Register

namespace ShortGCD.Deterministic

open Register Finset
open scoped Classical

abbrev Tape := ℕ → ℕ

/-- Only `again` is a backward jump. -/
inductive Block
  | ret (i : ℕ)
  | again
  | copy (i j : ℕ) (t : Block)
  | mod (i j k : ℕ) (t : Block)
  | test (i : ℕ) (t u : Block)

namespace Block

def Exec (z : ℕ) (R : Tape → Prop) : Block → Tape → Prop
  | .ret i, s => s i = z
  | .again, s => R s
  | .copy i j t, s => Exec z R t (Function.update s i (s j))
  | .mod i j k t, s => s k ≠ 0 ∧ Exec z R t (Function.update s i (s j % s k))
  | .test i t u, s => if s i = 0 then Exec z R t s else Exec z R u s

def depth : Block → ℕ
  | .ret _ | .again => 1
  | .copy _ _ t | .mod _ _ _ t => t.depth+1
  | .test _ t u => max t.depth u.depth+1

def high : Block → ℕ
  | .ret i => i
  | .again => 0
  | .copy i j t => max (max i j) t.high
  | .mod i j k t => max (max (max i j) k) t.high
  | .test i t u => max i (max t.high u.high)

def nodes : Block → Finset Block
  | .ret i => {.ret i}
  | .again => {.again}
  | .copy i j t => insert (.copy i j t) t.nodes
  | .mod i j k t => insert (.mod i j k t) t.nodes
  | .test i t u => insert (.test i t u) (t.nodes ∪ u.nodes)

theorem self_mem (t : Block) : t ∈ t.nodes := by cases t <;> simp [nodes]

theorem closed {t u : Block} (h : u ∈ t.nodes) : u.nodes ⊆ t.nodes := by
  induction t with
  | ret i => simp [nodes] at h; rw [h]
  | again => simp [nodes] at h; rw [h]
  | copy i j t ih | mod i j k t ih =>
    rw [nodes] at h
    rcases mem_insert.mp h with rfl|h
    · exact Subset.refl _
    · rw [nodes]
      exact (ih h).trans (subset_insert ..)
  | test i t v ih iv =>
    rw [nodes] at h
    rcases mem_insert.mp h with rfl|h
    · exact Subset.refl _
    rw [nodes]
    rcases mem_union.mp h with h|h
    · exact (ih h).trans (subset_union_left.trans (subset_insert ..))
    · exact (iv h).trans (subset_union_right.trans (subset_insert ..))

structure Layout where
  entry : Block
  body : Block

namespace Layout

def all (L : Layout) := L.entry.nodes ∪ L.body.nodes
def width (L : Layout) := max 1 (max L.entry.high L.body.high) + 1
abbrev Label (L : Layout) := {t // t ∈ L.all}

def start (L : Layout) : L.Label := ⟨L.entry,mem_union_left _ (self_mem _)⟩
def restart (L : Layout) : L.Label := ⟨L.body,mem_union_right _ (self_mem _)⟩

def addr (L : Layout) (t : Block) : L.Label := if h : t ∈ L.all then ⟨t,h⟩ else L.start
def reg (L : Layout) (i : ℕ) : Fin L.width := ⟨i % L.width,Nat.mod_lt _ (Nat.succ_pos _)⟩
def load (L : Layout) (s : Tape) : Fin L.width → ℕ := fun i => s i.val

def line (L : Layout) (l : L.Label) : Line L.width L.Label :=
  match l.val with
  | .ret i => .halt (.reg (L.reg i))
  | .again => .cmds [.branch .tt L.restart L.restart]
  | .copy i j t => .cmds [.assign (L.reg i) (.reg (L.reg j)) (L.addr t)]
  | .mod i j k t => .cmds [.assign (L.reg i) (.rem (L.reg j) (L.reg k)) (L.addr t)]
  | .test i t u => .cmds [.branch (.eq0 (L.reg i)) (L.addr t) (L.addr u)]

def program (L : Layout) := ofLabels L.line L.start

theorem single (L : Layout) : L.program.Deterministic := by
  apply deterministic_labels
  intro l
  unfold line
  cases l.val
  · trivial
  all_goals exact ⟨_,rfl⟩

variable {L : Layout} {i j k n z : ℕ} {s : Tape} {t u : Block}

theorem sub {t u : Block} (h : t ∈ L.all) (h' : u ∈ t.nodes) : u ∈ L.all := by
  rcases mem_union.mp h with h|h
  · exact mem_union_left _ (closed h h')
  · exact mem_union_right _ (closed h h')

theorem addr_val (h : t ∈ L.all) : (L.addr t).val = t := by simp [addr,h]

theorem reg_val (h : i < L.width) : (L.reg i).val = i := Nat.mod_eq_of_lt h

theorem load_update (h : i < L.width) (s : Tape) (x : ℕ) :
    Function.update (L.load s) (L.reg i) x = L.load (Function.update s i x) := by
  ext j
  by_cases e : j = L.reg i
  · simp [e,load,reg_val h]
  · have hne : j.val ≠ i := fun f => e (Fin.ext (f.trans (reg_val h).symm))
    simp [load,e,hne]


theorem run {R : Tape → Prop} (h : Exec z R t s) (ht : t ∈ L.all) (hw : t.high < L.width)
    (hr : ∀ a, R a → All L.line z n (L.restart,L.load a)) :
    All L.line z (n+t.depth) (L.addr t,L.load s) := by
  induction t generalizing s with
  | ret i =>
    rw [depth,All,line,addr_val ht]
    simpa [Term.value,load,reg_val (show i < L.width from hw)] using (show s i = z from h)
  | again =>
    rw [depth,All,line,addr_val ht]
    simpa [Follows,Test.value] using hr s h
  | copy i j t ih =>
    rw [depth,← Nat.add_assoc,All,line,addr_val ht]
    rw [high] at hw
    simp [Follows,Term.value]
    have hi : i < L.width := by omega
    have hj : j < L.width := by omega
    have he : L.load s (L.reg j) = s j := congrArg s (reg_val hj)
    rw [he,load_update hi]
    exact ih h (sub ht (by simp [nodes,self_mem])) (by omega)
  | mod i j k t ih =>
    rw [depth,← Nat.add_assoc,All,line,addr_val ht]
    rw [high] at hw
    rw [Exec] at h
    have hi : i < L.width := by omega
    have hj : L.load s (L.reg j) = s j := congrArg s (reg_val (by omega : j < L.width))
    have hk : L.load s (L.reg k) = s k := congrArg s (reg_val (by omega : k < L.width))
    simp [Follows,Term.value,hj,hk,h.1]
    rw [load_update hi]
    exact ih h.2 (sub ht (by simp [nodes,self_mem])) (by omega)
  | test i t u ih iu =>
    rw [depth,← Nat.add_assoc,All,line,addr_val ht]
    rw [high] at hw
    have hi : L.load s (L.reg i) = s i := congrArg s (reg_val (by omega : i < L.width))
    rw [Exec] at h
    by_cases e : s i = 0
    · rw [ite_eq_left e] at h
      simpa [Follows,Test.value,hi,e] using
        (ih h (sub ht (by simp [nodes,self_mem])) (by omega)).weaken
          (Nat.add_le_add_left (le_max_left _ u.depth) n)
    · rw [ite_eq_right e] at h
      simpa [Follows,Test.value,hi,e] using
        (iu h (sub ht (by simp [nodes,self_mem])) (by omega)).weaken
          (Nat.add_le_add_left (le_max_right t.depth _) n)

end Layout

end Block


/-- A data expression on natural registers. Division by zero is
implemented by skipping the remainder instruction. -/
inductive Form (I : Type) where
  | get (i : I)
  | mod (a b : Form I)
  | mux (t a b : Form I)

variable {I J : Type} {s : Tape} {n z : ℕ} {R : Tape → Prop} {t : Block}

namespace Form

def eval (u : I → ℕ) : Form I → ℕ
  | .get i => u i
  | .mod a b => a.eval u % b.eval u
  | .mux t a b => if t.eval u = 0 then a.eval u else b.eval u

def subst (v : I → Form J) : Form I → Form J
  | .get i => v i
  | .mod a b => .mod (a.subst v) (b.subst v)
  | .mux t a b => .mux (t.subst v) (a.subst v) (b.subst v)

theorem eval_subst (u : J → ℕ) (v : I → Form J) (a : Form I) :
    (a.subst v).eval u = a.eval (fun i => (v i).eval u) := by
  induction a <;> simp_all only [eval,subst]

def emit (loc : I → ℕ) : Form I → ℕ → Block → Block
  | .get i, d, t => .copy d (loc i) t
  | .mod a b, d, t => a.emit loc d (b.emit loc (d+1) (.test (d+1) t (.mod d d (d+1) t)))
  | .mux u a b, d, t => u.emit loc d (.test d (a.emit loc d t) (b.emit loc d t))

variable {loc : I → ℕ} {u : I → ℕ}

theorem correct (f : Form I) (hl : ∀ i, loc i < n) (hs : ∀ i, s (loc i) = u i)
    (ht : ∀ r : Tape, (∀ j < n, r j = s j) → r n = f.eval u → Block.Exec z R t r) :
    Block.Exec z R (f.emit loc n t) s := by
  induction f generalizing n s t with
  | get i =>
    rw [emit,Block.Exec]
    exact ht _ (fun j hj => Function.update_of_ne (by omega) ..) (by simp [hs,eval])
  | mod a b ih ik =>
    rw [emit]
    apply ih hl hs
    intro r hr h₁
    apply ik (fun i => Nat.lt_succ_of_lt (hl i)) (fun i => (hr _ (hl i)).trans (hs i))
    intro w hw h₂
    have hprev : w n = a.eval u := (hw n (by omega)).trans h₁
    have he : ∀ j < n, w j = s j := fun j hj => (hw _ (by omega)).trans (hr _ hj)
    rw [Block.Exec]
    split
    next h =>
      apply ht w he
      rw [eval,← h₂,h,Nat.mod_zero,hprev]
    next h =>
      rw [Block.Exec]
      refine ⟨h,ht _ ?_ ?_⟩
      · intro j hj
        rw [Function.update_of_ne (by omega : j ≠ n)]
        exact he j hj
      · rw [Function.update_self,hprev,h₂,eval]
  | mux e a b ih ia ib =>
    rw [emit]
    apply ih hl hs
    intro r hr h₁
    have he : ∀ i, r (loc i) = u i := fun i => (hr _ (hl i)).trans (hs i)
    rw [Block.Exec,h₁]
    split
    next h =>
      apply ia hl he
      exact fun w hw h' => ht w (fun j hj => (hw _ hj).trans (hr _ hj)) (by rwa [eval,ite_eq_left h])
    next h =>
      apply ib hl he
      exact fun w hw h' => ht w (fun j hj => (hw _ hj).trans (hr _ hj)) (by rwa [eval,ite_eq_right h])

end Form


def gather (n : ℕ) (src : I → ℕ) (dst : J → ℕ) (f : J → Form I) :
    List J → Block → Block
  | [], t => t
  | i::l, t => (f i).emit src n (.copy (dst i) n (gather n src dst f l t))

theorem gather_correct {src : I → ℕ} {dst : J → ℕ} {f : J → Form I} {u : I → ℕ}
    (a : ∀ i, src i < n) (b : ∀ j, dst j < n) (c : ∀ i j, src i ≠ dst j)
    (d : Function.Injective dst) (hs : ∀ i, s (src i) = u i)
    (l : List J) (ht : ∀ r : Tape, (∀ j ∈ l, r (dst j) = (f j).eval u) →
      (∀ j ∉ l, r (dst j) = s (dst j)) → Block.Exec z R t r) :
    Block.Exec z R (gather n src dst f l t) s := by
  induction l generalizing s with
  | nil => exact ht s (by simp) (fun _ _ => rfl)
  | cons i l ih =>
    rw [gather]
    apply Form.correct _ a hs
    intro r hr he
    rw [Block.Exec]
    apply ih
    · intro j
      rw [Function.update_of_ne (c j i),hr _ (a j),hs]
    intro w hw hn
    apply ht w
    · intro j hj
      by_cases h : j ∈ l
      · exact hw _ h
      obtain rfl := (List.mem_cons.mp hj).resolve_right h
      rw [hn _ h,Function.update_self,he]
    · intro j hj
      simp only [List.mem_cons,not_or] at hj
      rw [hn _ hj.2,Function.update_of_ne (mt (@d j i) hj.1),hr _ (b j)]

/-- The natural-register version of a single repeated circuit. -/
structure Cycle (I : Type) where
  init : I → Form Bool
  done : Form I
  read : Form I
  step : I → Form I

namespace Cycle

def input (a b : ℕ) (i : Bool) := if i then b else a
def boot (m : Cycle I) (a b : ℕ) := fun i => (m.init i).eval (input a b)
def next (m : Cycle I) (u : I → ℕ) := fun i => (m.step i).eval u

inductive Finishes (m : Cycle I) : (I → ℕ) → ℕ → ℕ → Prop
  | stop {u n z} (h : m.done.eval u = 0) (he : m.read.eval u = z) : Finishes m u n z
  | more {u n z} (h : m.done.eval u ≠ 0) (hn : Finishes m (m.next u) n z) :
      Finishes m u (n+1) z

def Returns (m : Cycle I) (a b n z : ℕ) : Prop := m.Finishes (m.boot a b) n z

variable [Fintype I]

def live (i : I) := 2+(Fintype.equivFin I i).val
def stash (i : I) := 2+Fintype.card I+(Fintype.equivFin I i).val
def tmp (I : Type) [Fintype I] := 2+2*Fintype.card I
def initial (i : Bool) := if i then 1 else 0

lemma live_inj : Function.Injective (live (I:=I)) := by
  intro i j hij
  apply (Fintype.equivFin I).injective
  exact Fin.ext (Nat.add_left_cancel hij)

lemma stash_inj : Function.Injective (stash (I:=I)) := by
  intro i j hij
  apply (Fintype.equivFin I).injective
  exact Fin.ext (Nat.add_left_cancel hij)

lemma live_lt (i : I) : live i < tmp I := by unfold live tmp; omega
lemma stash_lt (i : I) : stash i < tmp I := by unfold stash tmp; omega
lemma live_stash (i j : I) : live i ≠ stash j := by unfold live stash; omega

def beginCode (m : Cycle I) : Block :=
  gather (tmp I) initial live m.init univ.toList .again

def changeCode (m : Cycle I) : Block :=
  gather (tmp I) live stash m.step univ.toList
    (gather (tmp I) (stash (I:=I)) live Form.get univ.toList .again)

def bodyCode (m : Cycle I) : Block :=
  m.done.emit live (tmp I)
    (.test (tmp I) (m.read.emit live (tmp I) (.ret (tmp I))) m.changeCode)

def layout (m : Cycle I) : Block.Layout := ⟨m.beginCode,m.bodyCode⟩

def Loads (u : I → ℕ) (s : Tape) := ∀ i, s (live i) = u i

variable {m : Cycle I} {a b : ℕ} {u : I → ℕ}

theorem begin_correct (h₀ : s 0 = a) (h₁ : s 1 = b)
    (h : ∀ r, Loads (m.boot a b) r → R r) :
    Block.Exec z R m.beginCode s := by
  refine gather_correct (u:=input a b) ?_ live_lt ?_ live_inj ?_ _ ?_
  · intro i; unfold initial tmp; split <;> omega
  · intro i j; unfold initial live; split <;> omega
  · intro i; cases i
    · exact h₀
    · exact h₁
  · exact fun r hr _ => h r (fun i => hr i (by simp))

theorem change_correct (hs : Loads u s) (h : ∀ r, Loads (m.next u) r → R r) :
    Block.Exec z R m.changeCode s := by
  refine gather_correct live_lt stash_lt live_stash stash_inj hs _ ?_
  intro w hw _
  refine gather_correct (u:=m.next u) stash_lt live_lt (fun i j => (live_stash j i).symm)
    live_inj (fun i => hw i (by simp)) _ ?_
  exact fun r hr _ => h r (fun i => hr i (by simp))


theorem body_correct (hs : Loads u s)
    (h : (m.done.eval u = 0 → m.read.eval u = z) ∧
      (m.done.eval u ≠ 0 → ∀ r, Loads (m.next u) r → R r)) :
    Block.Exec z R m.bodyCode s := by
  refine Form.correct _ live_lt hs ?_
  intro r hr he
  have hr' : Loads u r := fun i => (hr _ (live_lt i)).trans (hs i)
  rw [Block.Exec,he]
  split
  next hd =>
    refine Form.correct _ live_lt hr' ?_
    exact fun t _ ht => ht.trans (h.1 hd)
  next hd => exact change_correct hr' (h.2 hd)

theorem jump {R : Tape → Prop} (hs : Loads u s)
    (h : (m.done.eval u = 0 → m.read.eval u = z) ∧
      (m.done.eval u ≠ 0 → ∀ r, Loads (m.next u) r → R r))
    (ht : ∀ r, R r → All m.layout.line z n (m.layout.restart,m.layout.load r)) :
    All m.layout.line z (n+m.bodyCode.depth) (m.layout.restart,m.layout.load s) := by
  have he : m.layout.addr m.bodyCode = m.layout.restart :=
    Subtype.ext (Block.Layout.addr_val m.layout.restart.property)
  rw [← he]
  exact Block.Layout.run (body_correct hs h) m.layout.restart.property
    (by unfold layout Block.Layout.width; dsimp; omega) ht

theorem Finishes.all (h : m.Finishes u n z) (hs : Loads u s) :
    All m.layout.line z ((n+1)*m.bodyCode.depth) (m.layout.restart,m.layout.load s) := by
  induction h generalizing s with
  | @stop u n z hd he =>
    rw [Nat.succ_mul]
    exact jump (R:=fun _ => False) hs ⟨fun _ => he,fun h => (h hd).elim⟩
      (fun _ h => h.elim)
  | @more u n z hd _ ih =>
    rw [Nat.succ_mul]
    exact jump (R:=Loads (m.next u)) hs ⟨fun h => (hd h).elim,fun _ _ hr => hr⟩
      (fun _ h => ih h)

def overhead (m : Cycle I) := m.bodyCode.depth+m.beginCode.depth

/-- Only the first two registers are read before initialization. -/
theorem Returns.all_from (h : m.Returns a b n z) (v : Tape) (h₀ : v 0 = a) (h₁ : v 1 = b) :
    All m.layout.program.line z ((n+1)*m.overhead) (0,m.layout.load v) := by
  have he : m.layout.addr m.beginCode = m.layout.start :=
    Subtype.ext (Block.Layout.addr_val m.layout.start.property)
  have h' : All m.layout.line z ((n+1)*m.bodyCode.depth+m.beginCode.depth)
      (m.layout.addr m.beginCode,m.layout.load v) :=
    Block.Layout.run (begin_correct (R:=Loads (m.boot a b)) h₀ h₁ (fun _ h => h))
      m.layout.start.property (by unfold layout Block.Layout.width; dsimp; omega)
      (fun _ hs => Finishes.all h hs)
  rw [he] at h'
  apply All.number
  apply h'.weaken
  rw [overhead,Nat.mul_add]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _

theorem Returns.all (h : m.Returns a b n z) :
    All m.layout.program.line z ((n+1)*m.overhead)
      (0,TailProgram.inputs m.layout.width a b) :=
  h.all_from (fun i => if i = 1 then b else a) rfl rfl

end Cycle

end ShortGCD.Deterministic
