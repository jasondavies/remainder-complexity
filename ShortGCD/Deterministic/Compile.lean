module

public import ShortGCD.Deterministic.Meters

@[expose] public section

/-! # From finite circuits to the primitive register model

The simulator checks every claimed answer and advances an independent
Euclidean computation once per transition. Thus it handles short
Euclidean sequences even if a simulated counter runs out of room.
-/

noncomputable section

namespace ShortGCD.Deterministic

open Kind GreedyProbe Register
open scoped Classical

def operands : Encoding (ℕ × ℕ) :=
  .mkPair (fun i : Bool => fun x => (Cycle.input x.1 x.2 i:ℝ)) (J:=Empty) Empty.elim

def answer : Encoding ℕ := .natural id

theorem left_operand : Natural operands Prod.fst :=
  Read.get (k:=data) operands false

theorem right_operand : Natural operands Prod.snd :=
  Read.get (k:=data) operands true

structure Engine (S : Shape) where
  boot : Circuit operands.shape S
  next : Circuit S S
  halt : Expr S count
  read : Expr S data

namespace Engine

variable {S : Shape} {a b n z : ℕ} {m : Engine S}

inductive Done (m : Engine S) : Env S → ℕ → ℕ → Prop
  | stop {s n} {z : ℕ} (h : (m.halt.eval s:ℕ) = 0) (he : m.read.eval s = (z:ℝ)) : Done m s n z
  | more {s n z} (h : (m.halt.eval s:ℕ) ≠ 0) (hn : Done m (m.next.eval s) n z) :
      Done m s (n+1) z

def Runs (m : Engine S) (a b n z : ℕ) :=
  m.Done (m.boot.eval (operands.store (a,b))) n z

theorem realize (p : Routine operands.shape answer.shape) :
    ∃ m : Engine p.frame.shape, ∀ a b n z,
      p.Runs (operands.store (a,b)) n (answer.store z) → m.Runs a b n z := by
  obtain ⟨boot,hb⟩ := p.init.circuit
  obtain ⟨next,hn⟩ := p.step.circuit
  obtain ⟨u,⟨halt,ht⟩,hu⟩ := p.test
  obtain ⟨read,hr⟩ := p.out data ()
  let m : Engine p.frame.shape := ⟨boot,next,halt,read⟩
  have hs : ∀ {s n v}, p.Done s n v → ∀ z, v = answer.store z → m.Done (p.frame.store s) n z := by
    intro s n v h
    induction h with
    | @stop s n v h he =>
      intro z hv
      refine .stop ((ht _).trans ((hu _).mpr h)) ?_
      change read.eval _ = _
      rw [hr]
      change p.read s data () = _
      rw [he,hv]
      rfl
    | @more s n v h _ ih =>
      intro z hv
      refine .more (fun hh => h ((hu _).mp ((ht _).symm.trans hh))) ?_
      change m.Done (next.eval _) _ _
      rw [hn]
      exact ih z hv
  refine ⟨m,?_⟩
  intro a b n z h
  change m.Done (boot.eval _) _ _
  rw [show boot.eval (operands.store (a,b)) = _ from hb (operands.store (a,b))]
  exact hs h _ rfl

def initial : Bundle Bool operands.shape where
  first := .get false
  second := .get true
  get := fun k => match k with
    | data => fun i => Form.get i
    | count => fun i => Empty.elim i

theorem ready_initial (a b : ℕ) :
    initial.Ready (Cycle.input a b) a b 0 (operands.store (a,b)) := by
  refine ⟨rfl,rfl,?_⟩
  intro k i
  cases k
  · rfl
  · exact Empty.elim i

def left (S : Shape) : Form (Cells S) := .get (.inr (.inl false))
def right (S : Shape) : Form (Cells S) := .get (.inr (.inl true))

def proposed (m : Engine S) : Form (Cells S) := m.read.lower (source S)
def signal (m : Engine S) : Form (Cells S) := Meter.check (m.halt.lower (source S))

/-- Finish at the first valid answer or at Euclidean termination. -/
def finish (m : Engine S) : Form (Cells S) :=
  let y := right S
  let v := m.proposed
  .mux y y (.mux m.signal
    (.mux v y (.mux (.mod (source S).first v)
      (.mux (.mod (source S).second v) (.mod y y) y) y)) y)

def cycle (m : Engine S) : Cycle (Cells S) where
  init := (initial.through m.boot).write initial.first initial.second
  done := m.finish
  read := .mux (right S) (left S) m.proposed
  step := ((source S).through m.next).write (right S) (.mod (left S) (right S))

variable {s : Cells S → ℕ} {j : ℕ}

structure Valid (a b j : ℕ) (s : Cells S → ℕ) : Prop where
  first : (source S).first.eval s = a
  second : (source S).second.eval s = b
  left : (left S).eval s = remainder a b j
  right : (right S).eval s = remainder a b (j+1)
  dvd : ∀ i, Nat.gcd a b ∣ s i

theorem valid_boot (m : Engine S) (a b : ℕ) : Valid a b 0 (m.cycle.boot a b) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro i
  apply Form.dvd (s:=Cycle.input a b)
  intro j
  cases j
  · exact Nat.gcd_dvd_left _ _
  · exact Nat.gcd_dvd_right _ _

theorem Valid.next (h : Valid a b j s) (m : Engine S) :
    Valid a b (j+1) (m.cycle.next s) := by
  refine ⟨h.first,h.second,h.right,?_,fun i => Form.dvd h.dvd _⟩
  change (Engine.left S).eval s % (Engine.right S).eval s = _
  rw [h.left,h.right,remainder_rec]

theorem finish_iff (m : Engine S) (h : Valid a b j s) :
    m.cycle.done.eval s = 0 ↔ remainder a b (j+1) = 0 ∨
      m.signal.eval s = 0 ∧ m.proposed.eval s ≠ 0 ∧
        m.proposed.eval s ∣ a ∧ m.proposed.eval s ∣ b := by
  change m.finish.eval s = 0 ↔ _
  simp only [finish,Form.eval,h.first,h.second,h.right,Nat.mod_self,← Nat.dvd_iff_mod_eq_zero]
  by_cases h₁ : remainder a b (j+1) = 0
  · simp [h₁]
  by_cases h₂ : m.signal.eval s = 0
  · by_cases h₃ : m.proposed.eval s = 0
    · simp [h₁,h₂,h₃]
    by_cases h₄ : m.proposed.eval s ∣ a
    · by_cases h₅ : m.proposed.eval s ∣ b <;> simp [h₁,h₂,h₃,h₄,h₅]
    · simp [h₁,h₂,h₃,h₄]
  · simp [h₁,h₂]


theorem Valid.stop (h : Valid a b j s) (hf : m.cycle.done.eval s = 0) :
    m.cycle.Finishes s n (Nat.gcd a b) := by
  apply Cycle.Finishes.stop hf
  change (Form.mux (Engine.right S) (Engine.left S) m.proposed).eval s = _
  rw [Form.eval,h.right,h.left]
  by_cases e : remainder a b (j+1) = 0
  · simpa [e] using remainder_gcd a b j
  · rw [ite_eq_right e]
    obtain ⟨_,_,ha,hb⟩ := ((finish_iff _ h).mp hf).resolve_left e
    exact Nat.dvd_antisymm (Nat.dvd_gcd ha hb) (Form.dvd h.dvd _)

theorem Valid.short (m : Engine S) (h : Valid a b j s) (i : ℕ)
    (hi : i ≤ n) (he : remainder a b (j+i+1) = 0) : m.cycle.Finishes s n (Nat.gcd a b) := by
  induction i generalizing j s n with
  | zero => exact h.stop ((finish_iff _ h).mpr (.inl he))
  | succ i ih =>
    by_cases e : m.cycle.done.eval s = 0
    · exact h.stop e
    cases n with
    | zero => omega
    | succ n =>
      apply Cycle.Finishes.more e
      exact ih (h.next m) (by omega) (by rwa [show j+1+i = j+(i+1) by omega])

structure Bound (m : Engine S) (d : ℕ) : Prop where
  pos : 0 < d
  boot : ∀ k i, (m.boot k i).height ≤ d
  next : ∀ k i, (m.next k i).height ≤ d
  halt : m.halt.height ≤ d
  read : m.read.height ≤ d

theorem bounded (m : Engine S) : ∃ d, Bound m d := by
  obtain ⟨d,hd⟩ := m.boot.bounded
  obtain ⟨e,he⟩ := m.next.bounded
  refine ⟨1+d+e+m.halt.height+m.read.height,by omega,?_,?_,by omega,by omega⟩
  · intro k i; have := hd k i; omega
  · intro k i; have := he k i; omega

variable {d l N : ℕ} {v : Env S}

theorem Done.long (g : m.Done v n (Nat.gcd a b)) (hd : Bound m d)
    (seg : Segment (remainder a b) N) (h : Valid a b j s)
    (hs : (source S).Ready s a b l v) (hl : l+(n+1)*d ≤ N) :
    m.cycle.Finishes s n (Nat.gcd a b) := by
  generalize he : Nat.gcd a b = z at g
  induction g generalizing j s l with
  | @stop v n z ht hr =>
    rw [Nat.succ_mul] at hl
    have h₁ : m.signal.eval s = 0 := (m.halt.check hs seg (by have := hd.halt; omega)).mpr ht
    have h₂ : (m.proposed.eval s:ℝ) = m.read.eval v :=
      m.read.rep hs seg (by have := hd.read; omega)
    have h₃ : m.proposed.eval s = Nat.gcd a b := by
      rw [hr,← he] at h₂
      exact_mod_cast h₂
    rw [← he]
    refine h.stop ((finish_iff _ h).mpr (.inr ⟨h₁,?_⟩))
    have hp : 0 < a := seg.pos 0 (by omega)
    rw [h₃]
    exact ⟨(Nat.gcd_pos_of_pos_left _ hp).ne',Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..⟩
  | @more v n z _ _ ih =>
    by_cases e : m.cycle.done.eval s = 0
    · rw [← he]; exact h.stop e
    rw [Nat.succ_mul] at hl
    have hs' := (hs.through m.next hd.next seg (by omega)).write (right S)
      (.mod (left S) (right S))
    exact .more e (ih (h.next m) hs' (by omega) he)

theorem simulation (hd : Bound m d) (hab : b < a) (h : m.Runs a b n (Nat.gcd a b)) :
    m.cycle.Returns a b ((n+2)*d) (Nat.gcd a b) := by
  let N := (n+2)*d
  by_cases he : ∀ i < N, 0 < remainder a b (i+1)
  · have seg := segment_of_input hab he
    have h₁ : 0+d ≤ N := by unfold N; rw [Nat.succ_mul]; omega
    have hs := ((ready_initial a b).through m.boot hd.boot seg h₁).write initial.first initial.second
    have h₂ := Done.long h hd seg (valid_boot m _ _) hs (by unfold N; rw [Nat.succ_mul (n+1) d]; omega)
    suffices hm : ∀ {u j}, m.cycle.Finishes u j (Nat.gcd a b) →
        ∀ l ≥ j, m.cycle.Finishes u l (Nat.gcd a b) by
      exact hm h₂ _ (le_trans (by omega : n ≤ n+2) (Nat.le_mul_of_pos_right _ hd.pos))
    intro u j h'
    generalize Nat.gcd a b = g at h' ⊢
    induction h' with
    | stop h he => exact fun _ _ => .stop h he
    | more h _ ih =>
      rintro (_|l) hl
      · omega
      · exact .more h (ih _ (by omega))
  · push Not at he
    obtain ⟨i,hi,he⟩ := he
    exact (valid_boot m a b).short m i hi.le (by simpa using he)

end Engine


namespace Cycle

variable {I : Type} {a b n z : ℕ}

def order (i : Bool) : Form Bool :=
  .le (.get false) (.get true) (.get (!i)) (.get i)

theorem eval_order (a b : ℕ) :
    (fun i => (order i).eval (input a b)) = input (max a b) (min a b) := by
  ext i
  cases i <;> simp [order,Form.eval_le,Form.eval,input,max_def,min_def]

def sorted (m : Cycle I) : Cycle I :=
  {m with init := fun i => (m.init i).subst order}

theorem sorted_boot (m : Cycle I) (a b : ℕ) :
    m.sorted.boot a b = m.boot (max a b) (min a b) := by
  ext i
  simp only [boot,sorted,Form.eval_subst,eval_order]

theorem Finishes.sorted {m : Cycle I} {u} (h : m.Finishes u n z) :
    m.sorted.Finishes u n z := by
  induction h with
  | stop h he => exact .stop h he
  | more h _ ih => exact .more h ih

theorem Returns.sorted {m : Cycle I} (h : m.Returns (max a b) (min a b) n z) :
    m.sorted.Returns a b n z := by
  rw [Returns,sorted_boot]
  exact Finishes.sorted h

end Cycle

variable {R : (ℕ × ℕ) → ℕ → ℕ → Prop}

/-- The compiler first gives a single repeated circuit, before
temporary registers are allocated for its straight-line code. -/
theorem Implements.cycle_from (h : Implements operands answer R) :
    ∃ I : Type, Finite I ∧ ∃ (t : Cycle I) (D : ℕ),
      ∀ a b n, (0 < min a b → min a b < max a b → R (max a b,min a b) n (Nat.gcd a b)) →
        ∃ j, j+1 ≤ D*(n+1) ∧ t.Returns a b j (Nat.gcd a b) := by
  obtain ⟨p,K,_,hp⟩ := h
  obtain ⟨m,hm⟩ := Engine.realize p
  obtain ⟨d,hd⟩ := m.bounded
  let t := m.cycle.sorted
  refine ⟨Cells p.frame.shape,inferInstance,t,(K+2)*d+1,?_⟩
  intro a b n h
  let N := (K*n+2)*d
  have hN : 1 ≤ N := Nat.mul_pos (by omega) hd.pos
  have hgc : Nat.gcd (max a b) (min a b) = Nat.gcd a b := by
    rcases le_total a b with he|he
    · rw [max_eq_right he,min_eq_left he,Nat.gcd_comm]
    · rw [max_eq_left he,min_eq_right he]
  have hrun : m.cycle.Returns (max a b) (min a b) N (Nat.gcd (max a b) (min a b)) := by
    by_cases h₁ : 0 < min a b
    · rcases lt_or_eq_of_le (min_le_max (a:=a) (b:=b)) with h₂|h₂
      · have hr := hm _ _ _ _ (hp (h h₁ h₂))
        rw [← hgc] at hr
        exact Engine.simulation hd h₂ hr
      · exact (Engine.valid_boot m _ _).short m 1 hN (by rw [h₂]; exact Nat.mod_self _)
    · exact (Engine.valid_boot m _ _).short m 0 (by omega) (show min a b = 0 by omega)
  rw [hgc] at hrun
  have hf : t.Returns a b N (Nat.gcd a b) := hrun.sorted
  refine ⟨N,?_,hf⟩
  calc
    N+1 ≤ ((K+2)*(n+1))*d+(n+1) := by
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by nlinarith)) (by omega)
    _ = _ := by ring

/-- Compile a uniform algorithm for ordered pairs. Even after counting
all assignments, tests and jumps, the overhead is bounded by a constant
that depends only on the algorithm. -/
theorem Implements.compile_from (h : Implements operands answer R) :
    ∃ k ≥ 2, ∃ P : Program k, P.Deterministic ∧ ∃ D : ℕ,
      ∀ a b n, (0 < min a b → min a b < max a b → R (max a b,min a b) n (Nat.gcd a b)) →
        ∀ v : Tape, v 0 = a → v 1 = b →
          All P.line (Nat.gcd a b) (D*(n+1)) (0,fun i => v i.val) := by
  obtain ⟨I,_,t,D,ht⟩ := h.cycle_from
  let : Fintype I := Fintype.ofFinite _
  refine ⟨t.layout.width,by unfold Block.Layout.width; omega,t.layout.program,
    t.layout.single,D*t.overhead,?_⟩
  intro a b n h v h₀ h₁
  obtain ⟨j,hj,hr⟩ := ht a b n h
  apply (hr.all_from v h₀ h₁).weaken
  rw [mul_right_comm D t.overhead]
  exact Nat.mul_le_mul_right _ hj

theorem Implements.compile (h : Implements operands answer R) :
    ∃ k ≥ 2, ∃ P : Program k, P.Deterministic ∧ ∃ D : ℕ,
      ∀ a b n, (0 < min a b → min a b < max a b → R (max a b,min a b) n (Nat.gcd a b)) →
        All P.line (Nat.gcd a b) (D*(n+1)) (0,TailProgram.inputs k a b) := by
  obtain ⟨k,hk,P,hP,D,hd⟩ := h.compile_from
  exact ⟨k,hk,P,hP,D,fun a b n hr =>
    hd a b n hr (fun i => if i = 1 then b else a) rfl rfl⟩

end ShortGCD.Deterministic
