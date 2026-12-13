module

public import ShortGCD.Deterministic.Blocks
public import ShortGCD.Deterministic.Process
public import ShortGCD.GreedyProbe

@[expose] public section

/-! # Simulating counters by pairs of Euclidean positions

A counter of value `c` has two positions `i` and `i+c`, each given by
two consecutive Euclidean values. Both positions can be copied and
advanced in constant time. A separate ordinary Euclidean computation
handles inputs too short for this interpretation.
-/

noncomputable section

namespace ShortGCD.Deterministic

open Kind GreedyProbe
open scoped Classical

variable {I : Type} {S T : Shape} {a b n N : ℕ} {k : Kind}

namespace Form

def same (x y t f : Form I) : Form I := .mux (.mod x y) (.mux (.mod y x) t f) f

def le (x y t f : Form I) : Form I := .mux x t (same (.mod y x) y f t)

theorem eval_same (s : I → ℕ) (x y t f : Form I) :
    (same x y t f).eval s = if x.eval s = y.eval s then t.eval s else f.eval s := by
  simp only [same,eval]
  by_cases e : x.eval s = y.eval s
  · simp [e]
  by_cases h : x.eval s % y.eval s = 0
  · have h' : y.eval s % x.eval s ≠ 0 := fun hh =>
      e (Nat.dvd_antisymm (Nat.dvd_of_mod_eq_zero hh) (Nat.dvd_of_mod_eq_zero h))
    simp [h,h',e]
  · simp [h,e]

theorem eval_le (s : I → ℕ) (x y t f : Form I) :
    (le x y t f).eval s = if x.eval s ≤ y.eval s then t.eval s else f.eval s := by
  rw [le,eval,eval_same,eval]
  by_cases h : x.eval s = 0
  · simp [h]
  by_cases he : x.eval s ≤ y.eval s
  · simp [h,Nat.mod_eq_iff_lt h,not_lt.mpr he,he]
  · simp [h,Nat.mod_eq_iff_lt h,lt_of_not_ge he,he]

theorem dvd {g : ℕ} {s : I → ℕ} (h : ∀ i, g ∣ s i) (e : Form I) : g ∣ e.eval s := by
  induction e with
  | get => exact h _
  | mod _ _ ih ik => exact Nat.dvd_mod_iff ik |>.mpr ih
  | mux _ _ _ _ ih ik => rw [eval]; split <;> assumption

end Form

structure Meter (α : Type) where
  lo : α
  loNext : α
  hi : α
  hiNext : α

namespace Meter

def init (a b : α) : Meter α := ⟨a,b,a,b⟩
def eval (s : I → ℕ) (r : Meter (Form I)) : Meter ℕ :=
  ⟨r.lo.eval s,r.loNext.eval s,r.hi.eval s,r.hiNext.eval s⟩

def check (r : Meter (Form I)) : Form I := .mod r.hi r.lo
def inc (r : Meter (Form I)) : Meter (Form I) :=
  ⟨r.lo,r.loNext,r.hiNext,.mod r.hi r.hiNext⟩
def dec (r : Meter (Form I)) : Meter (Form I) :=
  ⟨.mux r.check r.lo r.loNext,.mux r.check r.loNext (.mod r.lo r.loNext),r.hi,r.hiNext⟩
def mux (t : Form I) (x y : Meter (Form I)) : Meter (Form I) :=
  ⟨.mux t x.lo y.lo,.mux t x.loNext y.loNext,.mux t x.hi y.hi,.mux t x.hiNext y.hiNext⟩
def le (x y : Form I) (p q : Meter (Form I)) : Meter (Form I) :=
  ⟨.le x y p.lo q.lo,.le x y p.loNext q.loNext,.le x y p.hi q.hi,.le x y p.hiNext q.hiNext⟩

theorem eval_mux (s : I → ℕ) (t : Form I) (x y : Meter (Form I)) :
    (mux t x y).eval s = if t.eval s = 0 then x.eval s else y.eval s := by
  simp only [mux,eval,Form.eval]
  split <;> rfl

theorem eval_le (s : I → ℕ) (x y : Form I) (p q : Meter (Form I)) :
    (le x y p q).eval s = if x.eval s ≤ y.eval s then p.eval s else q.eval s := by
  simp only [le,eval,Form.eval_le]
  split <;> rfl

def atPos (a b i j : ℕ) : Meter ℕ :=
  ⟨remainder a b i,remainder a b (i+1),remainder a b j,remainder a b (j+1)⟩

def Good (a b n : ℕ) (r : Meter ℕ) (c : ℕ) : Prop :=
  ∃ i, i+c ≤ n ∧ r = atPos a b i (i+c)

variable {r : Meter (Form I)} {s : I → ℕ} {c m : ℕ}

theorem Good.zero (a b n : ℕ) : Good a b n (init a b) 0 := ⟨0,Nat.zero_le _,rfl⟩

theorem Good.mono {r : Meter ℕ} (h : Good a b n r c) (hn : n ≤ m) : Good a b m r c := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨i,hi.trans hn,rfl⟩

theorem Good.check (h : Good a b n (eval s r) c) (seg : Segment (remainder a b) N)
    (hn : n ≤ N) : (r.check.eval s = 0 ↔ c = 0) := by
  obtain ⟨i,hi,he⟩ := h
  change (r.eval s).hi % (r.eval s).lo = 0 ↔ _
  rw [he,atPos]
  by_cases hc : c = 0
  · simp [hc]
  have hl : remainder a b (i+c) < remainder a b i :=
    (seg.mono (show i+1 ≤ i+c by omega) (by omega)).trans_lt (seg.desc i (by omega))
  simp [Nat.mod_eq_of_lt hl,hc,(seg.pos (i+c) (by omega)).ne']

theorem Good.inc (h : Good a b n (eval s r) c) : Good a b (n+1) (eval s r.inc) (c+1) := by
  obtain ⟨i,hi,he⟩ := h
  refine ⟨i,by omega,?_⟩
  change mk (r.eval s).lo (r.eval s).loNext (r.eval s).hiNext
    ((r.eval s).hi % (r.eval s).hiNext) = _
  rw [he,← Nat.add_assoc]
  rfl

theorem Good.dec (h : Good a b n (eval s r) c) (seg : Segment (remainder a b) N)
    (hn : n ≤ N) : Good a b (n+1) (eval s r.dec) (c-1) := by
  have ht := h.check seg hn
  obtain ⟨i,hi,he⟩ := h
  change Good _ _ _ (mk (if r.check.eval s = 0 then (r.eval s).lo else (r.eval s).loNext)
    (if r.check.eval s = 0 then (r.eval s).loNext else (r.eval s).lo % (r.eval s).loNext)
    (r.eval s).hi (r.eval s).hiNext) _
  rw [he]
  by_cases hc : c = 0
  · rw [ite_eq_left (ht.mpr hc),ite_eq_left (ht.mpr hc),hc]
    exact ⟨i,by omega,rfl⟩
  · rw [ite_eq_right (mt ht.mp hc),ite_eq_right (mt ht.mp hc)]
    refine ⟨i+1,by omega,?_⟩
    rw [show i+1+(c-1) = i+c by omega]
    rfl

end Meter


abbrev Port (α : Type) (k : Kind) : Type := match k with
  | data => α
  | count => Meter α

def portEval (s : I → ℕ) : {k : Kind} → Port (Form I) k → Port ℕ k
  | data, v => Form.eval s v
  | count, v => Meter.eval s v

def portMux (t : Form I) : {k : Kind} → Port (Form I) k → Port (Form I) k → Port (Form I) k
  | data, x, y => Form.mux t x y
  | count, x, y => Meter.mux t x y

theorem portEval_mux (s : I → ℕ) (t : Form I) (x y : Port (Form I) k) :
    portEval (k:=k) s (portMux t x y) =
      if t.eval s = 0 then portEval (k:=k) s x else portEval (k:=k) s y := by
  cases k
  · rfl
  · exact Meter.eval_mux _ _ _ _

def Represents (a b n : ℕ) : {k : Kind} → Port ℕ k → Val k → Prop
  | data, u, v => (u:ℝ) = v
  | count, u, v => Meter.Good a b n u v

theorem Represents.mono {u : Port ℕ k} {v : Val k} {m : ℕ}
    (h : Represents (k:=k) a b n u v) (hn : n ≤ m) : Represents (k:=k) a b m u v := by
  cases k
  · exact h
  · exact Meter.Good.mono h hn

structure Bundle (I : Type) (S : Shape) where
  first : Form I
  second : Form I
  get : ∀ k, S.slot k → Port (Form I) k

def Bundle.Ready (B : Bundle I S) (s : I → ℕ) (a b n : ℕ) (u : Env S) : Prop :=
  B.first.eval s = a ∧ B.second.eval s = b ∧
    ∀ k i, Represents (k:=k) a b n (portEval (k:=k) s (B.get k i)) (u k i)

def Expr.lower (B : Bundle I S) : {k : Kind} → Expr S k → Port (Form I) k
  | _, .get i => B.get _ i
  | _, .zero => Form.mod B.first B.first
  | _, .rem x y => Form.mod (x.lower B) (y.lower B)
  | _, .le x y =>
    let r := Meter.init B.first B.second
    Meter.le (x.lower B) (y.lower B) r r.inc
  | _, .num => Meter.init B.first B.second
  | _, .inc x => Meter.inc (x.lower B)
  | _, .dec x => Meter.dec (x.lower B)
  | k, .mux t x y => portMux (k:=k) (Meter.check (t.lower B)) (x.lower B) (y.lower B)

def Expr.height : {k : Kind} → Expr S k → ℕ
  | _, .get _ | _, .zero | _, .num => 0
  | _, .rem x y | _, .le x y => max x.height y.height + 1
  | _, .inc x | _, .dec x => x.height + 1
  | _, .mux t x y => max t.height (max x.height y.height)

variable {B : Bundle I S} {s : I → ℕ} {u : Env S}

theorem Bundle.Ready.init (h : B.Ready s a b n u) :
    Meter.Good a b n ((Meter.init B.first B.second).eval s) 0 := by
  simp only [Meter.eval,Meter.init,h.1,h.2.1]
  exact Meter.Good.zero _ _ _


theorem Expr.rep (e : Expr S k) (h : B.Ready s a b n u)
    (seg : Segment (remainder a b) N) (hn : n+e.height ≤ N) :
    Represents (k:=k) a b (n+e.height) (portEval (k:=k) s (e.lower B)) (e.eval u) := by
  induction e with
  | get i => exact h.2.2 _ i
  | zero =>
    change ((B.first.eval s % B.first.eval s : ℕ):ℝ) = 0
    simp
  | num => exact h.init
  | inc x ih =>
    rw [height,← Nat.add_assoc] at hn ⊢
    exact Meter.Good.inc (ih (by omega))
  | dec x ih =>
    rw [height,← Nat.add_assoc] at hn ⊢
    exact Meter.Good.dec (ih (by omega)) seg (by omega)
  | rem x y ih ik =>
    rw [height] at hn
    have hx : ((Form.eval s (x.lower B)):ℝ) = x.eval u := ih (by omega)
    have hy : ((Form.eval s (y.lower B)):ℝ) = y.eval u := ik (by omega)
    change (((Form.eval s (x.lower B) % Form.eval s (y.lower B)):ℕ):ℝ) =
      residue (x.eval u) (y.eval u)
    rw [← hx,← hy,residue_nat]
  | le x y ih ik =>
    rw [height] at hn ⊢
    have hx : ((Form.eval s (x.lower B)):ℝ) = x.eval u := ih (by omega)
    have hy : ((Form.eval s (y.lower B)):ℝ) = y.eval u := ik (by omega)
    let r := Meter.init B.first B.second
    change Meter.Good a b _ (Meter.eval s (Meter.le (x.lower B) (y.lower B) r r.inc))
      (if (x.eval u:ℝ) ≤ y.eval u then 0 else 1)
    rw [Meter.eval_le,← hx,← hy]
    simp only [Nat.cast_le]
    split
    · exact h.init.mono (by omega)
    · exact h.init.inc.mono (by omega)
  | @mux k t x y ht ih ik =>
    rw [height] at hn ⊢
    have hv : Meter.Good a b (n+t.height) (Meter.eval s (t.lower B)) (t.eval u) :=
      ht (by omega)
    have he := hv.check seg (by omega)
    rw [lower,portEval_mux,eval]
    by_cases hp : (t.eval u : ℕ) = 0
    · rw [ite_eq_left hp,ite_eq_left (he.mpr hp)]
      exact (ih (by omega)).mono (by omega)
    · rw [ite_eq_right hp,ite_eq_right (mt he.mp hp)]
      exact (ik (by omega)).mono (by omega)


theorem Circuit.bounded (c : Circuit S T) :
    ∃ d : ℕ, ∀ k i, (c k i).height ≤ d := by
  obtain ⟨d,hd⟩ := (Set.finite_range (fun i => (c data i).height)).bddAbove
  obtain ⟨e,he⟩ := (Set.finite_range (fun i => (c count i).height)).bddAbove
  refine ⟨max d e,?_⟩
  intro k i
  cases k
  · exact le_trans (hd (Set.mem_range_self i)) (le_max_left ..)
  · exact le_trans (he (Set.mem_range_self i)) (le_max_right ..)

def Bundle.through (B : Bundle I S) (c : Circuit S T) : Bundle I T where
  first := B.first
  second := B.second
  get := fun k i => (c k i).lower B

theorem Bundle.Ready.through {d : ℕ} (h : B.Ready s a b n u) (c : Circuit S T)
    (hd : ∀ k i, (c k i).height ≤ d) (seg : Segment (remainder a b) N) (hn : n+d ≤ N) :
    (B.through c).Ready s a b (n+d) (c.eval u) :=
  ⟨h.1,h.2.1,fun k i => ((c k i).rep h seg (by have := hd k i; omega)).mono
    (Nat.add_le_add_left (hd k i) _)⟩

/-- Two original operands, one Euclidean pair, and the payload. -/
abbrev Cells (S : Shape) := Bool ⊕ Bool ⊕ S.slot data ⊕ (S.slot count × Bool × Bool)

def source (S : Shape) : Bundle (Cells S) S where
  first := .get (.inl false)
  second := .get (.inl true)
  get := fun k => match k with
    | data => fun i => Form.get (.inr (.inr (.inl i)))
    | count => fun i => Meter.mk (Form.get (.inr (.inr (.inr (i,false,false)))))
      (.get (.inr (.inr (.inr (i,false,true))))) (.get (.inr (.inr (.inr (i,true,false)))))
      (.get (.inr (.inr (.inr (i,true,true)))))

def Bundle.write (B : Bundle I S) (u v : Form I) : Cells S → Form I
  | .inl false => B.first
  | .inl true => B.second
  | .inr (.inl false) => u
  | .inr (.inl true) => v
  | .inr (.inr (.inl i)) => B.get data i
  | .inr (.inr (.inr (i,false,false))) => (B.get count i).lo
  | .inr (.inr (.inr (i,false,true))) => (B.get count i).loNext
  | .inr (.inr (.inr (i,true,false))) => (B.get count i).hi
  | .inr (.inr (.inr (i,true,true))) => (B.get count i).hiNext

theorem Bundle.Ready.write (h : B.Ready s a b n u) (v w : Form I) :
    (source S).Ready (fun i => (B.write v w i).eval s) a b n u := by
  refine ⟨h.1,h.2.1,?_⟩
  intro k i
  cases k <;> exact h.2.2 _ i

theorem Expr.check (t : Expr S count) (h : B.Ready s a b n u)
    (seg : Segment (remainder a b) N) (hn : n+t.height ≤ N) :
    (Meter.check (t.lower B)).eval s = 0 ↔ (t.eval u:ℕ) = 0 :=
  Meter.Good.check (t.rep h seg hn) seg hn

end ShortGCD.Deterministic
