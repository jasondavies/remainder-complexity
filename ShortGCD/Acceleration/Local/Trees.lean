module

public import ShortGCD.Acceleration.Local.Counters
public import ShortGCD.Deterministic.Supply
public import ShortGCD.Acceleration.Sampling

@[expose] public section

/-! # Enumerating all bounded-depth derivations on one window

Every leaf is a single Euclidean position. At fixed depth the code
range is a polynomial in the length of the window. Reading even the
longest valid code therefore fits the local time bound.
-/

noncomputable section

namespace ShortGCD.Acceleration.Local

open Deterministic GreedyProbe
open scoped Classical

variable {e : ℕ → ℕ} {N r i j p H : ℕ}

def source (w : Level) := Entries (Euclidean.value w.a w.b) (span w.r)

structure Ample (H : ℕ) (w : Level) : Prop where
  pos : 0 < w.a
  small : w.a ≤ ratio w.r*w.z
  upper : ∀ x, source w x → x ≤ w.a
  linear : ∀ x, Get (source w) (depth H) x → w.z ≤ x →
    Linear w.a w.b (2^testBits w.r) x
  seeds : Opening (source w) H w.z (seedBound w.r (Nat.gcd w.a w.b))

theorem entry (s : Segment e N) (hi : i+j ≤ N) :
    Euclidean.value (e i) (e (i+1)) j = e (i+j) := by
  cases j with
  | zero => rfl
  | succ j =>
    have h := walk_segment s (show i+j+1 ≤ N by omega)
    unfold Euclidean.walk at h
    unfold Euclidean.value Euclidean.walk
    rw [Function.iterate_succ_apply',h,Euclidean.fixed_step]
    · rfl
    · exact (s.pos (i+j+1) (by omega)).ne'

theorem ample (s : Segment e N) (hi : i+span r ≤ N)
    (hs : e i ≤ 4*factor p r*e (i+span r)) (hH : 0 < H) (hp : 0 < p)
    (hr : level H*p ≤ r) : Ample H (Level.atNode e i r) := by
  have h₁ := Nat.le_mul_of_pos_right (level H) hp
  have h₂ := level_large H
  have h₃ := Nat.le_mul_of_pos_left p (show 0 < level H by omega)
  have ht := ratio_at_level s hi hs (show p ≤ r by omega) (Nat.zero_le _)
  have hq : source (Level.atNode e i r) = Entries (Window.shift e i) (span r) := by
    ext x
    constructor <;> rintro ⟨j,hj,rfl⟩
    · exact ⟨j,hj,(entry s (by change j ≤ span r at hj; omega)).symm⟩
    · exact ⟨j,hj,entry s (by omega)⟩
  refine ⟨s.pos _ (by omega),ht,?_,?_,?_⟩
  · rw [hq]
    rintro x ⟨j,hj,rfl⟩
    exact s.mono (Nat.le_add_right ..) (by omega)
  · rw [hq]
    exact fun _ h hx => h.window (r:=r) (Window.shift_segment s hi) (Nat.sub_le _ _) ht
      (by omega) hx
  · rw [hq]
    exact window_seeds s hi hs hH hp hr

namespace Tree

def radix (r : ℕ) := span r+1

def count (r : ℕ) : ℕ → ℕ
  | 0 => radix r
  | k+1 => radix r+count r k*count r k

def eval (w : Level) : ℕ → ℕ → ℕ
  | 0, t => Euclidean.value w.a w.b t
  | k+1, t =>
    if t < radix w.r then Euclidean.value w.a w.b t else
    eval w k ((t-radix w.r)/count w.r k) % eval w k ((t-radix w.r)%count w.r k)

theorem large (r k : ℕ) : radix r ≤ count r k := by
  cases k
  · exact le_rfl
  · rw [count]
    exact Nat.le_add_right ..

theorem pos (r k : ℕ) : 0 < count r k := (Nat.succ_pos _).trans_le (large r k)

variable {w : Level} {k v x : ℕ}

theorem generated (hv : v < count w.r k) : Get (source w) k (eval w k v) := by
  induction k generalizing v with
  | zero => exact .leaf ⟨v,Nat.le_of_lt_succ hv,rfl⟩
  | succ k ih =>
    rw [eval]
    split
    · next h => exact .leaf ⟨v,Nat.le_of_lt_succ h,rfl⟩
    · rw [count] at hv
      have hl := ih ((Nat.div_lt_iff_lt_mul (pos w.r k)).mpr
        (show v-radix w.r < count w.r k*count w.r k by omega))
      have hr := ih (Nat.mod_lt (v-radix w.r) (pos w.r k))
      cases Nat.eq_zero_or_pos (eval w k ((v-radix w.r)%count w.r k)) with
      | inl h =>
        rw [h,Nat.mod_zero]
        exact hl.mono (Nat.le_succ _)
      | inr h => exact hl.reduce hr h

theorem represents (h : Get (source w) k x) : ∃ v < count w.r k, eval w k v = x := by
  induction h with
  | @leaf d x h =>
    obtain ⟨j,hj,rfl⟩ := h
    have ht : j < radix w.r := Nat.lt_succ_of_le hj
    refine ⟨j,ht.trans_le (large _ _),?_⟩
    cases d
    · rfl
    · rw [eval,ite_eq_left ht]
  | @reduce d x y _ _ _ ih ih' =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := ih'
    let c := count w.r d
    have hw : b+c*a < c*c := by
      have hv := Nat.mul_le_mul_left c ha
      rw [Nat.mul_succ] at hv
      unfold c at *
      omega
    refine ⟨radix w.r+(b+c*a),?_,?_⟩
    · rw [count]
      exact Nat.add_lt_add_left hw _
    · rw [eval,ite_eq_right (not_lt.mpr (Nat.le_add_right ..)),Nat.add_sub_cancel_left,
        Nat.add_mul_div_left _ _ (pos w.r d),Nat.div_eq_of_lt hb,zero_add,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,ea,eb]

end Tree

variable {X Y : Type} {F : Domain X} {G : Domain Y} {w : X → Level} {v : X → ℕ}

structure Access (F : Domain X) (w : X → Level) : Prop where
  a : Value F (fun x => (w x).a)
  b : Value F (fun x => (w x).b)
  z : Value F (fun x => (w x).z)
  r : Counter F (fun x => (w x).r)
  same : ∀ x, (w x).r = F.level x

namespace Access

theorem read_input : Access Level.context id := by
  have h := Maps.pull Level.view (fun w : Level => ((w.a,w.b),w.z,w.r))
  have h₁ := (Maps.fst Euclidean.pair (Euclidean.data.prod Number.counter)).comp h
  have h₂ := (Maps.snd Euclidean.pair (Euclidean.data.prod Number.counter)).comp h
  exact ⟨.get (Euclidean.first.comp h₁),.get (Euclidean.second.comp h₁),
    .get ((Natural.input id).comp ((Maps.fst _ _).comp h₂)),
    .get ((Count.unary id).comp ((Maps.snd _ _).comp h₂)) (Bound.self _),fun _ => rfl⟩

variable (h : Access F w)
include h

theorem pull {u : Y → X} (hu : Refines G F u) : Access G (fun y => w (u y)) :=
  ⟨h.a.pull hu,h.b.pull hu,h.z.pull hu,h.r.pull hu,
    fun y => (h.same _).trans (hu.same y)⟩

theorem bound : Bound F.level (fun x => 2^(w x).r) :=
  (Bound.scale _ 1).of_le fun x => Nat.pow_le_pow_right (by decide)
    (by rw [h.same,one_mul]; omega)

theorem radix : Counter F (fun x => Tree.radix (w x).r) :=
  ((h.r.exp h.bound).sub (.const _ 8)).succ

theorem bits : Counter F (fun x => testBits (w x).r) :=
  h.r.succ.mul ((h.r.succ.mul (h.r.exp h.bound)).plus 3)

theorem count (k : ℕ) : Counter F (fun x => Tree.count (w x).r k) := by
  induction k with
  | zero => exact h.radix
  | succ k ih => exact h.radix.add (ih.mul ih)

theorem eval (k : ℕ) (hv : Counter F v) : Value F (fun x => Tree.eval (w x) k (v x)) := by
  induction k generalizing v with
  | zero => exact h.a.read h.b hv
  | succ k ih =>
    have t := hv.sub h.radix
    have u := (ih (t.div (h.count k))).mod (ih (t.mod (h.count k)))
    simp only [Tree.eval]
    exact (h.a.read h.b hv).choose u (hv.lt h.radix)

end Access

end ShortGCD.Acceleration.Local
