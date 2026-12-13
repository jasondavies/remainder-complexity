module

public import ShortGCD.Search.Play
public import ShortGCD.Search.Minimax

@[expose] public section

/-! # A calculus for constructing finite deterministic searches

A context describes a set of input pairs and the value available in
each allocated register. A proof of `Plan W n R` allows us to continue
with any search knowing `R`, paying at most `n` extra remainders.
`Task` lets one use a single analysis for fixed and input-dependent
deadlines. The witness of `Solves` is a finite block of instructions.
-/

namespace ShortGCD.Search
open Deterministic Function

abbrev Input := ℕ × ℕ
abbrev Quantity := Input → ℕ

def answer (p : Input) := Nat.gcd p.1 p.2
noncomputable def cost (p : Input) := G p.1 p.2

structure Context where
  allowed : Input → Prop
  count : ℕ
  read : ℕ → Quantity
  size : 2 ≤ count
  first : read 0 = Prod.fst
  second : read 1 = Prod.snd
  pos : ∀ p, allowed p → 0 < p.2

namespace Context

variable {W V U : Context} {x y z : Quantity} {a b i k n h : ℕ}
variable {P Q : Input → Prop}

def Fact (W : Context) (P : Input → Prop) : Prop := ∀ p, W.allowed p → P p

def Has (W : Context) (x : Quantity) : Prop :=
  ∃ i < W.count, W.Fact fun p => W.read i p = x p

structure Extends (W V : Context) : Prop where
  subset : ∀ p, V.allowed p → W.allowed p
  keep : ∀ x, W.Has x → V.Has x

@[refl] lemma Extends.refl (W : Context) : W.Extends W :=
  ⟨fun _ h => h, fun _ h => h⟩

lemma Extends.trans (h : W.Extends V) (h' : V.Extends U) : W.Extends U :=
  ⟨fun p a => h.subset p (h'.subset p a),fun x a => h'.keep x (h.keep x a)⟩

lemma Has.persist (hx : W.Has x) (h : W.Extends V) : V.Has x := h.keep _ hx

lemma Fact.persist (hp : W.Fact P) (h : W.Extends V) : V.Fact P :=
  fun p e => hp p (h.subset p e)

lemma Has.congr (hx : W.Has x) (he : W.Fact fun p => x p = y p) : W.Has y := by
  obtain ⟨i,hi,h⟩ := hx
  exact ⟨i,hi,fun p e => (h _ e).trans (he _ e)⟩

lemma has_left (W : Context) : W.Has Prod.fst :=
  ⟨0,by have := W.size; omega,fun p _ => congrFun W.first p⟩

lemma has_right (W : Context) : W.Has Prod.snd :=
  ⟨1,W.size,fun p _ => congrFun W.second p⟩

def Loads (W : Context) (p : Input) (s : Tape) :=
  ∀ i, i < W.count → s i = W.read i p

/-- A program always returns the gcd. Its time guarantee applies on
the promise that the generation cost is at most `h`. -/
def Solves (W : Context) (h k : ℕ) : Prop :=
  ∃ t : Block, ∀ p, W.allowed p → ∀ s, W.Loads p s →
    ∃ c, Play fallback t s c (answer p) ∧ (cost p ≤ h → c ≤ k)

lemma Solves.weaken (hs : W.Solves h k) (hk : k ≤ n) : W.Solves h n := by
  obtain ⟨t,ht⟩ := hs
  refine ⟨t,fun p e s u => ?_⟩
  obtain ⟨c,hc,hb⟩ := ht p e s u
  exact ⟨c,hc,fun hp => (hb hp).trans hk⟩

lemma give (hx : W.Has x) (he : W.Fact fun p => x p = answer p) :
    W.Solves h k := by
  obtain ⟨i,hi,ei⟩ := hx
  refine ⟨.ret i,fun p e s hs => ⟨0,?_,fun _ => Nat.zero_le _⟩⟩
  rw [← he p e,← ei p e,← hs i hi]
  exact .ret i s

lemma slow (hc : W.Fact fun p => h < cost p) : W.Solves h k := by
  refine ⟨.again,fun p e s hs => ⟨TotalGuess.divisions (s 0) (s 1),.again ?_,fun hle => ((hc p e).not_ge hle).elim⟩⟩
  have h0 : s 0 = p.1 := (hs 0 (by have := W.size; omega)).trans (congrFun W.first p)
  have h1 : s 1 = p.2 := (hs 1 W.size).trans (congrFun W.second p)
  change Play _ _ _ _ (Nat.gcd p.1 p.2)
  rw [← h0,← h1]
  exact ordinary s

def restrict (W : Context) (P : Input → Prop) : Context where
  allowed p := W.allowed p ∧ P p
  count := W.count
  read := W.read
  size := W.size
  first := W.first
  second := W.second
  pos p hp := W.pos p hp.1

lemma restricted (W : Context) (P : Input → Prop) : W.Extends (W.restrict P) := by
  refine ⟨fun _ h => h.1,?_⟩
  rintro x ⟨i,hi,he⟩
  exact ⟨i,hi,fun p h => he p h.1⟩

def store (W : Context) (x : Quantity) : Context where
  allowed := W.allowed
  count := W.count+1
  read := update W.read W.count x
  size := W.size.trans (Nat.le_succ _)
  first := by rw [update_of_ne (show 0 ≠ W.count by have := W.size; omega),W.first]
  second := by rw [update_of_ne (show 1 ≠ W.count by have := W.size; omega),W.second]
  pos := W.pos

lemma stored (W : Context) (x : Quantity) : W.Extends (W.store x) := by
  refine ⟨fun _ h => h,?_⟩
  rintro y ⟨i,hi,he⟩
  refine ⟨i,hi.trans_le (Nat.le_succ _),fun p hp => ?_⟩
  simp only [store,update_of_ne hi.ne]
  exact he _ hp

lemma has_new (W : Context) (x : Quantity) : (W.store x).Has x := by
  exact ⟨W.count,Nat.lt_succ_self _,fun p _ => by simp [store]⟩

lemma Loads.add {s : Tape} {p : Input} (hs : W.Loads p s) (x : Quantity) :
    (W.store x).Loads p (update s W.count (x p)) := by
  intro i hi
  change i < W.count+1 at hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hl
  · simp [store]
  simp only [store,update_of_ne hl.ne,hs i hl]

/-- A task gives a family of search specifications with an allowance
for additional calls. It supports the three operations used by a plan. -/
structure Task where
  goal : Context → ℕ → Prop
  weaken : ∀ {W n m}, goal W n → n ≤ m → goal W m
  split : ∀ {W : Context} {x : Quantity} {k}, W.Has x →
    goal (W.restrict (fun p => x p = 0)) k →
    goal (W.restrict (fun p => 0 < x p)) k → goal W k
  rem : ∀ {W : Context} {x y : Quantity} {k}, W.Has x → W.Has y → W.Fact (fun p => 0 < y p) →
    goal (W.store (fun p => x p % y p)) k → goal W (1+k)

/-- A single fixed deadline on the generation-cost promise. -/
def deadline (h : ℕ) : Task where
  goal W k := W.Solves h k
  weaken ha hb := ha.weaken hb
  split {W x k} hx hy hn := by
    obtain ⟨t,ht⟩ := hy
    obtain ⟨u,hu⟩ := hn
    obtain ⟨i,hi,he⟩ := hx
    refine ⟨.test i t u,fun p e s hs => ?_⟩
    have hi' := (hs i hi).trans (he p e)
    rcases (x p).eq_zero_or_pos with h0|h0
    · obtain ⟨c,hc,hb⟩ := ht p ⟨e,h0⟩ s hs
      exact ⟨c,.yes (hi'.trans h0) hc,hb⟩
    obtain ⟨c,hc,hb⟩ := hu p ⟨e,h0⟩ s hs
    exact ⟨c,.no (hi'.trans_ne h0.ne') hc,hb⟩
  rem {W x y k} hx hy hp hr := by
    obtain ⟨i,hi,ei⟩ := hx
    obtain ⟨j,hj,ej⟩ := hy
    let v : Quantity := fun p => x p % y p
    obtain ⟨t,ht⟩ := hr
    refine ⟨.mod W.count i j t,fun p e s hs => ?_⟩
    have h₁ := (hs i hi).trans (ei _ e)
    have h₂ := (hs j hj).trans (ej _ e)
    obtain ⟨c,hc,hb⟩ := ht p e _ (hs.add v)
    refine ⟨c+1,.mod (by rw [h₂]; exact hp p e) ?_,fun he => ?_⟩
    · rw [h₁,h₂]
      exact hc
    have := hb he
    omega

lemma branch (hx : W.Has x)
    (hz : ∀ V, W.Extends V → V.Fact (fun p => x p = 0) → V.Solves h k)
    (hp : ∀ V, W.Extends V → V.Fact (fun p => 0 < x p) → V.Solves h k) :
    W.Solves h k := by
  apply (deadline h).split hx
  · exact hz _ (W.restricted _) (fun _ h => h.2)
  exact hp _ (W.restricted _) (fun _ h => h.2)

def Plan (W : Context) (n : ℕ) (R : Context → Prop) : Prop :=
  ∀ (q : Task) k, (∀ V, W.Extends V → R V → q.goal V k) → q.goal W (n+k)

namespace Plan

variable {R R' : Context → Prop} {m : ℕ}

lemma pure (he : R W) : W.Plan 0 R := by
  intro h k post
  rw [zero_add]
  exact post W (.refl W) he

lemma bind (h₁ : W.Plan n R) (h₂ : ∀ V, W.Extends V → R V → V.Plan m R') :
    W.Plan (n+m) R' := by
  intro h k post
  rw [Nat.add_assoc]
  apply h₁
  intro V hv hR
  apply h₂ V hv hR
  exact fun U hu => post U (hv.trans hu)

lemma weaken (hp : W.Plan n R) (hle : n ≤ m)
    (f : ∀ V, W.Extends V → R V → R' V) : W.Plan m R' := by
  intro h k post
  apply h.weaken _ (Nat.add_le_add_right hle _)
  apply hp
  exact fun V hv hr => post V hv (f _ hv hr)

lemma bound (hp : W.Plan n R) (hle : n ≤ m) : W.Plan m R :=
  hp.weaken hle (fun _ _ h => h)

lemma done (h : R W) : W.Plan n R :=
  (pure h).bound (Nat.zero_le n)

lemma split (hx : W.Has x)
    (hz : ∀ V, W.Extends V → V.Fact (fun p => x p = 0) → V.Plan n R)
    (hp : ∀ V, W.Extends V → V.Fact (fun p => 0 < x p) → V.Plan n R) :
    W.Plan n R := by
  intro h k post
  apply h.split hx
  · have he := W.restricted (fun p => x p = 0)
    apply hz _ he (fun _ h => h.2)
    exact fun U hu => post U (he.trans hu)
  have he := W.restricted (fun p => 0 < x p)
  apply hp _ he (fun _ h => h.2)
  exact fun U hu => post U (he.trans hu)

lemma rem (hx : W.Has x) (hy : W.Has y) (hp : W.Fact (fun p => 0 < y p)) :
    W.Plan 1 (fun V => V.Has fun p => x p % y p) := by
  intro h k post
  exact h.rem hx hy hp (post _ (W.stored _) (W.has_new _))

lemma solves (hp : W.Plan n R) (h k : ℕ)
    (post : ∀ V, W.Extends V → R V → V.Solves h k) : W.Solves h (n+k) :=
  hp (deadline h) k post

end Plan
end Context
end ShortGCD.Search
