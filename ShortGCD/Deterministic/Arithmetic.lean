module

public import ShortGCD.Deterministic.Relative

@[expose] public section

/-! # Bounded search with unary counters

The operations here are available for search metadata. None converts
a counter into a data register or a data register into a counter.
-/

noncomputable section

namespace ShortGCD.Deterministic

open scoped Classical

variable {X : Type} {D : Domain X} {f g n : X → ℕ} {p : X → ℕ → Prop}

theorem Limited.of_le (h : Limited D f) (hl : ∀ x, g x ≤ f x) : Limited D g := by
  obtain ⟨T,eT,hT⟩ := h
  exact ⟨T,eT,fun x => (hl x).trans (hT x)⟩

theorem Limited.add (h : Limited D f) (k : Limited D g) :
    Limited D (fun x => f x+g x) := by
  obtain ⟨T,eT,hT⟩ := h
  obtain ⟨U,eU,hU⟩ := k
  exact ⟨fun i => T i+U i,eT.add eU,fun x => Nat.add_le_add (hT x) (hU x)⟩

theorem Limited.mul (h : Limited D f) (k : Limited D g) :
    Limited D (fun x => f x*g x) := by
  obtain ⟨T,eT,hT⟩ := h
  obtain ⟨U,eU,hU⟩ := k
  exact ⟨fun i => T i*U i,eT.mul eU,fun x => Nat.mul_le_mul (hT x) (hU x)⟩

namespace Number

abbrev counter := Encoding.unary (id : ℕ → ℕ)

/-- Primitive recursion for a counter with a bound on the intermediate
values. The index and the current value are both available. -/
theorem recur (u : X → ℕ → ℕ) (hn : Number D n)
    (hb : ∃ T : ℕ → ℕ, Elementary T ∧ ∀ x j, j ≤ n x → u x j ≤ T (D.level x))
    (hi : Number D (fun x => u x 0))
    (hs : let F := D.state n counter u
          Number F (fun s => u s.x s.j) → Number F (fun s => u s.x (s.j+1))) :
    Number D (fun x => u x (n x)) := by
  obtain ⟨T,eT,hT⟩ := hb
  have hh : Number (D.state n counter u) (fun s => u s.x s.j) :=
    .get ((Count.unary id).comp (D.slot n counter u)) ⟨T,eT,fun s => hT _ _ s.le⟩
  have h := Relative.iterate counter u hn hi.realize (hs hh).realize
  exact h.number ((Count.unary id).pull _) ⟨T,eT,fun x => hT x _ le_rfl⟩

theorem add (h : Number D f) (k : Number D g) : Number D (fun x => f x+g x) := by
  refine recur (fun x j => f x+j) k ?_ h (fun u => u.succ)
  obtain ⟨T,eT,hT⟩ := h.limit.add k.limit
  exact ⟨T,eT,fun x j hj => (Nat.add_le_add_left hj _).trans (hT x)⟩

theorem sub (h : Number D f) (k : Number D g) : Number D (fun x => f x-g x) := by
  refine recur (fun x j => f x-j) k ?_ h (fun u => u.pred.congr (fun s => Nat.sub_sub ..))
  obtain ⟨T,eT,hT⟩ := h.limit
  exact ⟨T,eT,fun x j _ => (Nat.sub_le _ j).trans (hT x)⟩

theorem le (h : Number D f) (k : Number D g) : Checks D (fun x => f x ≤ g x) :=
  (h.sub k).isZero.congr (fun _ => Nat.sub_eq_zero_iff_le)

theorem lt (h : Number D f) (k : Number D g) : Checks D (fun x => f x < g x) :=
  h.succ.le k

theorem eq (h : Number D f) (k : Number D g) : Checks D (fun x => f x = g x) :=
  ((h.le k).and (k.le h)).congr (fun _ => le_antisymm_iff.symm)

theorem mul (h : Number D f) (k : Number D g) : Number D (fun x => f x*g x) := by
  let u := fun x j => f x*j
  refine recur u k ?_ ((const _ 0).congr (fun x => (Nat.mul_zero _).symm)) ?_
  · obtain ⟨T,eT,hT⟩ := h.limit.mul k.limit
    exact ⟨T,eT,fun x j hj => (Nat.mul_le_mul_left _ hj).trans (hT x)⟩
  · exact fun hh => (hh.add (h.pull (D.original g counter u))).congr fun s => (Nat.mul_succ ..).symm

theorem pow (h : Number D f) (k : Number D g) : Number D (fun x => f x^g x) := by
  let u := fun (x : X) (j : ℕ) => f x^j
  refine recur u k ?_ ((const _ 1).congr (fun x => (pow_zero _).symm)) ?_
  · obtain ⟨T,eT,hT⟩ := h.succ.limit
    obtain ⟨U,eU,hU⟩ := k.limit
    refine ⟨fun i => T i^U i,eT.pow eU,fun x j hj => ?_⟩
    exact (Nat.pow_le_pow_left ((Nat.le_succ _).trans (hT x)) _).trans
      (Nat.pow_le_pow_right ((Nat.succ_pos _).trans_le (hT x)) (hj.trans (hU x)))
  · exact fun hh => (hh.mul (h.pull (D.original g counter u))).congr fun s => (pow_succ ..).symm

end Number

theorem Checks.all (hn : Number D n)
    (hp : Checks (D.scan n) (fun s => p s.x s.j)) :
    Checks D (fun x => ∀ j < n x, p x j) := by
  let u := fun (x : X) (i : ℕ) => ∀ j < i, p x j
  let S := Encoding.flag (id : Prop → Prop)
  have hi : Checks D (fun x => u x 0) := (Checks.trivial D True).congr
    (fun x => by simp [u])
  have he : Checks (D.state n S u) (fun s => u s.x s.j) :=
    .get ((Test.flag id).comp (D.slot n S u))
  have hs : Checks (D.state n S u) (fun s => u s.x (s.j+1)) :=
    (he.and (hp.pull (D.back n S u))).congr (fun s => Nat.forall_lt_succ_right.symm)
  exact (Relative.iterate S u hn hi.realize hs.realize).checks ((Test.flag id).pull _)

theorem Checks.any (hn : Number D n)
    (hp : Checks (D.scan n) (fun s => p s.x s.j)) :
    Checks D (fun x => ∃ j < n x, p x j) :=
  (Checks.all (p:=fun x j => ¬p x j) hn hp.not).not.congr (fun x => by simp)

def best (n : ℕ) (p : ℕ → Prop) := Nat.findGreatest p (n-1)

theorem best_zero (p : ℕ → Prop) : best 0 p = 0 := rfl

theorem best_succ (n : ℕ) (p : ℕ → Prop) :
    best (n+1) p = if p n then n else best n p := by
  cases n
  · simp [best]
  · rfl

theorem best_le (n : ℕ) (p : ℕ → Prop) : best n p ≤ n :=
  (Nat.findGreatest_le _).trans (Nat.sub_le ..)

theorem best_spec {p : ℕ → Prop} {i n : ℕ} (hi : i < n) (hp : p i) :
    best n p < n ∧ p (best n p) ∧ i ≤ best n p := by
  have hh : i ≤ n-1 := by omega
  have h := Nat.findGreatest_le (P:=p) (n-1)
  refine ⟨by unfold best; omega,Nat.findGreatest_spec hh hp,?_⟩
  exact Nat.le_findGreatest hh hp

theorem Number.best (hn : Number D n)
    (hp : Checks (D.scan n) (fun s => p s.x s.j)) :
    Number D (fun x => Deterministic.best (n x) (p x)) := by
  let u := fun x i => Deterministic.best i (p x)
  refine recur u hn ?_ (.const _ 0) ?_
  · obtain ⟨T,eT,hT⟩ := hn.limit
    exact ⟨T,eT,fun x j hj => (best_le j _).trans (hj.trans (hT x))⟩
  · intro _ h
    have hi := hn.index.pull (D.back n counter u)
    exact (hi.choose h (hp.pull (D.back n counter u))).congr fun s => (best_succ ..).symm


namespace Number

theorem div (h : Number D f) (k : Number D g) : Number D (fun x => f x/g x) := by
  let P := fun x i => i*g x ≤ f x
  have ht : Number D (fun x => Deterministic.best (f x+1) (P x)) :=
    Number.best (p:=P) h.succ ((h.succ.index.mul (k.pull (D.root _))).le (h.pull (D.root _)))
  refine ((const D 0).choose ht k.isZero).congr ?_
  intro x
  by_cases hz : g x = 0
  · simp [hz]
  · rw [ite_eq_right hz]
    obtain ⟨_,hl,hh⟩ := best_spec (p:=P x)
      (Nat.lt_succ_of_le (Nat.div_le_self (f x) (g x))) (Nat.div_mul_le_self ..)
    exact le_antisymm ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hz)).mpr hl) hh

theorem mod (h : Number D f) (k : Number D g) : Number D (fun x => f x%g x) :=
  (h.sub (k.mul (h.div k))).congr (fun _ => (Nat.mod_eq_sub_mul_div ..).symm)

theorem min (h : Number D f) (k : Number D g) : Number D (fun x => Min.min (f x) (g x)) :=
  (h.choose k (h.le k)).congr (fun _ => rfl)

theorem fib (h : Number D n) : Number D (fun x => Nat.fib (n x)) := by
  let S := counter.prod counter
  let u := fun (_ : X) (j : ℕ) => (Nat.fib j,Nat.fib (j+1))
  have hi : Relative D (S.pull (fun x => u x 0)) :=
    .of_maps (Maps.pair (Maps.unary (f:=fun _ => 0) (.const _ 0))
      (Maps.unary (f:=fun _ => 1) (.const _ 1)))
  obtain ⟨T,eT,hT⟩ := h.limit
  have hs : Relative (D.state n S u) (S.pull (fun s => u s.x (s.j+1))) := by
    have h₀ := D.slot n S u
    have hf := (Count.unary id).comp ((Maps.fst counter counter).comp h₀)
    have hg := (Count.unary id).comp ((Maps.snd counter counter).comp h₀)
    have h₁ : Number (D.state n S u) (fun s => Nat.fib s.j) :=
      .get hf
        ⟨fun i => Nat.fib (T i),eT.fib,fun s => Nat.fib_mono (s.le.trans (hT _))⟩
    have h₂ : Number (D.state n S u) (fun s => Nat.fib (s.j+1)) :=
      .get hg
        ⟨fun i => Nat.fib (T i+1),(eT.add (.const 1)).fib,fun s => Nat.fib_mono (Nat.succ_le_succ (s.le.trans (hT _)))⟩
    have h₃ := (h₁.add h₂).congr (g:=fun s => Nat.fib (s.j+2)) (fun s => Nat.fib_add_two.symm)
    exact (h₂.realize.pair h₃.realize)
  have he := Relative.iterate S u h hi hs
  have hf := (Count.unary id).comp ((Maps.fst counter counter).comp
    (Maps.pull S (fun x => u x (n x))))
  exact he.number hf
    ⟨fun i => Nat.fib (T i),eT.fib,fun x => Nat.fib_mono (hT _)⟩

end Number


end ShortGCD.Deterministic
