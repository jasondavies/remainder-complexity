module

public import ShortGCD.Deterministic.Execute

@[expose] public section

/-! # Linear-time counter and timeout operations

The arithmetic used here belongs to the scheduler. Its costs have
to be controlled even at the highest levels, where an unbounded
search would be too expensive.
-/

noncomputable section

namespace ShortGCD.Deterministic

variable {X Y : Type} {A B : Encoding X} {C : Encoding Y} {f g t : X → ℕ}
  {p : X → Prop}

theorem Computed.iterated {start : X → Y} {step : Y → Y}
    (ha : Maps A C start) (ht : Count A t) (hs : Maps C C step) :
    Computed A t (C.pull (fun x => step^[t x] (start x))) := by
  have h : Implements A C (fun x n y => t x ≤ n ∧ step^[t x] (start x) = y) :=
    .iterate ha ht hs (fun _ _ _ h => h)
  obtain ⟨m,K,hK,hm⟩ := h
  exact .of_run m K hK (fun _ => hm ⟨le_rfl,rfl⟩)

namespace Count

theorem plus (h : Count A f) (k : ℕ) : Count A (fun x => f x+k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.inc

theorem minus (h : Count A f) (k : ℕ) : Count A (fun x => f x-k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.dec.congr (fun x => Nat.sub_sub ..)

theorem times (h : Count A f) (k : ℕ) :
    Computed A f (.unary (fun x => k*f x)) := by
  let step := fun n => n+k
  have e (j : ℕ) : step^[j] 0 = k*j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',ih,Nat.mul_succ]
  have u : Maps A Number.counter (fun _ => 0) := .unary (.const _ 0)
  have v : Maps Number.counter Number.counter step := .unary ((Count.unary id).plus k)
  exact (Computed.iterated u h v).after
    (.unary (((Count.unary id).pull (fun x => step^[f x] 0)).congr (fun x => e _)))

theorem compare (h : Count A f) (k : Count A g) :
    Computed A g (.flag (fun x => f x ≤ g x)) := by
  let step := fun n : ℕ => n-1
  have e (a j : ℕ) : step^[j] a = a-j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih]; exact Nat.sub_sub ..
  have u : Maps A Number.counter f := .unary h
  have v : Maps Number.counter Number.counter step := .unary (Count.unary id).dec
  apply (Computed.iterated u k v).after
  exact .flag ((Count.eq_zero ((Count.unary id).pull (fun x => step^[g x] (f x)))).congr
    (fun x => by rw [e]; exact Nat.sub_eq_zero_iff_le))

open Position in
theorem half (h : Count A f) : Computed A f (.unary (fun x => f x / 2)) := by
  let u := fun x => f x / 2
  let left := fun s : Position u => f s.x - 2*s.j
  let P := (Encoding.unary left).pair (.unary Position.j)
  have l : Count P left := (Count.unary left).comp (.left _ _)
  have j : Count P Position.j := (Count.unary Position.j).comp (.right _ _)
  apply Computed.mono (t:=u) _ (fun x => Nat.div_le_self _ _)
  apply Computed.loop P
  · exact Maps.both (.unary (h.congr fun x => by simp [left,Position.start])) (.unary (.const _ 0))
  · exact l.dec.eq_zero.congr fun s => by
      have hs := s.le
      unfold stop left
      dsimp [u] at *
      omega
  · refine Maps.both (.unary ((Count.dec (l.restrict _)).dec.congr ?_)) (.unary (Count.inc (j.restrict _)))
    intro s
    change f s.val.x - 2*s.val.j - 1 - 1 = f s.val.x - 2*(s.val.j+1)
    omega
  · exact .unary (j.pull _)

end Count


namespace Routine

variable {S T : Shape} (m : Routine S T)

def atTime (v : Env S) (n : ℕ) := m.tick^[n] (m.boot v)

theorem capture {start : X → Env S}
    (hs : Maps A (.plain S) start) (ht : Count A t) :
    Computed A t (m.frame.pull (fun x => m.atTime (start x) (t x))) :=
  .iterated (m.init.comp hs) ht m.maps_tick

theorem Done.unique {m : Routine S T} {s : m.State} {n l : ℕ} {v w : Env T}
    (a : m.Done s n v) (b : m.Done s l w) : v = w :=
  (a.mono (Nat.le_max_left n l)).result.2.symm.trans
    (b.mono (Nat.le_max_right n l)).result.2

theorem Runs.success {m : Routine S T} {u : Env S} {v : Env T} {n l : ℕ}
    (h : m.Runs u n v) (hle : n ≤ l) :
    m.halt (m.atTime u l) ∧ m.read (m.atTime u l) = v := Done.result (h.mono hle)

theorem Runs.consistent {m : Routine S T} {u : Env S} {v : Env T} {n l : ℕ}
    (h : m.Runs u n v) (hh : m.halt (m.atTime u l)) :
    m.read (m.atTime u l) = v :=
  Done.unique (Done.of_result hh rfl) h

end Routine

open GreedyProbe

/-- A local search returns a suggestion with a speed score. Its
running time must be uniform at a given level. Correctness is needed
only at a genuine Euclidean interval with the indicated ratio bounds,
and only when the score reaches the target. -/
structure Search where
  m : Routine Level.input.shape Offer.view.shape
  T : ℕ → ℕ
  choose : Level → Offer
  works : ∀ w, m.Runs (Level.input.store w) (T w.r) (Offer.view.store (choose w))
  score : ∀ w, (choose w).d ≤ w.r
  sound : ∀ {e : ℕ → ℕ} {N i r p h : ℕ}, Segment e N → i+span r ≤ N → 4 ≤ r →
    0 < p → p ≤ (choose (Level.atNode e i r)).d → 2*r ≤ h →
    e i ≤ 4*factor p r*e (i+span r) → e i ≤ factor p h*Nat.gcd (e i) (e (i+1)) →
    (choose (Level.atNode e i r)).solves (65*2^h) (Nat.gcd (e i) (e (i+1)))
  supply : ∀ p, ∃ R, ∀ r ≥ R, ∀ (e : ℕ → ℕ) (N i : ℕ), Segment e N →
    i+span r ≤ N → e i ≤ 4*factor p r*e (i+span r) →
    p ≤ (choose (Level.atNode e i r)).d

namespace Search

def basic (m : Routine Level.input.shape Offer.view.shape) (T : ℕ → ℕ)
    (ht : ∀ w, m.Runs (Level.input.store w) (T w.r) (Offer.view.store w.choice)) : Search where
  m := m
  T := T
  choose := Level.choice
  works := ht
  score := Level.speed_bound
  sound := by
    intro e N i r p h s hn hr hp hd hh ha hl
    have hk : p ≤ r := hd.trans (Level.speed_bound _)
    have hw := span_length hr
    have hu := ratio_at_level s hn ha hk (Nat.zero_le _)
    rw [Nat.add_zero] at hu
    exact (Level.atNode e i r).sound hp hd hh (s.desc i (by omega)).le hu hl
  supply := fun p => Level.supply p p

theorem exists_search : Nonempty Search := by
  obtain ⟨m,T,h⟩ := Level.search
  exact ⟨basic m T h⟩

open scoped Classical
variable (s : Search) (w : Level) (n : ℕ)

def after := s.m.atTime (Level.input.store w) n

def result := if s.m.halt (s.after w n) then s.choose w else Offer.empty

theorem cases : s.result w n = s.choose w ∨ s.result w n = Offer.empty := by
  unfold result
  split <;> simp

theorem complete (h : s.T w.r ≤ n) : s.result w n = s.choose w :=
  ite_eq_left ((s.works w).success h).1

theorem computed {w : X → Level} (hw : Maps A Level.input w) (hn : Count A f) :
    Computed A f (Offer.view.pull (fun x => s.result (w x) (f x))) := by
  let z := fun x => s.after (w x) (f x)
  have h := s.m.capture hw.store hn
  apply h.after
  have h₁ := s.m.out.comp (Maps.pull s.m.frame z)
  have h₂ := (Offer.none (s.m.frame.pull z)).store
  have h₃ := Maps.choose (s.m.test.pull z) h₁ h₂
  refine Maps.unpack (B:=Offer.view) (f:=fun x => s.result (w x) (f x)) (h₃.congr ?_)
  intro x
  unfold result
  change (if s.m.halt (z x) then _ else _) = Offer.view.store (if s.m.halt (z x) then _ else _)
  split
  · rename_i hm
    exact (s.works (w x)).consistent hm
  · rfl

end Search
end ShortGCD.Deterministic
