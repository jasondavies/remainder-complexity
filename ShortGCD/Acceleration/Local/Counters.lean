module

public import ShortGCD.Acceleration.Local.Time
public import ShortGCD.Deterministic.Ticket

@[expose] public section

/-! # Arithmetic and tests in a local search

Exponentiation is used with a fixed exponent or with a separate
proof that the resulting counter fits the time limit.
-/

noncomputable section

namespace ShortGCD.Acceleration.Local

open Deterministic
open scoped Classical

variable {X : Type} {D : Domain X} {f g n : X → ℕ} {p : X → ℕ → Prop}

namespace Counter

abbrev counter := Encoding.unary (id : ℕ → ℕ)

/-- Primitive recursion for a counter with a bound on the intermediate
values. The index and the current value are both available. -/
theorem recur (u : X → ℕ → ℕ) (hn : Counter D n)
    (hb : ∃ T : X → ℕ, Bound D.level T ∧ ∀ x j, j ≤ n x → u x j ≤ T x)
    (hi : Counter D (fun x => u x 0))
    (hs : let F := D.state n counter u
          Counter F (fun s => u s.x s.j) → Counter F (fun s => u s.x (s.j+1))) :
    Counter D (fun x => u x (n x)) := by
  obtain ⟨T,eT,hT⟩ := hb
  have hh : Counter (D.state n counter u) (fun s => u s.x s.j) :=
    .get ((Count.unary id).comp (D.slot n counter u))
      ((eT.pull (fun s => ((D.original n counter u).same s).le)).of_le (fun s => hT _ _ s.le))
  have h := Fast.iterate counter u hn hi.realize (hs hh).realize
  exact h.number ((Count.unary id).pull _) (eT.of_le fun x => hT x _ le_rfl)

theorem add (h : Counter D f) (k : Counter D g) : Counter D (fun x => f x+g x) := by
  refine recur (fun x j => f x+j) k ?_ h (fun u => u.succ)
  exact ⟨_,h.limit.add k.limit,fun _ _ hj => Nat.add_le_add_left hj _⟩

theorem sub (h : Counter D f) (k : Counter D g) : Counter D (fun x => f x-g x) := by
  refine recur (fun x j => f x-j) k ?_ h (fun u => u.pred.congr (fun s => Nat.sub_sub ..))
  exact ⟨_,h.limit,fun _ j _ => Nat.sub_le _ j⟩

theorem le (h : Counter D f) (k : Counter D g) : Checked D (fun x => f x ≤ g x) :=
  (h.sub k).isZero.congr (fun _ => Nat.sub_eq_zero_iff_le)

theorem lt (h : Counter D f) (k : Counter D g) : Checked D (fun x => f x < g x) :=
  h.succ.le k

theorem eq (h : Counter D f) (k : Counter D g) : Checked D (fun x => f x = g x) :=
  ((h.le k).and (k.le h)).congr (fun _ => le_antisymm_iff.symm)

theorem mul (h : Counter D f) (k : Counter D g) : Counter D (fun x => f x*g x) := by
  let u := fun x j => f x*j
  refine recur u k ?_ ((const _ 0).congr (fun x => (Nat.mul_zero _).symm)) ?_
  · exact ⟨_,h.limit.mul k.limit,fun _ _ hj => Nat.mul_le_mul_left _ hj⟩
  · exact fun hh => (hh.add (h.pull (D.original g counter u))).congr fun s => (Nat.mul_succ ..).symm

theorem power (h : Counter D f) (j : ℕ) : Counter D (fun x => f x^j) := by
  induction j with
  | zero => simpa using const D 1
  | succ j ih => simpa only [pow_succ] using ih.mul h

theorem exp (h : Counter D f) (he : Bound D.level (fun x => 2^f x)) :
    Counter D (fun x => 2^f x) := by
  refine recur (fun _ j => 2^j) h ⟨_,he,fun _ _ hj => Nat.pow_le_pow_right (by decide) hj⟩
    (.const _ 1) ?_
  exact fun u => (u.add u).congr fun _ => by rw [pow_succ,mul_two]

theorem scale (h : Counter D D.level) (C : ℕ) :
    Counter D (fun x => 2^(C*(D.level x+1))) :=
  ((const _ C).mul h.succ).exp (.scale _ C)

theorem times (h : Counter D f) (k : ℕ) : Counter D (fun x => k*f x) := (const _ k).mul h

theorem plus (h : Counter D f) (k : ℕ) : Counter D (fun x => f x+k) := h.add (const _ k)

end Counter

theorem Counter.best (hn : Counter D n)
    (hp : Checked (D.scan n) (fun s => p s.x s.j)) :
    Counter D (fun x => Deterministic.best (n x) (p x)) := by
  let u := fun x i => Deterministic.best i (p x)
  refine recur u hn ?_ (.const _ 0) ?_
  · exact ⟨_,hn.limit,fun _ j hj => (best_le j _).trans hj⟩
  · intro _ h
    have hi := hn.index.pull (D.back n counter u)
    exact (hi.choose h (hp.pull (D.back n counter u))).congr fun s => (best_succ ..).symm


namespace Counter

theorem div (h : Counter D f) (k : Counter D g) : Counter D (fun x => f x/g x) := by
  let P := fun x i => i*g x ≤ f x
  have ht : Counter D (fun x => Deterministic.best (f x+1) (P x)) :=
    Counter.best (p:=P) h.succ ((h.succ.index.mul (k.pull (D.root _))).le (h.pull (D.root _)))
  refine ((const D 0).choose ht k.isZero).congr ?_
  intro x
  by_cases hz : g x = 0
  · simp [hz]
  · rw [ite_eq_right hz]
    obtain ⟨_,hl,hh⟩ := best_spec (p:=P x)
      (Nat.lt_succ_of_le (Nat.div_le_self (f x) (g x))) (Nat.div_mul_le_self ..)
    exact le_antisymm ((Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hz)).mpr hl) hh

theorem mod (h : Counter D f) (k : Counter D g) : Counter D (fun x => f x%g x) :=
  (h.sub (k.mul (h.div k))).congr (fun _ => (Nat.mod_eq_sub_mul_div ..).symm)

end Counter

variable {F : Domain X} {l : X → ℕ}

theorem Checked.fixed {I : Type} [Finite I] {p : X → I → Prop}
    (h : ∀ i, Checked F (fun x => p x i)) : Checked F (fun x => ∀ i, p x i) := by
  classical
  let _ := Fintype.ofFinite I
  have a (s : Finset I) : Checked F (fun x => ∀ i ∈ s, p x i) := by
    induction s using Finset.induction_on with
    | empty => exact (Checked.trivial F True).congr (by simp)
    | insert i s _ ih => exact ((h i).and ih).congr (by simp)
  exact (a Finset.univ).congr (by simp)

theorem Checked.below {k : ℕ} (h : ∀ j, j < k → Checked F (fun x => p x j)) :
    Checked F (fun x => ∀ j < k, p x j) :=
  (Checked.fixed (p:=fun x (j : Fin k) => p x j.val) (fun j => h _ j.isLt)).congr
    (fun _ => Fin.forall_iff)

open Deterministic.Euclidean

namespace Value

theorem iterate (h : Value F f) (k : Value F g) (u : Counter F l) :
    Fast F (pair.pull (fun x => walk (f x) (g x) (l x))) := by
  have hi := (h.two k).pair u.reads
  have hf := (Natural.input f).comp ((Maps.left _ (Encoding.natural g)).comp
    (Maps.left _ (Encoding.unary l)))
  have hg := (Natural.input g).comp ((Maps.right (Encoding.natural f) _).comp
    (Maps.left _ (Encoding.unary l)))
  have hl := (Count.unary l).comp (Maps.right ((Encoding.natural f).pair (.natural g)) _)
  exact hi.seq u.limit (computes hf hg hl)

theorem test (h : Value F f) (k : Value F g) (u : Counter F l) :
    Checked F (fun x => complete (f x) (g x) (l x)) :=
  (iterate h k u).checks ((Natural.eq_zero second).pull _)

theorem read (h : Value F f) (k : Value F g) (u : Counter F l) :
    Value F (fun x => value (f x) (g x) (l x)) :=
  (iterate h k u).stored (first.pull _)

end Value

end ShortGCD.Acceleration.Local
