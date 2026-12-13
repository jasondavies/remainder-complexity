module

public import ShortGCD.Deterministic.Fast
public import ShortGCD.Deterministic.Execute

@[expose] public section

/-! # Computing the greedy split

Only consecutive Euclidean values are visible to the routine. The
test sends one saved dividend through the second chain of divisors.
-/

noncomputable section

namespace ShortGCD.Deterministic

open GreedyProbe

variable {X Y Z : Type} {A B C : Encoding X} {D : Encoding Y} {F : Encoding Z}
  {t : X → ℕ} {f : X → Y} {g : X → Z}

theorem Computed.retain (h : Computed A t B) : Computed A t (B.pair A) :=
  h.pair ((Maps.id _).computed _)

theorem Computed.yields (h : Computed A t B) (hf : Maps B D f) :
    Computed A t (D.pull f) := h.seq (hf.calculates t)

theorem Computed.product (h : Computed A t (D.pull f)) (k : Computed A t (F.pull g)) :
    Computed A t ((D.prod F).pull (fun x => (f x,g x))) := h.pair k

theorem Computed.join (h : Computed A t B)
    (hc : Computed (B.pair A) t C) : Computed A t C := h.retain.seq hc

theorem Computed.flag {p : X → Prop} (h : Computed A t B) (hp : Test B p) :
    Computed A t (.flag p) := h.after (.flag hp)

theorem Computed.natural {a : X → ℕ} (h : Computed A t B) (ha : Natural B a) :
    Computed A t (.natural a) := h.after (.natural ha)

theorem Computed.unary {a : X → ℕ} (h : Computed A t B) (ha : Count B a) :
    Computed A t (.unary a) := h.after (.unary ha)

namespace Probe

def config := Euclidean.pair.prod Euclidean.data
def step (p : Euclidean.Pair × ℕ) := (Euclidean.fixed p.1,p.2 % p.1.2)

theorem moves : Maps config config step :=
  (Euclidean.maps_fixed.comp (Maps.fst Euclidean.pair Euclidean.data)).pair
    (.natural (Natural.mod ((Natural.input id).comp (Maps.snd _ _))
      (Euclidean.second.comp (Maps.fst _ _))))

variable {e : ℕ → ℕ} {i j N n : ℕ}

theorem passes (s : Segment e N) (h : j+n+1 ≤ N) (a : ℕ) :
    step^[n] ((e j,e (j+1)),a%e j) = ((e (j+n),e (j+n+1)),scan e a j n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih (by omega),step,
      Euclidean.fixed_step (p:=(e (j+n),e (j+n+1))) (s.pos _ (by omega)).ne',
      show j+(n+1) = j+n+1 by omega,show j+n+1+1 = j+n+2 by omega,
      s.step (j+n) h,scan]
    rfl

variable {E : X → ℕ → ℕ} {u m L : X → ℕ}

/-- Observe the pair after a counted number of divisions. -/
theorem walk (s : ∀ x, Segment (E x) (L x)) (hi : ∀ x, u x+m x+1 ≤ L x)
    (ha : Natural A (fun x => E x (u x))) (hb : Natural A (fun x => E x (u x+1)))
    (hm : Count A m) (ht : ∀ x, m x ≤ t x) :
    Computed A t (Euclidean.pair.pull (fun x => (E x (u x+m x),E x (u x+m x+1)))) := by
  have h := (Euclidean.computes ha hb hm).mono ht
  have he : (fun x => Euclidean.walk (E x (u x)) (E x (u x+1)) (m x)) =
      (fun x => (E x (u x+m x),E x (u x+m x+1))) :=
    funext fun x => walk_segment (s x) (hi x)
  rw [he] at h
  exact h

/-- Apply the entire chain and test the last residue for zero. -/
theorem test (s : ∀ x, Segment (E x) (L x)) (hi : ∀ x, u x+m x+1 ≤ L x)
    (ha : Natural A (fun x => E x (u x))) (hb : Natural A (fun x => E x (u x+1)))
    {v : X → ℕ} (hv : Natural A v)
    (hm : Count A m) (ht : ∀ x, m x ≤ t x) :
    Computed A t (.flag (fun x => scan (E x) (v x) (u x) (m x) = 0)) := by
  let start := fun x => ((E x (u x),E x (u x+1)),v x % E x (u x))
  have h : Maps A config start := (Euclidean.maps_pair ha hb).pair (.natural (Natural.mod hv ha))
  have hs := (Computed.iterated h hm moves).mono ht
  apply hs.flag
  have hz : Test config (fun p => p.2 = 0) :=
    (Natural.eq_zero (Natural.input id)).comp (.snd _ _)
  exact (hz.pull _).congr (fun x => by
    change (step^[m x] (start x)).2 = 0 ↔ _
    unfold start
    rw [passes (s x) (hi x)])



theorem select (s : ∀ x, Segment (E x) (L x)) (hi : ∀ x, u x+2*m x+8+1 ≤ L x)
    (ha : Natural A (fun x => E x (u x))) (hb : Natural A (fun x => E x (u x+1)))
    (hm : Count A m) (ht : ∀ x, m x+6 ≤ t x) :
    Computed A t (Euclidean.pair.pull (fun x =>
      (E x (choose (E x) (u x) (m x)),E x (choose (E x) (u x) (m x)+1)))) := by
  let j := fun x => u x+(m x+2)
  let y := fun x => (E x (j x),E x (j x+1))
  let B := (Euclidean.pair.pull y).pair A
  have h : Computed A t (Euclidean.pair.pull y) :=
    walk s (u:=u) (fun x => by have := hi x; omega) ha hb (hm.plus 2)
      (fun x => by have := ht x; omega)
  apply h.join
  let p := fun x => scan (E x) (E x (u x)) (j x) (m x+6) = 0
  have l : Maps B Euclidean.pair y := (Maps.pull _ _).comp (.left _ _)
  have r : Maps B A id := .right _ _
  have g : Computed B t (.flag p) :=
    test (u:=j) s (fun x => by have := hi x; unfold j; omega)
      (Euclidean.first.comp l) (Euclidean.second.comp l) (ha.comp r) ((hm.plus 6).comp r) ht
  have h₁ := (Euclidean.maps_pair ha hb).comp r
  have hp := (Test.flag p).comp (Maps.left _ B)
  apply g.retain.yields
  refine (Maps.choose hp (h₁.comp (.right _ _)) (l.comp (.right _ _))).congr ?_
  intro x
  simp only [id_eq,p,y,j,choose,Nat.add_assoc]
  split <;> rfl

end Probe
end ShortGCD.Deterministic
