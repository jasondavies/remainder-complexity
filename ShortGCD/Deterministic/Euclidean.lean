module

public import ShortGCD.Deterministic.Codes

@[expose] public section

/-! # Euclidean subroutines and cutoffs

For the level search we run Euclid with absorbing termination and
a fixed cutoff. A separate routine for the final cleanup is charged
by its actual number of divisions.
-/

noncomputable section

namespace ShortGCD.Deterministic

open TotalGuess (divisions divisions_zero divisions_step)

namespace Euclidean

abbrev Pair := ℕ × ℕ
def data := Encoding.natural (id : ℕ → ℕ)
def pair := data.prod data

def step (p : Pair) : Pair := (p.2,p.1%p.2)
def fixed (p : Pair) := if p.2 = 0 then p else step p

def walk (a b n : ℕ) := fixed^[n] (a,b)
def complete (a b n : ℕ) := (walk a b n).2 = 0
def value (a b n : ℕ) := (walk a b n).1

variable {a b i n : ℕ}

theorem fixed_step {p : Pair} (hp : p.2 ≠ 0) : fixed p = step p := ite_eq_right hp

theorem still (a n : ℕ) : walk a 0 n = (a,0) :=
  Function.iterate_fixed (show fixed (a,0) = (a,0) from ite_eq_left rfl) n

theorem complete_iff : complete a b n ↔ divisions a b ≤ n := by
  induction n generalizing a b with
  | zero =>
    change b = 0 ↔ divisions a b ≤ 0
    by_cases h : b = 0
    · simp [h]
    · simp [h,divisions_step a h]
  | succ n ih =>
    by_cases h : b = 0
    · simp [complete,h,still]
    · rw [divisions_step a h,Nat.add_le_add_iff_right,← ih]
      unfold complete walk
      rw [Function.iterate_succ_apply,fixed_step (p:=(a,b)) h]
      rfl

theorem gcd_walk (a b n : ℕ) : (walk a b n).1.gcd (walk a b n).2 = a.gcd b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    by_cases h : b = 0
    · rw [h,still]
    · unfold walk
      rw [Function.iterate_succ_apply,fixed_step (p:=(a,b)) h]
      exact (ih b (a%b)).trans (by rw [Nat.gcd_comm,← Nat.gcd_rec,Nat.gcd_comm])

theorem complete_value (h : complete a b n) : value a b n = Nat.gcd a b := by
  have ht := gcd_walk a b n
  unfold complete at h
  rw [h,Nat.gcd_zero_right] at ht
  exact ht

theorem active (a b n : ℕ) (h : ∀ i < n, 0 < remainder a b (i+1)) :
    walk a b n = euclidPair a b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fixed^[n+1] (a,b) = _
    rw [Function.iterate_succ_apply',show fixed^[n] (a,b) = euclidPair a b n from
      ih (fun i hi => h _ (by omega)),fixed_step]
    · rfl
    · exact (h n (Nat.lt_succ_self _)).ne'

theorem positive (h : ¬complete a b n) : ∀ i ≤ n, 0 < remainder a b (i+1) := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hv : ¬complete a b i := fun ht => h (complete_iff.mpr ((complete_iff.mp ht).trans hi))
    rw [complete,active a b i (fun j hj => ih j hj (by omega))] at hv
    exact Nat.pos_of_ne_zero hv

theorem first : Natural pair Prod.fst := (Natural.input id).comp (Maps.fst data data)
theorem second : Natural pair Prod.snd := (Natural.input id).comp (Maps.snd data data)

theorem maps_step : Maps pair pair step :=
  Maps.pair (Maps.natural second) (Maps.natural (Natural.mod first second))

theorem maps_fixed : Maps pair pair fixed :=
  Maps.choose (Natural.eq_zero second) (.id _) maps_step

variable {X : Type} {A : Encoding X} {F : Domain X} {f g l : X → ℕ}

theorem maps_pair (h : Natural A f) (k : Natural A g) :
    Maps A pair (fun x => (f x,g x)) :=
  Maps.pair (Maps.natural h) (Maps.natural k)

theorem computes (h : Natural A f) (k : Natural A g) (u : Count A l) :
    Computed A l (pair.pull (fun x => walk (f x) (g x) (l x))) := by
  have hm := Implements.iterate (R:=fun x n y => l x ≤ n ∧ walk (f x) (g x) (l x) = y)
    (maps_pair h k) u maps_fixed (fun _ _ _ e => e)
  obtain ⟨m,K,hK,h⟩ := hm
  exact .of_run m K hK fun x => h ⟨le_rfl,rfl⟩

theorem iterate (h : Stored F f) (k : Stored F g) (u : Number F l) :
    Relative F (pair.pull (fun x => walk (f x) (g x) (l x))) := by
  have hi := (h.two k).pair u.reads
  have hf := (Natural.input f).comp ((Maps.left _ (Encoding.natural g)).comp
    (Maps.left _ (Encoding.unary l)))
  have hg := (Natural.input g).comp ((Maps.right (Encoding.natural f) _).comp
    (Maps.left _ (Encoding.unary l)))
  have hl := (Count.unary l).comp (Maps.right ((Encoding.natural f).pair (.natural g)) _)
  obtain ⟨T,eT,hT⟩ := hi
  obtain ⟨V,eV,hV⟩ := u.limit
  exact ⟨fun n => T n+V n,eT.add eV,(hT.mono (fun _ => Nat.le_add_right _ _)).seq
    ((computes hf hg hl).mono (fun x => (hV x).trans (Nat.le_add_left _ _)))⟩

theorem test (h : Stored F f) (k : Stored F g) (u : Number F l) :
    Checks F (fun x => complete (f x) (g x) (l x)) :=
  (iterate h k u).checks ((Natural.eq_zero second).pull _)

theorem read (h : Stored F f) (k : Stored F g) (u : Number F l) :
    Stored F (fun x => value (f x) (g x) (l x)) :=
  (iterate h k u).stored (first.pull _)

theorem right (h : Stored F f) (k : Stored F g) (u : Number F l) :
    Stored F (fun x => (walk (f x) (g x) (l x)).2) :=
  (iterate h k u).stored (second.pull _)

def arc (p : Pair) (n : ℕ) (q : Pair) := n = 0 ∧ step p = q

theorem steps (a b : ℕ) :
    Until (fun p => p.2 = 0) arc (a,b) (divisions a b) (a.gcd b,0) := by
  by_cases h : b = 0
  · rw [h,divisions_zero,Nat.gcd_zero_right]
    exact .stop rfl
  have ht := steps b (a%b)
  have he : b.gcd (a%b) = a.gcd b := by rw [Nat.gcd_comm,← Nat.gcd_rec,Nat.gcd_comm]
  rw [he] at ht
  rw [divisions_step a h,show divisions b (a%b)+1 = 0+1+divisions b (a%b) by omega]
  exact .more h ⟨rfl,rfl⟩ ht
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem gcd : Implements pair data (fun p n y => divisions p.1 p.2 ≤ n ∧ p.1.gcd p.2 = y) := by
  have h : Implements pair pair arc := maps_step.implements (fun _ _ _ e => e.2)
  apply ((h.loop (Natural.eq_zero second)).after
    (Q:=fun p n y => Until (fun p => p.2 = 0) arc p n (y,0))
    (Maps.fst data data) (fun _ _ _ e => ⟨_,e,rfl⟩)).weaken
  rintro ⟨a,b⟩ n _ ⟨hi,rfl⟩
  exact ⟨_,hi,steps a b⟩

end Euclidean

theorem Number.bits {X : Type} {F : Domain X} {r : X → ℕ} (hr : Number F r) :
    Number F (fun x => testBits (r x)) :=
  hr.succ.mul ((hr.succ.mul ((Number.const F 2).pow hr)).plus 3)

end ShortGCD.Deterministic
