module

public import ShortGCD.Deterministic.Path

@[expose] public section

/-! # A path as a subroutine

The path takes two consecutive Euclidean values and two counters
for the height and its power of two. The promise in the specification
is used only to justify the running time and result.
-/

noncomputable section

namespace ShortGCD.Deterministic

open GreedyProbe

structure Job where
  a : ℕ
  b : ℕ
  h : ℕ

namespace Job

variable (w : Job)

def size := 2^w.h
def value := Nat.gcd w.a w.b
def pair := (w.a,w.b)
def view := ((Euclidean.pair.pull pair).pair (.unary h)).pair (.unary size)

theorem operands : Maps view Euclidean.pair pair :=
  (Maps.pull _ _).comp ((Maps.left _ _).comp (.left _ _))

theorem left : Natural view a := Euclidean.first.comp operands
theorem right : Natural view b := Euclidean.second.comp operands
theorem height : Count view h := (Count.unary h).comp ((Maps.right _ _).comp (.left _ _))
theorem width : Count view size := (Count.unary size).comp (.right _ _)

theorem supply {X : Type} {A : Encoding X} {u : X → Job}
    (hp : Maps A Euclidean.pair (fun x => (u x).pair))
    (hh : Count A (fun x => (u x).h)) (hs : Count A (fun x => (u x).size)) :
    Maps A view u :=
  Maps.both (.both (Maps.unpull hp) (.unary hh)) (.unary hs)

def atIndex (e : ℕ → ℕ) (i h : ℕ) : Job := ⟨e i,e (i+1),h⟩

structure Root where
  e : ℕ → ℕ
  N : ℕ
  i : ℕ
  h : ℕ
  seg : Segment e N
  high : 4 ≤ h
  room : i+span h+1 ≤ N

namespace Root

variable (u : Root)

def job := atIndex u.e u.i u.h

def node : Node := ⟨u.e,u.N,u.i,u.h,0,Offer.empty,u.seg,u.high,u.room,Nat.zero_le _⟩

def input := view.pull job

theorem maps : Maps input Node.view node := by
  have h := Maps.pull view job
  exact Node.supply (operands.comp h) (height.comp h) (.const _ 0)
    (width.comp h) (.const _ 1) (Offer.none _)

theorem common_eq : common u.e = u.job.value :=
  (u.seg.gcd _ (by have := u.room; omega)).symm

end Root

variable (s : Search)

def ready := ∃ (u : Root) (p : ℕ), u.job = w ∧ 0 < p ∧ Node.Invariant s p u.node

theorem prepared {e : ℕ → ℕ} {N i h p : ℕ} (seg : Segment e N) (hp : 0 < p)
    (high : 4 ≤ h) (room : i+span h+1 ≤ N) (hen : ∃ k, Enough s p h k)
    (hi : e i ≤ factor p h * common e)
    (hr : ∀ k, 4 ≤ k → k ≤ h →
       let t := follow e k i (h-k)
       e t ≤ 4*factor p k*e (t+span k)) :
    (atIndex e i h).ready s := by
  let u : Root := ⟨e,N,i,h,seg,high,room⟩
  refine ⟨u,p,rfl,hp,⟨hi,hr⟩,?_,?_⟩
  · exact fun h => (hp.not_ge h).elim
  · obtain ⟨k,hk⟩ := hen
    exact Or.inr ⟨k,(show k ≤ h by have := hk.2.1; omega),hk⟩

theorem fast : Implements view Euclidean.data
    (fun w n g => w.ready s ∧ w.size ≤ n ∧ w.value = g) := by
  have h : Implements Root.input Euclidean.data (fun u => Node.works s u.node) :=
    (Node.program s).before Root.maps (fun _ _ _ e => e)
  obtain ⟨m,K,hK,hm⟩ := h
  refine ⟨m,K*69,by positivity,?_⟩
  rintro _ n _ ⟨⟨u,p,rfl,hp,hi⟩,hl,rfl⟩
  rw [Nat.mul_assoc]
  exact hm (x:=u) ⟨p,hp,hi,Nat.mul_le_mul_left _ hl,u.common_eq⟩

end Job
end ShortGCD.Deterministic
