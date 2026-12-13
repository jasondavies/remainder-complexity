module

public import ShortGCD.Deterministic.Ticket

@[expose] public section

/-! # Deterministic search at a single level

The input consists of three Euclidean values and a unary level.
The search takes the largest eligible speed. A zero score denotes
failure. A positive immediate answer denotes early termination.
-/

noncomputable section

namespace ShortGCD.Deterministic

open Words GreedyProbe
open scoped Classical

/-- The input at a node of the greedy path. -/
structure Level where
  a : ℕ
  b : ℕ
  z : ℕ
  r : ℕ

/-- An output of the search, possibly unsuccessful. -/
structure Offer where
  d : ℕ
  a : ℕ
  b : ℕ
  quick : ℕ
  cells : SlotName → ℕ

namespace Offer

def empty : Offer := ⟨0,0,0,0,fun _ => 0⟩

def memory : Encoding (SlotName → ℕ) :=
  .mkPair (fun i s => (s i:ℝ)) (J:=Empty) Empty.elim

def view : Encoding Offer :=
  (Encoding.unary d).pair ((Encoding.natural quick).pair
    ((Euclidean.pair.pull (fun o => (o.a,o.b))).pair (memory.pull cells)))

theorem score : Count view d := (Count.unary _).comp (.left _ _)

theorem immediate : Natural view quick :=
  (Natural.input _).comp ((Maps.left _ _).comp (.right _ _))

theorem pair : Maps view Euclidean.pair (fun o => (o.a,o.b)) :=
  (Maps.pull Euclidean.pair (fun o : Offer => (o.a,o.b))).comp
    ((Maps.left _ (memory.pull cells)).comp ((Maps.right (Encoding.natural quick) _).comp
      (.right (Encoding.unary d) _)))

theorem registers : Maps view memory cells :=
  (Maps.pull memory cells).comp
    ((Maps.right _ _).comp ((Maps.right _ _).comp (.right _ _)))

theorem none (A : Encoding X) : Maps A view (fun _ => empty) := by
  have h : Maps A memory (fun _ => empty.cells) :=
    Maps.tuple (fun _ => Natural.zero _) (fun j => j.elim)
  exact Maps.both (Maps.unary (.const A 0)) (.both (Maps.natural (.zero A))
    (.both (Euclidean.maps_pair (.zero A) (.zero A)) h))

end Offer

namespace Level

def view := Euclidean.pair.prod ((Euclidean.data).prod Number.counter)
def input : Encoding Level := view.pull (fun w => ((w.a,w.b),w.z,w.r))
def context : Domain Level := ⟨input,r⟩

variable (w : Level)

def radix := 1+w.r+span w.r+Code.count w.r^(w.r+1)
def count := w.radix^11
def get (v j : ℕ) := Digits.get w.radix v j

def specs (d v : ℕ) : Specs :=
  ⟨d,w.get v 0,⟨w.get v 1,w.get v 2,w.get v 3,w.get v 4⟩⟩

def proposal (v : ℕ) : Ticket :=
  let p := Euclidean.walk w.a w.b (w.get v 6)
  ⟨p.1,p.2,w.z,w.r,w.get v 5,w.get v 7,w.get v 8,w.get v 9,w.get v 10⟩

def eligible (d v : ℕ) :=
  let s := w.specs d v
  let u := w.proposal v
  d ≤ w.r ∧ s.n ≤ w.r ∧ u.t ≤ w.r ∧ 2*w.get v 6 ≤ span w.r ∧
  s.Valid ∧ (∀ i, s.initial i ≤ u.t+1) ∧ u.accepts

def possible (d : ℕ) := ∃ v < w.count, w.eligible d v

def speed := best (w.r+1) w.possible
def witness := best w.count (w.eligible w.speed)

def displaced : SlotName → Bool
  | .inr (.inr true) => true
  | _ => false

def offer (d : ℕ) (s : Specs) (u : Ticket) : Offer :=
  ⟨d,u.a,u.b,if u.early then u.result else 0,
    fun i => u.load (displaced i) (s.initial i)⟩

def make (d v : ℕ) := offer d (w.specs d v) (w.proposal v)

def choice := w.make w.speed w.witness

theorem score : w.choice.d = w.speed := rfl

theorem speed_bound : w.choice.d ≤ w.r := by
  change Nat.findGreatest _ (w.r+1-1) ≤ w.r
  exact Nat.findGreatest_le _

theorem best_speed {d : ℕ} (h : w.possible d) : d ≤ w.choice.d := by
  obtain ⟨v,hv,he⟩ := h
  exact (best_spec (n:=w.r+1) (p:=w.possible) (Nat.lt_succ_of_le he.1) ⟨v,hv,he⟩).2.2

theorem chosen (h : 0 < w.choice.d) : w.eligible w.speed w.witness := by
  have hs : 0 < Nat.findGreatest w.possible (w.r+1-1) := h
  obtain ⟨d,_,hd,hp⟩ := Nat.findGreatest_pos.mp hs
  have he : w.possible w.speed := Nat.findGreatest_spec hd hp
  obtain ⟨v,hv,hv'⟩ := he
  exact (best_spec hv hv').2.1

theorem supply_input {A : Encoding X} {u : X → Level}
    (ha : Natural A (fun x => (u x).a)) (hb : Natural A (fun x => (u x).b))
    (hz : Natural A (fun x => (u x).z)) (hr : Count A (fun x => (u x).r)) :
    Maps A input u :=
  (Euclidean.maps_pair ha hb).pair ((Maps.natural (n:=id) (f:=fun x => (u x).z) hz).pair
    (Maps.unary (n:=id) (f:=fun x => (u x).r) hr))

end Level

variable {X Y : Type} {F : Domain X} {G : Domain Y} {w : X → Level} {d v : X → ℕ}

structure KnownLevel (F : Domain X) (w : X → Level) : Prop where
  a : Stored F (fun x => (w x).a)
  b : Stored F (fun x => (w x).b)
  z : Stored F (fun x => (w x).z)
  r : Number F (fun x => (w x).r)

namespace KnownLevel

variable (h : KnownLevel F w)
include h

theorem pull {u : Y → X} (hu : Refines G F u) : KnownLevel G (fun y => w (u y)) :=
  ⟨h.a.pull hu,h.b.pull hu,h.z.pull hu,h.r.pull hu⟩

theorem span : Number F (fun x => GreedyProbe.span (w x).r) :=
  ((Number.const F 2).pow h.r).sub (.const F 8)

theorem radix : Number F (fun x => (w x).radix) :=
  (((Number.const F 1).add h.r).add h.span).add ((Code.knows_count h.r).pow h.r.succ)

theorem count : Number F (fun x => (w x).count) := h.radix.powC 11

theorem get (hv : Number F v) (i : ℕ) : Number F (fun x => (w x).get (v x) i) :=
  Digits.computed h.radix hv (.const _ i)

theorem specs (hd : Number F d) (hv : Number F v) :
    Metadata F (fun x => (w x).specs (d x) (v x)) :=
  ⟨hd,h.get hv 0,h.get hv 1,h.get hv 2,h.get hv 3,h.get hv 4⟩

omit h in
private theorem assemble {a b z r t i l k j q : X → ℕ}
    (ha : Stored F a) (hb : Stored F b) (hz : Stored F z) (hr : Number F r)
    (ht : Number F t) (hi : Number F i) (hl : Number F l) (hk : Number F k)
    (hj : Number F j) (hq : Number F q) :
    Ticket.Known F (fun x => let y := Euclidean.walk (a x) (b x) (i x)
                             ⟨y.1,y.2,z x,r x,t x,l x,k x,j x,q x⟩) :=
  ⟨Euclidean.read ha hb hi,Euclidean.right ha hb hi,hz,hr,ht,hl,hk,hj,hq⟩

theorem proposal (hv : Number F v) : Ticket.Known F (fun x => (w x).proposal (v x)) :=
  assemble h.a h.b h.z h.r (h.get hv 5) (h.get hv 6) (h.get hv 7) (h.get hv 8)
    (h.get hv 9) (h.get hv 10)

theorem eligible (hd : Number F d) (hv : Number F v) :
    Checks F (fun x => (w x).eligible (d x) (v x)) := by
  have s := h.specs hd hv
  have u := h.proposal hv
  exact (hd.le h.r).and ((s.n.le h.r).and ((u.t.le h.r).and
    ((((h.get hv 6).times 2).le h.span).and (s.valid.and
      ((Checks.fixed (p:=fun x i => ((w x).specs (d x) (v x)).initial i ≤
        ((w x).proposal (v x)).t+1) (fun i => (s.initial i).le u.t.succ)).and u.accepts)))))

theorem possible (hd : Number F d) : Checks F (fun x => (w x).possible (d x)) :=
  Checks.some (p:=fun x v => (w x).eligible (d x) v) h.count
    (fun hu hv => (h.pull hu).eligible (hd.pull hu) hv)

theorem speed : Number F (fun x => (w x).speed) :=
  Number.best (p:=fun x d => (w x).possible d) h.r.succ
    ((h.pull (F.root _)).possible h.r.succ.index)

theorem witness : Number F (fun x => (w x).witness) :=
  Number.best (p:=fun x v => (w x).eligible (w x).speed v) h.count
    ((h.pull (F.root _)).eligible (h.speed.pull (F.root _)) h.count.index)


omit h in
private theorem collect {u : X → Ticket} {S : X → Specs}
    (hd : Number F d) (k : Ticket.Known F u) (s : Metadata F S) :
    Relative F (Offer.view.pull (fun x => Level.offer (d x) (S x) (u x))) := by
  let out := fun x => Level.offer (d x) (S x) (u x)
  have ha : Relative F (Euclidean.pair.pull (fun x => ((u x).a,(u x).b))) :=
    k.a.realize.pair k.b.realize
  have hc : Relative F (Offer.memory.pull (fun x => (out x).cells)) :=
    Stored.array (v:=fun i f => f i) (u:=fun x => (out x).cells)
      (fun i => k.load (Level.displaced i) (s.initial i))
  have he := k.result.choose (.zero _) k.early
  have e := hd.reads.pair (Relative.pair he (ha.pair hc))
  apply e.after
  exact Maps.both (Maps.unary ((Count.unary d).comp (.left _ _)))
    (.both (Maps.natural ((Natural.input (fun x => (out x).quick)).comp
        ((Maps.left _ _).comp (.right _ _))))
      (.both
        (Maps.unpull ((Maps.pull Euclidean.pair (fun x => ((u x).a,(u x).b))).comp
          ((Maps.left _ _).comp ((Maps.right _ _).comp (.right _ _)))))
        (Maps.unpull ((Maps.pull Offer.memory (fun x => (out x).cells)).comp
          ((Maps.right _ _).comp ((Maps.right _ _).comp (.right _ _)))))))

theorem output : Relative F (Offer.view.pull (fun x => (w x).choice)) :=
  collect h.speed (h.proposal h.witness) (h.specs h.speed h.witness)

end KnownLevel

namespace Level

theorem read_input : KnownLevel context id := by
  have h := Maps.pull view (fun w : Level => ((w.a,w.b),w.z,w.r))
  have h₁ := (Maps.fst Euclidean.pair (Euclidean.data.prod Number.counter)).comp h
  have h₂ := (Maps.snd Euclidean.pair (Euclidean.data.prod Number.counter)).comp h
  exact ⟨.get (Euclidean.first.comp h₁),.get (Euclidean.second.comp h₁),
    .get ((Natural.input id).comp ((Maps.fst _ _).comp h₂)),
    .get ((Count.unary id).comp ((Maps.snd _ _).comp h₂)) ⟨id,.identity,fun _ => le_rfl⟩⟩

/-- The full search time is bounded at each level independently of
the size of the Euclidean values. -/
theorem elementary_search : ∃ (m : Routine input.shape Offer.view.shape) (T : ℕ → ℕ),
    Elementary T ∧ ∀ w, m.Runs (input.store w) (T w.r) (Offer.view.store w.choice) :=
  read_input.output.run

theorem search : ∃ (m : Routine input.shape Offer.view.shape) (T : ℕ → ℕ),
    ∀ w, m.Runs (input.store w) (T w.r) (Offer.view.store w.choice) := by
  obtain ⟨m,T,_,h⟩ := elementary_search
  exact ⟨m,T,h⟩

end Level
end ShortGCD.Deterministic
