module

public import ShortGCD.Deterministic.Bisect

@[expose] public section

/-! # One level of a path

On entering a node, the program has the local Euclidean pair, the
level and distance from the root, their powers of two, and the best
offer seen above the node. The segment and index are hidden.
-/

noncomputable section

namespace ShortGCD.Deterministic

open GreedyProbe

namespace Offer

def better (a b : Offer) := if a.d ≤ b.d then b else a

theorem better_cases (a b : Offer) : better a b = a ∨ better a b = b := by
  unfold better
  split <;> simp

theorem better_score (a b : Offer) : (better a b).d = max a.d b.d := by
  unfold better
  split
  · exact (max_eq_right (by assumption)).symm
  · exact (max_eq_left (le_of_not_ge (by assumption))).symm

variable {X : Type} {A : Encoding X} {t : X → ℕ} {u v : X → Offer}

theorem compare (hu : Maps A view u) (hv : Maps A view v)
    (ht : ∀ x, (v x).d ≤ t x) :
    Computed A t (view.pull (fun x => better (u x) (v x))) := by
  have ha : Count A (fun x => (u x).d) := score.comp hu
  have hb : Count A (fun x => (v x).d) := score.comp hv
  have h := (ha.compare hb).mono ht
  exact h.retain.yields (.choose ((Test.flag _).comp (.left _ _))
    (hv.comp (.right _ _)) (hu.comp (.right _ _)))

end Offer

structure Node where
  e : ℕ → ℕ
  N : ℕ
  i : ℕ
  r : ℕ
  j : ℕ
  best : Offer
  seg : Segment e N
  high : 4 ≤ r
  room : i+span r+1 ≤ N
  limit : best.d ≤ r+j

namespace Node

variable (x : Node)

def h := x.r+x.j
def size := 2^x.r
def fuel := 2^x.j
def cost := x.size+x.fuel
def pair := (x.e x.i,x.e (x.i+1))
def level := Level.atNode x.e x.i x.r

def scores : Encoding Node := (Encoding.unary r).pair (.unary j)
def powers : Encoding Node := (Encoding.unary size).pair (.unary fuel)
def view := ((Euclidean.pair.pull pair).pair scores).pair (powers.pair (Offer.view.pull best))

theorem local_pair : Maps view Euclidean.pair pair :=
  (Maps.pull _ _).comp ((Maps.left _ _).comp (.left _ _))

theorem left : Natural view (fun x => x.e x.i) := Euclidean.first.comp local_pair
theorem right : Natural view (fun x => x.e (x.i+1)) := Euclidean.second.comp local_pair

theorem height : Count view r :=
  (Count.unary r).comp ((Maps.left _ _).comp ((Maps.right _ _).comp (.left _ _)))

theorem depth : Count view j :=
  (Count.unary j).comp ((Maps.right _ _).comp ((Maps.right _ _).comp (.left _ _)))

theorem width : Count view size :=
  (Count.unary size).comp ((Maps.left _ _).comp ((Maps.left _ _).comp (.right _ _)))

theorem budget : Count view fuel :=
  (Count.unary fuel).comp ((Maps.right _ _).comp ((Maps.left _ _).comp (.right _ _)))

theorem saved : Maps view Offer.view best :=
  (Maps.pull _ _).comp ((Maps.right _ _).comp (.right _ _))

theorem supply {X : Type} {A : Encoding X} {u : X → Node}
    (hp : Maps A Euclidean.pair (fun x => (u x).pair))
    (hr : Count A (fun x => (u x).r)) (hj : Count A (fun x => (u x).j))
    (hs : Count A (fun x => (u x).size)) (hf : Count A (fun x => (u x).fuel))
    (hb : Maps A Offer.view (fun x => (u x).best)) : Maps A view u :=
  Maps.both (.both (Maps.unpull hp) (.both (.unary hr) (.unary hj)))
    (.both (.both (.unary hs) (.unary hf)) (Maps.unpull hb))

theorem affordable : x.h ≤ x.cost :=
  Nat.add_le_add (Nat.lt_two_pow_self (n:=x.r)).le (Nat.lt_two_pow_self (n:=x.j)).le

theorem can_pay : x.fuel ≤ x.cost := Nat.le_add_left _ _
theorem can_walk : x.size ≤ x.cost := Nat.le_add_right _ _

theorem input : Computed view cost (Level.input.pull level) := by
  have hz := Probe.walk (E:=e) (u:=i) (L:=N) (m:=fun x => span x.r) (t:=cost)
    seg room left right (width.minus 8) (fun x => (Nat.sub_le _ _).trans x.can_walk)
  exact hz.retain.yields (Level.supply_input (left.comp (.right _ _))
    (right.comp (.right _ _)) ((Euclidean.first.pull _).comp (.left _ _))
    (height.comp (.right _ _)))

variable (s : Search)

def offer := if x.r ≤ x.j then s.result x.level x.fuel else Offer.empty
def winner := x.best.better (x.offer s)

theorem offer_cases : (x.offer s = s.choose x.level ∧ x.r ≤ x.j) ∨ x.offer s = Offer.empty := by
  unfold offer
  split
  · rename_i hj
    exact (s.cases x.level x.fuel).imp_left (fun h => ⟨h,hj⟩)
  · exact Or.inr rfl

theorem offer_le : (x.offer s).d ≤ x.r := by
  rcases x.offer_cases s with ⟨h,_⟩|h
  · rw [h]; exact s.score _
  · rw [h]; exact Nat.zero_le _

theorem cap : (x.winner s).d ≤ x.h := by
  rw [winner,Offer.better_score]
  exact max_le x.limit ((x.offer_le s).trans (Nat.le_add_right ..))



theorem search : Computed view cost (Offer.view.pull (fun x => x.offer s)) := by
  let f := fun x : Node => s.result x.level x.fuel
  have h : Computed view cost (Offer.view.pull f) := by
    apply input.join
    exact (s.computed ((Maps.pull _ _).comp (.left _ _)) (budget.comp (.right _ _))).mono can_pay
  have k := (height.compare depth).mono (u:=cost)
    (fun x => Nat.lt_two_pow_self.le.trans x.can_pay)
  exact (k.pair h).yields (Maps.choose ((Test.flag _).comp (.left _ _))
    ((Maps.pull _ f).comp (.right _ _)) (Offer.none _))

theorem choose_best : Computed view cost (Offer.view.pull (fun x => x.winner s)) := by
  apply (search s).join
  exact Offer.compare (saved.comp (.right _ _)) ((Maps.pull _ _).comp (.left _ _))
    (fun x => (x.offer_le s).trans (Nat.lt_two_pow_self.le.trans x.can_walk))

def stop := x.r = 4

theorem test_stop : Test view stop := (height.minus 4).eq_zero.congr fun x => by
  unfold stop
  have := x.high
  omega

abbrev Active := {x : Node // ¬x.stop}

namespace Active

variable (z : Active)

theorem large : 4 ≤ z.val.r-1 := by
  have h := z.property
  unfold stop at h
  have := z.val.high
  omega

def half := 2^(z.val.r-1)
def m := span (z.val.r-1)
def pos := choose z.val.e z.val.i (m z)

theorem size_eq : z.val.size = 2*half z := by
  unfold size half
  rw [← pow_succ',Nat.sub_add_cancel (by have := z.val.high; omega)]

theorem space : z.val.i+2*m z+8+1 ≤ z.val.N := by
  have he := span_step (large z)
  rw [Nat.sub_add_cancel (by have := z.val.high; omega)] at he
  have hr := z.val.room
  rw [he] at hr
  unfold m
  omega

def down : Node where
  e := z.val.e
  N := z.val.N
  i := pos z
  r := z.val.r - 1
  j := z.val.j + 1
  best := z.val.winner s
  seg := z.val.seg
  high := large z
  room := Nat.add_le_add_right (choose_bounds _ _ _).2 1 |>.trans (space z)
  limit := (z.val.cap s).trans (by unfold h; have := z.val.high; omega)

theorem same : (down s z).h = z.val.h := by
  unfold h down
  have := z.val.high
  dsimp
  omega

def start := view.restrict (fun x => ¬x.stop)
def time (z : Active) := z.val.cost

theorem width_half : Computed start time (.unary half) := by
  have hs : Count start (fun z => z.val.size) := width.restrict _
  apply (hs.half.mono (u:=time) (fun z => z.val.can_walk)).unary
  exact (Count.unary _).congr (fun z => by
    change z.val.size / 2 = half z
    rw [size_eq]
    omega)

theorem subpair : Computed start time (Euclidean.pair.pull (fun z => (down s z).pair)) := by
  apply width_half.join
  have h : Maps ((Encoding.unary half).pair start) view (fun z => z.val) :=
    (Maps.pull _ _).comp (.right _ _)
  have hm : Count ((Encoding.unary half).pair start) m :=
    ((Count.unary half).minus 8).comp (.left _ _)
  exact Probe.select (E:=fun z => z.val.e) (L:=fun z => z.val.N) (u:=fun z => z.val.i)
    (fun z => z.val.seg) space (left.comp h) (right.comp h) hm
    (fun z => by
      have h₁ := span_add (large z)
      have h₂ := size_eq z
      apply le_trans _ z.val.can_walk
      unfold m
      unfold half at h₂
      omega)



theorem times : Computed start time (powers.pull (down s)) := by
  have hf : Count start (fun z => z.val.fuel) := budget.restrict _
  have h := (hf.times 2).mono (u:=time) (fun z => z.val.can_pay)
  have he (z : Active) : 2*z.val.fuel = (down s z).fuel := (pow_succ' _ _).symm
  apply (width_half.pair h).yields
  refine Maps.both (.unary ((Count.unary half).comp (.left _ _))) (.unary ?_)
  exact ((Count.unary (fun z : Active => 2*z.val.fuel)).comp (.right _ _)).congr he

theorem scores_step : Maps start scores (down s) := by
  have hr : Count start (fun z => z.val.r) := height.restrict _
  have hj : Count start (fun z => z.val.j) := depth.restrict _
  exact Maps.both (.unary hr.dec) (.unary hj.inc)

theorem transition : Computed start time (view.pull (down s)) := by
  have hp : Computed start time (((Euclidean.pair.pull pair).pair scores).pull (down s)) :=
    (subpair s).pair ((scores_step s).calculates _)
  have hb : Computed start time (Offer.view.pull (fun z => (down s z).best)) :=
    (choose_best s).pull Subtype.val
  exact hp.pair ((times s).pair hb)

end Active

def body (x : Node) (n : ℕ) (y : Node) :=
  ∃ h : ¬x.stop, n = x.cost ∧ Active.down s ⟨x,h⟩ = y

theorem run : Implements view view (Until stop (body s)) := by
  have h : Implements Active.start view
      (fun x n y => n = x.val.cost ∧ Active.down s x = y) :=
    Implements.after (Active.transition s) (Maps.pull _ _) (fun x _ _ e =>
      ⟨x,⟨e.1.ge,rfl⟩,e.2⟩)
  have g : Implements view view (body s) := h.guard (fun _ _ _ h => h)
  exact g.loop test_stop

end Node
end ShortGCD.Deterministic
