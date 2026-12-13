module

public import ShortGCD.Deterministic.Euclidean
public import ShortGCD.Deterministic.Window

@[expose] public section

/-! # Certificates for opening a block

Two short programs propose the base pair. Further programs are
replayed as needed to supply sums and pure multiples. If Euclid on
the proposed pair finishes early, we check two cleanup runs instead.
No irrationality assumption is made on any register value.
-/

noncomputable section

namespace ShortGCD.Deterministic

open TotalGuess (divisions)
open ShortGCD.Deterministic.Euclidean (complete value complete_iff complete_value)
open Words

def cutoff (r : ℕ) := 2*testBits r+1
def allowance (r : ℕ) := 8*testBits r+6

structure Ticket where
  a : ℕ
  b : ℕ
  z : ℕ
  r : ℕ
  t : ℕ
  left : ℕ
  right : ℕ
  added : ℕ
  pure : ℕ

namespace Ticket

variable (u : Ticket)

def x := Code.result u.a u.b u.left u.r
def y := Code.result u.a u.b u.right u.r

def fetch (v i : ℕ) := Code.result u.a u.b (Digits.get (Code.count u.r) v i) u.r
def U := u.fetch u.added
def V := u.fetch u.pure

def early := complete u.x u.y (cutoff u.r)
def m := value u.x u.y (cutoff u.r)
def mid := value u.a u.m (allowance u.r)
def result := value u.b u.mid (allowance u.r)
def clean := complete u.a u.m (allowance u.r) ∧ complete u.b u.mid (allowance u.r)

def base := 0 < u.a ∧ u.b ≤ u.a ∧ u.z ≤ u.y ∧ 0 < u.y ∧ u.y < u.x ∧
  Code.check u.a u.b u.z u.left u.r ∧ Code.check u.a u.b u.z u.right u.r

def verifies := SumTest (u.U 0) u.x u.y ∧
  (∀ j < u.t, SumTest (u.U (j+1)) (u.U j) u.x) ∧
  (∀ j < u.t+1, u.z ≤ u.U j ∧ u.U j ≤ u.a) ∧
  (∀ j < u.t, MulTest u.U j (u.V j) u.y)

def accepts := u.base ∧ (u.early → u.clean) ∧ (¬u.early → u.verifies)

def Fits := u.left < Code.count u.r ∧ u.right < Code.count u.r ∧
  u.added < Code.count u.r^(u.t+1) ∧ u.pure < Code.count u.r^(u.t+1)

theorem candidate (h : u.base) (ha : u.a ≤ ratio u.r*u.z) :
    Candidate u.a u.b u.z u.r u.x u.y := by
  obtain ⟨_,hb,hz,hy,ho,hl,hr⟩ := h
  exact candidate_of_available hb ha (Code.available hl) (Code.available hr) hz hy ho

theorem bounded (h : u.base) (ha : u.a ≤ ratio u.r*u.z) : u.x ≤ u.a :=
  ((Code.available h.2.2.2.2.2.1).valid h.2.1 ha).2

theorem divides (h : u.base) (ha : u.a ≤ ratio u.r*u.z) :
    Nat.gcd u.a u.b ∣ Nat.gcd u.x u.y := by
  have v := u.candidate h ha
  exact Nat.dvd_gcd v.row₁.dvd v.row₂.dvd

theorem m_eq (he : u.early) : u.m = Nat.gcd u.x u.y := complete_value he

theorem cleaned (h : u.accepts) (ha : u.a ≤ ratio u.r*u.z) (he : u.early) :
    u.result = Nat.gcd u.a u.b := by
  have hh := h.2.1 he
  have hm : u.mid = Nat.gcd u.a u.m := complete_value hh.1
  rw [result,complete_value hh.2,hm,u.m_eq he,← Nat.gcd_assoc,Nat.gcd_comm u.b]
  exact Nat.gcd_eq_left (u.divides h.1 ha)

theorem long (he : ¬u.early) : 2*testBits u.r+1 < divisions u.x u.y :=
  lt_of_not_ge (fun h => he (complete_iff.mpr h))

theorem cleaned_later (h : u.accepts) (ha : u.a ≤ ratio u.r*u.z) (he : ¬u.early) :
    let g := Nat.gcd u.x u.y
    Nat.gcd u.b (Nat.gcd u.a g) = Nat.gcd u.a u.b ∧
      divisions u.a g + divisions u.b (Nat.gcd u.a g) ≤ allowance u.r :=
  (u.candidate h.1 ha).cleanup h.1.1 (u.long he)

theorem exact_sums (h : u.accepts) (ha : u.a ≤ ratio u.r*u.z) (he : ¬u.early) :
    ∀ j ≤ u.t, u.U j = sums u.x u.y j := by
  obtain ⟨h₀,h₁,h₂,_⟩ := h.2.2 he
  exact (u.candidate h.1 ha).verify ha (u.long he)
    ⟨h₀,h₁,fun i hi => (h₂ _ (Nat.lt_succ_of_le hi)).1,
      fun i hi => (h₂ _ (Nat.lt_succ_of_le hi)).2⟩

theorem exact_pure (h : u.accepts) (ha : u.a ≤ ratio u.r*u.z) (he : ¬u.early)
    {j : ℕ} (hj : j < u.t) : u.V j = (j+2)*u.x := by
  have hs := u.exact_sums h ha he
  exact ((h.2.2 he).2.2.2 j hj).sound (hs j hj.le) (hs _ hj)
    (h.1.2.2.2.1.trans h.1.2.2.2.2.1)

/-- Choose the register containing `k*x`, or `k*x+y` for a displaced slot. -/
def load (b : Bool) (k : ℕ) :=
  if k = 0 then (if b then u.y else 0) else
  if b then u.U (k-1) else if k = 1 then u.x else u.V (k-2)

theorem loaded (h : u.accepts) (ha : u.a ≤ ratio u.r*u.z) (he : ¬u.early)
    (b : Bool) {k : ℕ} (hk : k ≤ u.t+1) :
    u.load b k = k*u.x+(if b then u.y else 0) := by
  cases k with
  | zero => simp [load]
  | succ k =>
    cases b
    · cases k with
      | zero => simp [load]
      | succ k =>
        have ht := u.exact_pure h ha he (show k < u.t by omega)
        simpa [load] using ht
    · simpa [load,sums] using u.exact_sums h ha he k (by omega)

end Ticket


namespace Ticket

variable {a b z r t : ℕ}

theorem pack {U : ℕ → ℕ} (h : ∀ j ≤ t, Available a b z r (U j)) :
    ∃ v < Code.count r^(t+1), ∀ j ≤ t,
      Code.result a b (Digits.get (Code.count r) v j) r = U j := by
  have H (j : ℕ) : ∃ f < Code.count r, j ≤ t → Code.result a b f r = U j := by
    by_cases hj : j ≤ t
    · obtain ⟨f,hf,_,he⟩ := Code.represent (h j hj)
      exact ⟨_,hf,fun _ => he⟩
    · exact ⟨0,pow_pos Code.pos _,fun he => (hj he).elim⟩
  choose f hf he using H
  obtain ⟨v,hv,hu⟩ := Digits.encode (Code.count r) (pow_pos Code.pos _) (t+1) f (fun j _ => hf j)
  refine ⟨v,hv,fun j hj => ?_⟩
  rw [hu _ (Nat.lt_succ_of_le hj)]
  exact he _ hj

theorem from_seeds (hs : Seeds a b z r (t+2)) (ha : 0 < a) (hb : b ≤ a) (hr : a ≤ ratio r*z) :
    ∃ u : Ticket, u.a = a ∧ u.b = b ∧ u.z = z ∧ u.r = r ∧ u.t = t ∧ u.Fits ∧ u.accepts := by
  obtain ⟨x,y,hz,hy,ho,hcost,h⟩ := hs
  have hx : Available a b z r x := by
    simpa using h 1 0 (by omega) (by omega) (by decide)
  have hy' : Available a b z r y := by
    simpa using h 0 1 (by omega) (by omega) (by decide)
  have hu (i : ℕ) (hi : i ≤ t) : Available a b z r (sums x y i) := by
    simpa [sums] using h (i+1) 1 (by omega) (by omega) (by omega)
  have hv (i : ℕ) (hi : i ≤ t) : Available a b z r ((i+2)*x) := by
    simpa using h (i+2) 0 (by omega) (by omega) (by omega)
  obtain ⟨l,hl,cl,el⟩ := Code.represent hx
  obtain ⟨k,hk,ck,ek⟩ := Code.represent hy'
  obtain ⟨s,hs,es⟩ := pack hu
  obtain ⟨v,hv,ev⟩ := pack hv
  let u : Ticket := ⟨a,b,z,r,t,l,k,s,v⟩
  have he₁ : u.x = x := el
  have he₂ : u.y = y := ek
  have he₃ : ∀ j ≤ t, u.U j = sums x y j := es
  have he₄ : ∀ j ≤ t, u.V j = (j+2)*x := ev
  refine ⟨u,rfl,rfl,rfl,rfl,rfl,⟨hl,hk,hs,hv⟩,?_,?_,?_⟩
  · unfold base
    rw [he₁,he₂]
    exact ⟨ha,hb,hz,hy,ho,cl,ck⟩
  · intro he
    have hm : u.m = x.gcd y := by rw [u.m_eq he,he₁,he₂]
    have hh : divisions a (x.gcd y) + divisions b (a.gcd (x.gcd y)) ≤ allowance r := hcost.2
    have ha' : complete u.a u.m (allowance u.r) := by
      rw [hm]
      exact complete_iff.mpr ((Nat.le_add_right ..).trans hh)
    refine ⟨ha',?_⟩
    rw [mid,complete_value ha',hm]
    exact complete_iff.mpr ((Nat.le_add_left ..).trans hh)
  · intro _
    have ch := Chain.complete (last:=t) hy ho (hz.trans ho.le) ((hu t le_rfl).valid hb hr).2
    unfold verifies
    rw [he₁,he₂,he₃ 0 (by omega)]
    refine ⟨ch.first,?_,?_,?_⟩
    · intro j hj
      change j < t at hj
      rw [he₃ _ hj,he₃ j hj.le]
      exact ch.step j hj
    · intro j hj
      have hj' : j ≤ t := Nat.le_of_lt_succ hj
      rw [he₃ j hj']
      exact ⟨ch.lower _ hj',ch.upper _ hj'⟩
    · intro j hj
      change j < t at hj
      unfold MulTest
      rw [he₃ j hj.le,he₃ _ hj,he₄ _ hj.le]
      exact MulTest.complete j ho

end Ticket


namespace Ticket

variable {X Y : Type} {F : Domain X} {G : Domain Y} {u : X → Ticket} {f g j : X → ℕ}

structure Known (F : Domain X) (u : X → Ticket) : Prop where
  a : Stored F (fun x => (u x).a)
  b : Stored F (fun x => (u x).b)
  z : Stored F (fun x => (u x).z)
  r : Number F (fun x => (u x).r)
  t : Number F (fun x => (u x).t)
  left : Number F (fun x => (u x).left)
  right : Number F (fun x => (u x).right)
  added : Number F (fun x => (u x).added)
  pure : Number F (fun x => (u x).pure)

theorem sum_check (hj : Stored F j) (hf : Stored F f) (hg : Stored F g) :
    Checks F (fun x => SumTest (j x) (f x) (g x)) :=
  (hf.lt hj).and (((hj.mod hf).eq hg).and ((hj.mod hg).eq (hf.mod hg)))

namespace Known

variable (h : Known F u)
include h

theorem pull {v : Y → X} (hv : Refines G F v) : Known G (fun y => u (v y)) :=
  ⟨h.a.pull hv,h.b.pull hv,h.z.pull hv,h.r.pull hv,h.t.pull hv,h.left.pull hv,h.right.pull hv,
    h.added.pull hv,h.pure.pull hv⟩

theorem x : Stored F (fun x => (u x).x) := Code.reads h.a h.b h.left h.r
theorem y : Stored F (fun x => (u x).y) := Code.reads h.a h.b h.right h.r

theorem U (hj : Number F j) : Stored F (fun x => (u x).U (j x)) :=
  Code.reads h.a h.b (Digits.computed (Code.knows_count h.r) h.added hj) h.r

theorem V (hj : Number F j) : Stored F (fun x => (u x).V (j x)) :=
  Code.reads h.a h.b (Digits.computed (Code.knows_count h.r) h.pure hj) h.r

theorem base : Checks F (fun x => (u x).base) :=
  h.a.pos.and ((h.b.le h.a).and ((h.z.le h.y).and (h.y.pos.and ((h.y.lt h.x).and
    ((Code.guards h.a h.b h.z h.left h.r).and (Code.guards h.a h.b h.z h.right h.r))))))

theorem early : Checks F (fun x => (u x).early) :=
  Euclidean.test h.x h.y (h.r.bits.times 2).succ

theorem m : Stored F (fun x => (u x).m) :=
  Euclidean.read h.x h.y (h.r.bits.times 2).succ

theorem budget : Number F (fun x => allowance (u x).r) := (h.r.bits.times 8).plus 6

theorem mid : Stored F (fun x => (u x).mid) := Euclidean.read h.a h.m h.budget
theorem result : Stored F (fun x => (u x).result) := Euclidean.read h.b h.mid h.budget

theorem clean : Checks F (fun x => (u x).clean) :=
  (Euclidean.test h.a h.m h.budget).and (Euclidean.test h.b h.mid h.budget)

theorem verifies : Checks F (fun x => (u x).verifies) := by
  unfold Ticket.verifies
  refine (sum_check (h.U (.const _ 0)) h.x h.y).and (Checks.and ?_ (Checks.and ?_ ?_))
  · refine Checks.below h.t ?_
    intro Y G v j hv hj
    have k := h.pull hv
    exact sum_check (k.U hj.succ) (k.U hj) k.x
  · refine Checks.below h.t.succ ?_
    intro Y G v j hv hj
    have k := h.pull hv
    exact (k.z.le (k.U hj)).and ((k.U hj).le k.a)
  · refine Checks.below h.t ?_
    intro Y G v j hv hj
    have k := h.pull hv
    exact ((k.U hj).lt (k.V hj)).and (((k.U hj.succ).mod (k.V hj)).eq k.y)

theorem accepts : Checks F (fun x => (u x).accepts) :=
  h.base.and ((h.early.imp h.clean).and (h.early.not.imp h.verifies))

theorem load (b : Bool) (hj : Number F j) : Stored F (fun x => (u x).load b (j x)) := by
  cases b
  · exact (Stored.zero _).choose (h.x.choose (h.V (hj.sub (.const F 2)))
      (hj.eq (.const F 1))) hj.isZero
  · exact h.y.choose (h.U hj.pred) hj.isZero

end Known

end Ticket
end ShortGCD.Deterministic
