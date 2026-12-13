module

public import ShortGCD.Deterministic.Supply
public import ShortGCD.Deterministic.Engine

@[expose] public section

/-! # Executing a selected offer

The fast program has a single entry point. It either takes the
immediate answer or processes the prepared registers, followed by
two ordinary Euclidean computations.
-/

noncomputable section

namespace ShortGCD.Deterministic

open Words GreedyProbe
open TotalGuess (divisions)
open scoped Classical

namespace Offer

def prepared (v : SlotName → ℕ) (j m : ℕ) :=
  ∃ u : Start, v = u.value ∧ u.solves j m

def finish (a b m n g : ℕ) :=
  divisions a m + divisions b (Nat.gcd a m) ≤ n ∧ Nat.gcd b (Nat.gcd a m) = g

def solves (o : Offer) (t g : ℕ) :=
  if o.quick = 0 then
    ∃ m j n, j+n ≤ t ∧ prepared o.cells j m ∧ finish o.a o.b m n g
  else o.quick = g

theorem prepared_program : Implements memory Euclidean.data prepared := by
  obtain ⟨m,K,hK,hm⟩ := Start.engine_slots
  refine ⟨m,K,hK,?_⟩
  rintro _ j g ⟨u,rfl,hu⟩
  have he : memory.store u.value = Start.slots.store u := by
    funext k i
    cases k
    · rfl
    · exact Empty.elim i
  rw [he]
  exact hm hu

def saved := Euclidean.data.prod Euclidean.pair

theorem reorder : Maps saved (Euclidean.pair.prod Euclidean.data)
    (fun p => ((p.2.1,p.1),p.2.2)) := by
  have h := Maps.fst Euclidean.data Euclidean.pair
  have g := Maps.snd Euclidean.data Euclidean.pair
  exact Maps.pair (((Maps.fst _ _).comp g).pair h) ((Maps.snd _ _).comp g)

theorem swap : Maps Euclidean.pair Euclidean.pair (fun p => (p.2,p.1)) :=
  (Maps.snd Euclidean.data Euclidean.data).pair (Maps.fst _ _)

theorem cleanup : Implements saved Euclidean.data
    (fun p n g => finish p.2.1 p.2.2 p.1 n g) := by
  have h : Implements (Euclidean.pair.prod Euclidean.data) Euclidean.data
      (fun p n g => finish p.1.1 p.2 p.1.2 n g) := by
    apply (Euclidean.gcd.keep Euclidean.data).seq
      (Euclidean.gcd.before (Q:=fun p n g => divisions p.2 p.1 ≤ n ∧ Nat.gcd p.2 p.1 = g)
        swap (fun _ _ _ e => e))
    rintro ⟨⟨a,m⟩,b⟩ n g ⟨ht,he⟩
    exact ⟨(Nat.gcd a m,b),_,_,ht,⟨⟨le_rfl,rfl⟩,rfl⟩,le_rfl,he⟩
  exact h.before reorder (fun _ _ _ e => e)

theorem run : Implements view Euclidean.data solves := by
  apply (Natural.eq_zero immediate).implements
  · have h : Implements view Euclidean.data (fun o t g =>
        ∃ m j n, j+n ≤ t ∧ prepared o.cells j m ∧ finish o.a o.b m n g) := by
      have k := (prepared_program.keep Euclidean.pair)
      apply (k.before (Q:=fun o n y => prepared o.cells n y.1 ∧ (o.a,o.b) = y.2)
        (registers.pair pair) (fun _ _ _ e => e)).seq cleanup
      rintro o t g ⟨m,j,n,ht,hj,hn⟩
      exact ⟨(m,o.a,o.b),j,n,ht,⟨hj,rfl⟩,hn⟩
    apply h.before (Maps.pull view Subtype.val)
    intro o n g ho
    simpa only [solves,ite_eq_left o.property] using ho
  · exact (Maps.natural (n:=id) (f:=fun o => o.val.quick) (immediate.restrict _)).implements
      (fun o _ _ e => by simpa only [solves,ite_eq_right o.property] using e)

end Offer

theorem square_linear (r : ℕ) : (r+1)^2 ≤ 4*2^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rcases r with _|_|r
    · decide
    · decide
    rw [pow_succ 2,← Nat.mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    nlinarith only [Nat.zero_le r, Nat.zero_le (r*r)]

theorem cleanup_time {h r : ℕ} (hr : 2*r ≤ h) : allowance r ≤ 62*2^h := by
  have h₁ := Nat.mul_le_mul_right (2^r) (square_linear r)
  rw [Nat.mul_assoc,← pow_add] at h₁
  have h₂ : 2^(r+r) ≤ 2^h := Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : r < 2^h := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : r ≤ h))
  have he : testBits r = (r+1)^2*2^r + (r+1)*3 := by unfold testBits; ring
  unfold allowance
  omega

namespace Level

theorem slots (u : Ticket) (s : Specs) (d : ℕ)
    (ha : u.accepts) (hr : u.a ≤ ratio u.r*u.z) (he : ¬u.early)
    (hs : ∀ j, s.initial j ≤ u.t+1) (v : Start)
    (h₁ : v.x = u.x) (h₂ : v.y = u.y) (h₃ : v.P.toSpecs = s) :
    (offer d s u).cells = v.value := by
  subst s
  funext i
  change u.load (displaced i) (v.P.initial i) = _
  rw [u.loaded ha hr he (displaced i) (hs i),← h₁,← h₂]
  rcases i with a|b|(_|_) <;> simp [displaced,Start.value,Specs.initial]



theorem bound_walk {a b : ℕ} (hb : b ≤ a) (i : ℕ) :
    (Euclidean.walk a b i).1 ≤ a := by
  induction i generalizing a b with
  | zero => exact le_rfl
  | succ i ih =>
    by_cases h : b = 0
    · rw [h,Euclidean.still]
    unfold Euclidean.walk
    rw [Function.iterate_succ_apply,Euclidean.fixed_step (p:=(a,b)) h]
    exact (ih (Nat.mod_lt a (Nat.pos_of_ne_zero h)).le).trans hb

theorem use_offer (u : Ticket) (s : Specs) {p h g : ℕ} (hd : p ≤ s.d)
    (hh : 2*u.r ≤ h) (hr : u.a ≤ ratio u.r*u.z)
    (hl : u.a ≤ factor p h*Nat.gcd u.a u.b)
    (hg : Nat.gcd u.a u.b = g)
    (hn : s.n ≤ u.r) (hv : s.Valid) (hc : ∀ j, s.initial j ≤ u.t+1) (ho : u.accepts) :
    (offer s.d s u).solves (65*2^h) g := by
  have hpos : 0 < u.a := ho.1.1
  by_cases he : u.early
  · have hf := (u.cleaned ho hr he).trans hg
    have hq : (offer s.d s u).quick = g := by
      change (if u.early then u.result else 0) = _
      rw [ite_eq_left he,hf]
    rw [Offer.solves,hq,ite_eq_right]
    exact hg ▸ (Nat.gcd_pos_of_pos_left u.b hpos).ne'
  have hq : (offer s.d s u).quick = 0 := ite_eq_right he
  rw [Offer.solves,ite_eq_left hq]
  have hy : 0 < u.y := ho.1.2.2.2.1
  have hx : u.y < u.x := ho.1.2.2.2.2.1
  let v : Start := ⟨⟨s,hv⟩,u.x,u.y,hy.trans hx,hx.le⟩
  have hvx : v.x ≤ 2^(v.P.d*2^h)*Nat.gcd v.x v.y := by
    refine (u.bounded ho.1 hr).trans (hl.trans (Nat.mul_le_mul ?_ ?_))
    · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hd)
    · exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hy.trans hx)) (u.divides ho.1 hr)
  have hstep : s.n ≤ 2^h :=
    le_trans hn ((show u.r ≤ h by omega).trans Nat.lt_two_pow_self.le)
  have htime : allowance u.r ≤ 62*2^h := cleanup_time hh
  refine ⟨Nat.gcd u.x u.y,s.n+2*2^h,allowance u.r,by omega,?_,?_⟩
  · exact ⟨v,slots u s _ ho hr he hc v rfl rfl rfl,2^h,hvx,le_rfl,rfl⟩
  · have c := u.cleaned_later ho hr he
    exact ⟨c.2,c.1.trans hg⟩

theorem pair_bounds (a b z r t i l k j q : ℕ) (hb : b ≤ a) :
    let y := Euclidean.walk a b i
    let u : Ticket := ⟨y.1,y.2,z,r,t,l,k,j,q⟩
    Nat.gcd u.a u.b = Nat.gcd a b ∧ u.a ≤ a :=
  ⟨Euclidean.gcd_walk a b i, bound_walk hb i⟩

theorem bounds (w : Level) (v : ℕ) (hb : w.b ≤ w.a) :
    let u := w.proposal v
    Nat.gcd u.a u.b = Nat.gcd w.a w.b ∧ u.a ≤ w.a :=
  pair_bounds w.a w.b w.z w.r (w.get v 5) (w.get v 6) (w.get v 7) (w.get v 8)
    (w.get v 9) (w.get v 10) hb

theorem sound_code (w : Level) {p h d v : ℕ} (hd : p ≤ d)
    (he : w.eligible d v)
    (hh : 2*w.r ≤ h) (hb : w.b ≤ w.a) (ha : w.a ≤ ratio w.r*w.z)
    (hl : w.a ≤ factor p h*Nat.gcd w.a w.b) :
    (w.make d v).solves (65*2^h) (Nat.gcd w.a w.b) := by
  let u := w.proposal v
  let s := w.specs d v
  obtain ⟨_,hn,_,_,hv,hc,ho⟩ := he
  have hg : Nat.gcd u.a u.b = Nat.gcd w.a w.b := (w.bounds v hb).1
  have ht : u.a ≤ w.a := (w.bounds v hb).2
  have hr : u.a ≤ ratio u.r*u.z := ht.trans ha
  exact use_offer u s hd hh hr ((ht.trans hl).trans_eq (by rw [hg])) hg hn hv hc ho

/-- A positive score at least `p` gives a correct result within the
path's budget, under the two ratio bounds used by the selection proof. -/
theorem sound (w : Level) {p h : ℕ} (hp : 0 < p) (hd : p ≤ w.choice.d)
    (hh : 2*w.r ≤ h) (hb : w.b ≤ w.a) (ha : w.a ≤ ratio w.r*w.z)
    (hl : w.a ≤ factor p h*Nat.gcd w.a w.b) :
    w.choice.solves (65*2^h) (Nat.gcd w.a w.b) :=
  w.sound_code (d:=w.speed) (v:=w.witness) hd (w.chosen (hp.trans_le hd)) hh hb ha hl

end Level
end ShortGCD.Deterministic
