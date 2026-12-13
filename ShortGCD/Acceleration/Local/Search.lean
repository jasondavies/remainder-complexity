module

public import ShortGCD.Acceleration.Local.Schedule

@[expose] public section

/-! # Local search with a linear score threshold

At a genuine window we can use the immediate answer, complete a
short cleanup after the arithmetic simulation, or transfer all
registers to the word engine. In the last case the charge includes
the ordinary divisions that recover the original gcd.
-/

noncomputable section

namespace ShortGCD.Acceleration.Local

open Deterministic GreedyProbe
open Packet (Result)
open scoped Classical

namespace Schedule

variable (s : Schedule) {w : Level} {v : Level → Result} {h p r : ℕ}

def quick (w : Level) (b : Result) :=
  if (selected s.H w).early then finish w (selected s.H w).m
  else if b.quick = 0 then 0 else finish w b.quick

def offer (v : Level → Result) (w : Level) : Offer :=
  ⟨s.score w.r,w.a,w.b,s.quick w (v w),(v w).cells⟩

theorem computed (hv : Fast Level.context (Result.view.pull v)) :
    Fast Level.context (Offer.view.pull (s.offer v)) := by
  have ha := Access.read_input
  have t := ha.selected s.H
  have hr : Value Level.context (fun w => (v w).quick) :=
    hv.stored (Result.quick_read.pull v)
  have hd : Counter Level.context (fun w => s.score w.r) :=
    ha.r.div (.const _ s.divisor)
  have hq : Value Level.context (fun w => s.quick w (v w)) :=
    (ha.finish t.m).choose ((Value.zero _).choose (ha.finish hr) hr.isZero) t.early
  have hp : Fast Level.context (Euclidean.pair.pull (fun w => (w.a,w.b))) :=
    ha.a.realize.pair ha.b.realize
  have hc : Fast Level.context (Offer.memory.pull (fun w => (v w).cells)) := by
    have hm : Maps (Result.view.pull v) Offer.memory (fun w => (v w).cells) :=
      Maps.tuple (fun i => (Result.read i).pull v) (fun j => j.elim)
    exact hv.after hm
  apply (hd.reads.pair (Fast.pair hq (hp.pair hc))).after
  exact Maps.both (Maps.unary ((Count.unary (fun w : Level => s.score w.r)).comp (.left _ _)))
    (.both (Maps.natural ((Natural.input (fun w => s.quick w (v w))).comp
        ((Maps.left _ _).comp (.right _ _))))
      (.both
        (Maps.unpull ((Maps.pull Euclidean.pair (fun w : Level => (w.a,w.b))).comp
          ((Maps.left _ _).comp ((Maps.right _ _).comp (.right _ _)))))
        (Maps.unpull ((Maps.pull Offer.memory (fun w => (v w).cells)).comp
          ((Maps.right _ _).comp ((Maps.right _ _).comp (.right _ _)))))))

theorem immediate (hw : Ample s.H w)
    (hq : s.quick w (v w) = Nat.gcd w.a w.b) (t : ℕ) :
    (s.offer v w).solves t (Nat.gcd w.a w.b) := by
  have hn : (s.offer v w).quick ≠ 0 :=
    hq.trans_ne (Nat.gcd_pos_of_pos_left w.b hw.pos).ne'
  rw [Offer.solves,ite_eq_right hn]
  exact hq

/-- Separate the cost calculation from the construction of the
registers. The three terms pay for setup, blocks, and cleanup. -/
theorem charge {n t q : ℕ} (hn : n ≤ q) (ht : t ≤ 62*q) :
    n+2*q+t ≤ 65*q := by omega

theorem fits {o : Offer} {b : Words.Start} {m : ℕ}
    (hq : o.quick = 0) (hv : o.cells = b.value) (hd : p ≤ b.P.d)
    (hn : b.P.n ≤ 2^h) (hx : b.x ≤ o.a) (hg : b.x.gcd b.y = m)
    (hm : Nat.gcd o.a o.b ∣ m) (hl : o.a ≤ factor p h*Nat.gcd o.a o.b)
    (hf : Offer.finish o.a o.b m (Deterministic.allowance r) (Nat.gcd o.a o.b))
    (hh : 2*r ≤ h) :
    o.solves (65*2^h) (Nat.gcd o.a o.b) := by
  have hi : Nat.gcd o.a o.b ≤ b.x.gcd b.y :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ b.pos) (hg.symm ▸ hm)
  have hk : factor p h ≤ 2^(b.P.d*2^h) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hd)
  rw [Offer.solves,ite_eq_left hq]
  exact ⟨m,b.P.n+2*2^h,Deterministic.allowance r,charge hn (cleanup_time hh),
    ⟨b,hv,2^h,hx.trans (hl.trans (Nat.mul_le_mul hk hi)),le_rfl,hg⟩,hf⟩

/-- The gcd and cleanup guarantees of an accepted long candidate. -/
theorem cleanup {H : ℕ} (t : Attempt H)
    (hw : Ample H t.w) (ha : t.accepts) (he : ¬t.early) :
    Offer.finish t.w.a t.w.b t.gcd (Deterministic.allowance t.w.r)
      (Nat.gcd t.w.a t.w.b) := by
  have hf := (t.candidate hw ha.1).cleanup hw.pos (t.long he)
  exact ⟨hf.2,hf.1⟩

theorem same_gcd {H : ℕ} (p : Packet.Pair) (t : Attempt H) (hx : p.x = t.x) (hy : p.y = t.y) :
    p.gcd = t.gcd :=
  congrArg₂ Nat.gcd hx hy

theorem pair_gcd (u : s.Input) : (s.pair u).gcd = (s.trial u).gcd :=
  same_gcd (s.pair u) (s.trial u) rfl rfl

theorem defer (u : s.Input) (b : Words.Start) (hv : v u.val = Result.start b) :
    (s.offer v u.val).quick = 0 := by
  change s.quick u.val (v u.val) = 0
  rw [quick,ite_eq_right u.property.2.2,hv]
  exact ite_eq_left rfl

theorem block_size (u : s.Input) (hn : r ≤ s.steps u.val.r) (hh : 2*u.val.r ≤ h) :
    r ≤ 2^h := by
  have hr := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hh
  exact (hn.trans (s.steps_le u.property.1)).trans (Nat.pow_le_pow_right (by decide) hr)

theorem prepared (u : s.Input) (b : Words.Start)
    (hv : v u.val = Result.start b) (hd : b.P.d = s.speed u.val.r)
    (hn : b.P.n ≤ s.steps u.val.r) (hx : b.x ≤ (s.pair u).x)
    (hg : b.x.gcd b.y = (s.pair u).gcd)
    (hp : p ≤ s.score u.val.r) (hh : 2*u.val.r ≤ h)
    (hl : u.val.a ≤ factor p h*Nat.gcd u.val.a u.val.b) :
    (s.offer v u.val).solves (65*2^h) (Nat.gcd u.val.a u.val.b) := by
  have hw := u.property.2.1
  have ha := s.accepts u
  have hc : (s.offer v u.val).cells = b.value := congrArg Result.cells hv
  have hm := hp.trans ((s.score_speed _).trans_eq hd.symm)
  have hx' : b.x ≤ (s.trial u).x := hx
  exact fits (s.defer u b hv) hc hm (s.block_size u hn hh) (hx'.trans ((s.trial u).bound hw))
    (hg.trans (s.pair_gcd u)) ((s.trial u).divides hw ha.1) hl
    (cleanup (s.trial u) hw ha u.property.2.2) hh

theorem solves (hv : ∀ u : s.Input,
      (v u.val).correct (s.pair u) (s.speed u.val.r) (s.steps u.val.r))
    (hw : Ample s.H w) (hp : 0 < p) (hd : p ≤ s.score w.r)
    (hh : 2*w.r ≤ h) (hl : w.a ≤ factor p h*Nat.gcd w.a w.b) :
    (s.offer v w).solves (65*2^h) (Nat.gcd w.a w.b) := by
  have ha := selected_ok s.positive hw
  by_cases he : (selected s.H w).early
  · apply s.immediate hw
    rw [quick,ite_eq_left he]
    exact (selected s.H w).short hw ha he
  let u : s.Input := ⟨w,hp.trans_le hd,hw,he⟩
  rcases hv u with hq|⟨b,hb,hd',hn,hx,hg⟩
  · have hq' : (v w).quick = (selected s.H w).gcd := hq.trans (s.pair_gcd u)
    have hn : (selected s.H w).gcd ≠ 0 :=
      (Nat.gcd_pos_of_pos_left _ (ha.1.2.1.trans ha.1.2.2)).ne'
    apply s.immediate hw
    rw [quick,ite_eq_right he,hq',ite_eq_right hn]
    exact (selected s.H w).later hw ha he
  · exact s.prepared u b hb hd' hn hx hg hd hh hl

theorem search :
    ∃ (a : Search) (C : ℕ), (∀ r, a.T r = 2^(C*(r+1))) ∧
      ∀ w, (a.choose w).d = s.score w.r := by
  obtain ⟨v,hv,he⟩ := s.run
  obtain ⟨m,C,hm⟩ := (s.computed hv).run
  refine ⟨⟨m,fun r => 2^(C*(r+1)),s.offer v,hm,fun w => s.score_le w.r,?_,?_⟩,
    C,fun _ => rfl,fun _ => rfl⟩
  · intro e N i r p h seg hi _ hp hd hh hs hl
    exact s.solves he (s.ample_at seg hi hp hd hs) hp hd hh hl
  · intro p
    exact ⟨s.divisor*p,fun _ hr _ _ _ _ _ _ => s.score_ge hr⟩

end Schedule

end ShortGCD.Acceleration.Local
