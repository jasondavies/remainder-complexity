module

public import ShortGCD.Acceleration.Packet.Prepare
public import ShortGCD.Acceleration.Local.Counters
public import ShortGCD.Deterministic.Execute

@[expose] public section

/-! # Preparing the descent from an opening list and a single unary counter
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset Deterministic
open scoped Classical


open Packet Deterministic.Words

/-- The second coordinate may also be zero. Its presence in the opening
list costs no extra instruction. -/
structure Seed where
  pair : Pair
  d : ℕ
  large : 2^60 ≤ d

namespace Seed

def opening (H : ℕ) : Encoding Seed :=
  .mkPair (fun (i : Fin H ⊕ Fin (H+1)) (s : Seed) =>
    match i with
    | .inl k => (((k.val+1)*s.pair.x : ℕ) : ℝ)
    | .inr k => ((k.val*s.pair.x + s.pair.y : ℕ) : ℝ)) (fun _ : Unit => d)

def domain (H : ℕ) : Domain Seed := ⟨opening H,d⟩

theorem speed (H : ℕ) : Count (opening H) d := Count.input ()

theorem visible (L : ℕ) : Visible L (opening (Packet.size L)) pair := by
  rintro (_|i)
  · exact Read.get (k:=Kind.data) (opening (Packet.size L))
      (.inr ⟨tag L,Nat.lt_succ_of_lt (tag_lt L)⟩)
  · exact Read.get (k:=Kind.data) (opening (Packet.size L)) (.inl i)

theorem with_fuel (H C : ℕ) :
    Local.Fast (domain H) ((opening H).pair (.unary fun x => fuel C x.d)) :=
  (Local.Fast.self _).pair ((Local.Counter.get (D:=domain H) (speed H)
    (Bound.self d)).scale C).reads

theorem setup :
    ∃ H C, 2 ≤ H ∧ 2 ≤ C ∧
      ∃ m : Routine (opening H).shape Result.view.shape,
      ∀ s : Seed, ∃ b : Result, m.Runs ((opening H).store s) (fuel C s.d)
        (Result.view.store b) ∧ b.correct s.pair s.d (fuel C s.d) := by
  obtain ⟨L,K,_,hp⟩ := Packet.prepare
  let H := Packet.size L
  let A := (opening H).pair (.unary fun x => fuel K x.d)
  have hl : Maps A (opening H) id := Maps.left _ _
  have hr : Maps A (.unary fun x => fuel K x.d) id := Maps.right _ _
  obtain ⟨v,hv,he⟩ := hp ((visible L).pull hl) ((speed H).comp hl)
    ((Count.unary (fun s : Seed => fuel K s.d)).comp hr) (fun s => s.large)
  have hh : Local.Fast (domain H) (Result.view.pull v) :=
    (with_fuel H K).seq ((Bound.self d).add (Bound.scale d K)) hv
  obtain ⟨m,C,hm⟩ := hh.run
  have le (j : ℕ) (hj : j ≤ C+K+2) (s : Seed) : fuel j s.d ≤ fuel (C+K+2) s.d :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hj)
  refine ⟨H,C+K+2,(show 2 ≤ 64 by decide).trans ((tag_large L).trans (tag_lt L).le),
    by omega,m,fun s => ⟨v s,(hm s).mono (le C (by omega) s),?_⟩⟩
  rcases he s with h|⟨u,e,a,b,c,g⟩
  · exact Or.inl h
  · exact Or.inr ⟨u,e,a,b.trans (le K (by omega) s),c,g⟩

/-- Only the stop flag and the physical slots can be read from the
result of the first phase. -/
def finish (b : Result) (n g : ℕ) :=
  if b.quick = 0 then Offer.prepared b.cells n g else b.quick = g

theorem descent : Implements Result.view Euclidean.data finish := by
  apply (Natural.eq_zero Result.quick_read).implements
  · have hm : Maps Result.view Offer.memory Result.cells :=
      Maps.tuple Result.read (fun i => i.elim)
    apply Offer.prepared_program.before (hm.comp (Maps.pull _ Subtype.val))
    intro b n g hb
    simpa only [finish,ite_eq_left b.property] using hb
  · exact (Maps.natural (n:=id) (f:=fun b => b.val.quick)
      (Result.quick_read.restrict _)).implements
      (fun b _ _ e => by simpa only [finish,ite_eq_right b.property] using e)

theorem solves {C q : ℕ} {s : Seed} {b : Result}
    (he : b.correct s.pair s.d (fuel C s.d))
    (hq : s.pair.x ≤ 2^(s.d*q)*s.pair.gcd) :
    finish b (fuel C s.d+2*q) s.pair.gcd := by
  rcases he with he|⟨u,rfl,hd,hn,hx,hg⟩
  · have h : 0 < s.pair.gcd := Nat.gcd_pos_of_pos_left _ s.pair.pos
    rwa [finish,ite_eq_right (he.trans_ne h.ne')]
  · rw [finish,ite_eq_left (show (Result.start u).quick = 0 from rfl)]
    refine ⟨u,rfl,q,?_,Nat.add_le_add_right hn _,hg⟩
    rw [hd,hg]
    exact hx.trans hq


/-- This logarithm is used in the analysis. The only initial counter
of the program is the speed parameter. -/
def quota (s : Seed) := Nat.log 2 (s.pair.x / s.pair.gcd) / s.d + 1

theorem quota_enough (s : Seed) : s.pair.x ≤ 2^(s.d*s.quota) * s.pair.gcd := by
  have hd : 0 < s.d := lt_of_lt_of_le (by decide) s.large
  have he : Nat.log 2 (s.pair.x / s.pair.gcd) < s.d * s.quota := Nat.lt_mul_div_succ _ hd
  have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s.pair.x / s.pair.gcd)).le.trans
    (Nat.pow_le_pow_right (by decide) he)
  exact (Nat.div_mul_cancel (show s.pair.gcd ∣ s.pair.x from Nat.gcd_dvd_left _ _)).symm.le.trans
    (Nat.mul_le_mul_right _ h)

/-- Initialization and descent are uniform in the input. Only the
physical registers of the first calculation pass to the second. -/
theorem engine :
    ∃ H C, 2 ≤ H ∧ 2 ≤ C ∧
      ∃ (m : Routine (opening H).shape Result.view.shape)
        (n : Routine Result.view.shape Euclidean.data.shape) (K : ℕ), 0 < K ∧
        ∀ s : Seed, ∃ b : Result,
          m.Runs ((opening H).store s) (fuel C s.d) (Result.view.store b) ∧
          b.correct s.pair s.d (fuel C s.d) ∧
          n.Runs (Result.view.store b) (K*(fuel C s.d+2*s.quota))
            (Euclidean.data.store s.pair.gcd) ∧
          (m.seq n).Runs ((opening H).store s) (fuel C s.d + K*(fuel C s.d+2*s.quota))
            (Euclidean.data.store s.pair.gcd) := by
  obtain ⟨H,C,hH,hC,m,hm⟩ := setup
  obtain ⟨n,K,hK,hn⟩ := descent
  refine ⟨H,C,hH,hC,m,n,K,hK,fun s => ?_⟩
  obtain ⟨b,hb,he⟩ := hm s
  have hh := hn (solves he s.quota_enough)
  exact ⟨b,hb,he,hh,hb.seq hh⟩

end Seed

end ShortGCD.Acceleration.Formal
