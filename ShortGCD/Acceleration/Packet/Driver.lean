module

public import ShortGCD.Acceleration.Packet.Bank
public import ShortGCD.Deterministic.Computed
public import ShortGCD.Acceleration.Binary.Setup

@[expose] public section

/-! # Running the auxiliary machine by remainders

The driver receives two unary counters, the input and a time
budget. Padding a halt by identity transitions lets it use this
budget regardless of the time of the first halt.
-/

noncomputable section

namespace ShortGCD.Acceleration.Packet

open Deterministic
open scoped Classical

variable {X U : Type} {A : Encoding X} {B : Binary.Encoding U} {f : U → U}
  {L : ℕ} {p : X → Pair} {d t : X → ℕ}

theorem iterate {V : Type} {E : Encoding V} {g : V → V} {s : X → V}
    (hs : Maps A E s) (hd : Count A d) (hg : Maps E E g) :
    Computed A d (E.pull fun x => g^[d x] (s x)) := by
  let R := fun (x : X) n y => d x ≤ n ∧ g^[d x] (s x) = y
  have hi : Implements A E R := .iterate hs hd hg (fun _ _ _ h => h)
  obtain ⟨m,K,hK,hm⟩ := hi
  exact Computed.of_run m K hK fun x => hm (x:=x) ⟨le_rfl,rfl⟩

theorem Gate.steps (g : Gate B B f) (L : ℕ) (s : Bank B) (n : ℕ) :
    ((g.move L)^[n] s).state = f^[n] s.state ∧
    ((g.move L)^[n] s).pair.gcd = s.pair.gcd ∧
    ((g.move L)^[n] s).pair.x ≤ s.pair.x := by
  induction n with
  | zero => exact ⟨rfl,rfl,le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' f]
    exact ⟨congrArg f ih.1,(Pair.next_gcd ..).trans ih.2.1,(Pair.next_le ..).trans ih.2.2⟩

theorem increment : Binary.Maps Binary.speed.input Binary.speed.input Nat.succ :=
  Binary.Maps.num (Binary.speed.visible.add (.const _ 1))

def start (L : ℕ) := beginAt (B:=Binary.speed.input) L 0 (fun _ => rfl)

theorem count_steps (r : Gate Binary.speed.input Binary.speed.input Nat.succ)
    (hl : 65 ≤ L) (hr : r.n*r.n ≤ L) (hp : Visible L A p) (hd : Count A d) :
    ∃ u : X → Bank Binary.speed.input,
      Computed A d ((Bank.view L Binary.speed.input).pull u) ∧
      ∀ x, (u x).state = d x ∧ (u x).pair.gcd = (p x).gcd ∧ (u x).pair.x ≤ (p x).x := by
  have hm := (begin_maps (B:=Binary.speed.input) 0 (fun _ => rfl) hl).comp hp.maps
  refine ⟨_,iterate hm hd (r.maps _ hr),fun x => ?_⟩
  have he := r.steps L (start L (p x)) (d x)
  refine ⟨he.1.trans ?_,he.2.1.trans ((p x).next_gcd L),he.2.2.trans ((p x).next_le L)⟩
  suffices ∀ n : ℕ, Nat.succ^[n] 0 = n from this (d x)
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]

abbrev InputShape := Binary.speed.input.shape

namespace Driver

variable {T : Binary.Shape} (m : Binary.Routine InputShape T)

def tick (s : m.State) := if m.halt s then s else m.next s

theorem maps_tick : Binary.Maps m.frame m.frame (tick m) :=
  Binary.Maps.choose m.test (.id _) m.step

def boot (d : ℕ) := m.boot (Binary.speed.input.store d)

theorem maps_boot : Binary.Maps Binary.speed.input m.frame (boot m) :=
  m.init.comp (Binary.Maps.id Binary.speed.input).store

theorem result {s : m.State} {n : ℕ} {v : Binary.Env T} (h : m.Done s n v) :
    m.read ((tick m)^[n] s) = v := by
  induction h with
  | @stop s n v hh he =>
    rwa [Function.iterate_fixed (show tick m s = s from ite_eq_left hh)]
  | more hh _ ih =>
    rwa [Function.iterate_succ_apply,tick,ite_eq_right hh]

def FitsTime (m : Binary.Routine InputShape T) (L : ℕ) : Prop :=
  ∀ {X : Type} {A : Encoding X} {p : X → Pair} {d t : X → ℕ},
    Visible L A p → Count A d → Count A t →
    ∃ u : X → Bank m.frame, Computed A (fun x => d x+t x) ((Bank.view L m.frame).pull u) ∧
      ∀ x, (u x).state = (tick m)^[t x] (boot m (d x)) ∧
        (u x).pair.gcd = (p x).gcd ∧ (u x).pair.x ≤ (p x).x

theorem run (r : Gate Binary.speed.input Binary.speed.input Nat.succ)
    (b : Gate Binary.speed.input m.frame (boot m)) (q : Gate m.frame m.frame (tick m))
    (hl : 65 ≤ L) (hr : r.n*r.n ≤ L) (hb : b.n*b.n ≤ L) (hq : q.n*q.n ≤ L) :
    FitsTime m L := by
  intro X A p d t hp hd ht
  obtain ⟨u,hu,he⟩ := count_steps r hl hr hp hd
  have h₁ := (hu.mono (u:=fun x => d x+t x) fun x => Nat.le_add_right ..).pair
    ((Maps.unary (A:=A) (f:=id) (n:=t) ht).computed _)
  have hi := (b.maps L hb).comp (Maps.pull (Bank.view L Binary.speed.input) u)
  have h₂ := iterate (hi.comp (Maps.left _ (.unary t)))
    ((Count.unary t).comp (.right _ _)) (q.maps L hq)
  refine ⟨_,h₁.seq (h₂.mono (fun _ => Nat.le_add_left ..)),fun x => ?_⟩
  obtain ⟨hs,hg,hx⟩ := he x
  have he' := q.steps L (b.move L (u x)) (t x)
  exact ⟨he'.1.trans (congrArg (tick m)^[t x] (congrArg (boot m) hs)),
    he'.2.1.trans (((u x).pair.next_gcd L).trans hg),
    he'.2.2.trans (((u x).pair.next_le L).trans hx)⟩

theorem compile : ∃ L, 65 ≤ L ∧ FitsTime m L ∧
    ∃ o : Gate m.frame (.plain T) m.read, o.n*o.n ≤ L := by
  obtain ⟨r⟩ := gate increment
  obtain ⟨b⟩ := gate (maps_boot m)
  obtain ⟨q⟩ := gate (maps_tick m)
  obtain ⟨o⟩ := gate m.out
  let N := 65+r.n*r.n+b.n*b.n+q.n*q.n+o.n*o.n
  refine ⟨N,by unfold N; omega,run m r b q ?_ ?_ ?_ ?_,o,?_⟩ <;> unfold N <;> omega

end Driver

end ShortGCD.Acceleration.Packet
