module

public import ShortGCD.Acceleration.Packet.Circuit

@[expose] public section

/-! # A uniform scale for each fixed circuit

One constant controls all the outputs of the circuit. It is chosen
before the packet size and is independent of the input values.
-/

noncomputable section

namespace ShortGCD.Acceleration.Packet

open Deterministic
open scoped Classical

variable {L n : ℕ} {X : Type} {A : Encoding X} {p : X → Pair} {a b c f g : X → ℕ}

variable {S T : Binary.Shape}

structure Capacity (q : Binary.Circuit S T) (n : ℕ) : Prop where
  floor : 8 ≤ n
  bound : ∀ i, cost (q i) ≤ n

theorem capacity (q : Binary.Circuit S T) : ∃ n, Capacity q n := by
  let _ := Fintype.ofFinite T.slot
  let m := Finset.univ.sup (fun i => cost (q i))
  exact ⟨8+m,Nat.le_add_right ..,fun i =>
    (Finset.le_sup (f:=fun j => cost (q j)) (Finset.mem_univ i)).trans (Nat.le_add_left ..)⟩

variable {e : X → Binary.Env S} {q : Binary.Circuit S T}

theorem Capacity.pos (h : Capacity q n) : 0 < n := Nat.zero_lt_of_lt h.floor

theorem Capacity.amplify (h : Capacity q n) (hl : n*n ≤ L) : 8*n ≤ L :=
  (Nat.mul_le_mul_right _ h.floor).trans hl

theorem Capacity.advance (h : Capacity q n) (hl : n*n ≤ L) : n ≤ L :=
  (Nat.le_mul_of_pos_left _ h.pos).trans hl

theorem Capacity.fits (h : Capacity q n) (hk : Fits c e) :
    Fits (fun x => n*c x) (fun x => q.eval (e x)) :=
  ⟨fun x => (hk.large x).trans (Nat.le_mul_of_pos_left _ h.pos),
    fun i x => (hk.bound (q i) x).trans (Nat.mul_le_mul_right _ (h.bound i))⟩

theorem Capacity.present (h : Capacity q n) (hl : n*n ≤ L) (hk : Loaded L A p c e)
    (i : T.slot) : Present L A p (fun x => n*c x + q.eval (e x) i) :=
  (hk.eval (q i) (h.bound i) ((Nat.mul_le_mul_right n (h.bound i)).trans hl)).plus

theorem Capacity.unit (h : Capacity q n) (hl : n*n ≤ L) (hk : Loaded L A p c e) :
    Present L A p (fun x => n*c x+1) :=
  (Centered.start hk.base hk.unit hk.pos (fun x => by simpa using hk.large x)
    h.pos (h.amplify hl)).plus

theorem Capacity.read (h : Capacity q n) (hl : n*n ≤ L) (hk : Loaded L A p c e)
    (i : T.slot) : Present L A p (fun x => q.eval (e x) i) := by
  have ha := h.present hl hk i
  have hb := hk.base n (h.advance hl)
  have hs := h.fits hk.toFits
  have hlt (x : X) : q.eval (e x) i < n*c x := by
    have hx : 64*q.eval (e x) i ≤ n*c x := hs.small i x
    have := Nat.mul_pos h.pos (hk.pos x)
    omega
  exact (ha.diff hb (fun _ => Nat.le_add_right ..)
    (fun x => by simpa using hlt x)).congr fun _ => Nat.add_sub_cancel_left ..

section
variable {U V : Type} {B : Binary.Encoding U} {D : Binary.Encoding V} {f : U → V}

structure Gate (B : Binary.Encoding U) (D : Binary.Encoding V) (f : U → V) where
  q : Binary.Circuit B.shape D.shape
  n : ℕ
  cap : Capacity q n
  eq : ∀ u, q.eval (B.store u) = D.store (f u)

theorem gate (h : Binary.Maps B D f) : Nonempty (Gate B D f) := by
  obtain ⟨q,hq⟩ := h.circuit
  obtain ⟨n,hn⟩ := capacity q
  exact ⟨q,n,hn,hq⟩

end

def sealed (L : ℕ) (p : Pair) (v : ℕ) := if p.first L = 0 then 0 else v

abbrev Live (L : ℕ) (p : X → Pair) := {u : X // 0 < (p u).first L}

theorem Visible.live (h : Visible L A p) : Test A (fun u => 0 < (p u).first L) :=
  Natural.pos h.rows.1

theorem Visible.advance (h : Visible L A p) (hl : 0 < L) :
    Visible L A (fun x => (p x).next L) := by
  intro i
  apply h.live.split
  · have ht := h.pull (Maps.pull A (Subtype.val (p:=fun x => 0 < (p x).first L)))
    exact (ht.present.expand ht (fun _ => Nat.one_pos) hl (fun u => u.property)).visible hl i
  · exact ((h i).restrict _).congr fun x => by simp [Pair.next,x.property]

theorem Visible.seal (h : Visible L A p) (hg : Present L A p f) :
    Present L A p (fun x => sealed L (p x) (f x)) :=
  Present.choose h.done (.zero _ _ _) hg

theorem Visible.pass (h : Visible L A p) (hl : 0 < L)
    (hg : Present L (A.pull (Subtype.val : Live L p → X)) (fun x => (p x.val).next L)
      (fun x => f x.val)) :
    Present L A (fun x => (p x).next L) (fun x => sealed L ((p x).next L) (f x)) := by
  intro i
  apply h.live.split
  · exact ((h.advance hl).pull (Maps.pull A Subtype.val)).seal hg i
  · refine (Natural.zero _).congr fun x => ?_
    have he : (p x.val).first L = 0 := Nat.eq_zero_of_not_pos x.property
    simp [sealed,Pair.next,he]

theorem Visible.expand (h : Visible L A p) (hl : 0 < L) (hf : ∀ x, 0 < f x)
    (hg : Present L A p (fun x => sealed L (p x) (f x))) :
    Expanded L (A.pull (Subtype.val : Live L p → X)) (fun x => (p x.val).next L)
      (fun x => f x.val) := by
  have hm := Maps.pull A (Subtype.val : Live L p → X)
  have hs := (hg.pull hm).congr (b:=fun x => f x.val)
    (fun x => by simp [sealed,x.property.ne'])
  exact hs.expand (h.pull hm) (fun _ => hf _) hl (fun x => x.property)

end ShortGCD.Acceleration.Packet
