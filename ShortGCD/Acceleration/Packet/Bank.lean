module

public import ShortGCD.Acceleration.Packet.Capacity

@[expose] public section

/-! # A register bank that also records early termination

If the next row is zero, the pair alone determines the gcd. The
remaining slots then store zeros, regardless of the mathematical
state of the auxiliary circuit.
-/

noncomputable section

namespace ShortGCD.Acceleration.Packet

open Deterministic
open scoped Classical

variable {L : ℕ} {U V X : Type} {B : Binary.Encoding U} {D : Binary.Encoding V} {f : U → V}
  {A : Encoding X}

structure Bank {U : Type} (B : Binary.Encoding U) where
  pair : Pair
  c : ℕ
  state : U
  large : 64 ≤ c
  small : ∀ i, 64*B.store state i ≤ c

namespace Bank

variable (L B)

abbrev Key := Option (Option (Option B.shape.slot)) × Index L

def value (u : Bank B) : Key L B → ℕ
  | (none,j) => u.pair.item L j
  | (some none,j) => sealed L u.pair u.c * u.pair.item L j
  | (some (some none),j) => sealed L u.pair (u.c+1) * u.pair.item L j
  | (some (some (some i)),j) =>
    sealed L u.pair (u.c+B.store u.state i) * u.pair.item L j

def view := Encoding.mkPair (fun i (u : Bank B) => (value L B u i:ℝ)) (J:=Empty) Empty.elim

theorem visible : Visible L (view L B) Bank.pair := fun i => Datum.input (none,i)

theorem fits : Fits Bank.c (fun u : Bank B => B.store u.state) :=
  ⟨fun u => u.large,fun i u => u.small i⟩

variable {L B}

theorem loaded (hl : 0 < L) :
    Loaded L ((view L B).pull (Subtype.val : Live L (Bank.pair (B:=B)) → Bank B))
      (fun u => u.val.pair.next L) (fun u => u.val.c)
      (fun u => B.store u.val.state) := by
  have h := visible L B
  refine ⟨⟨fun u => u.val.large,fun i u => u.val.small i⟩,
    h.expand hl (fun u => Nat.zero_lt_of_lt u.large) (fun i => Datum.input (some none,i)),
    h.expand hl (fun _ => by omega) (fun i => Datum.input (some (some none),i)),?_⟩
  intro i
  exact h.expand hl (fun u => by have := u.large; omega)
    (fun j => Datum.input (some (some (some i)),j))

theorem maps {u : X → Bank B}
    (h : Visible L A (fun a => (u a).pair))
    (hc : Present L A (fun a => (u a).pair) (fun a => sealed L (u a).pair (u a).c))
    (hu : Present L A (fun a => (u a).pair) (fun a => sealed L (u a).pair ((u a).c+1)))
    (hi : ∀ i, Present L A (fun a => (u a).pair)
      (fun a => sealed L (u a).pair ((u a).c+B.store (u a).state i))) :
    Maps A (view L B) u := by
  apply Maps.tuple _ (fun i => i.elim)
  rintro ⟨_|(_|(_|i)),j⟩
  · exact h j
  · exact hc j
  · exact hu j
  · exact hi i j

end Bank

namespace Gate

variable (g : Gate B D f) (L : ℕ)

def move (b : Bank B) : Bank D where
  pair := b.pair.next L
  c := g.n*b.c
  state := f b.state
  large := (g.cap.fits (Bank.fits B)).large b
  small := by
    intro i
    rw [← g.eq]
    exact (g.cap.fits (Bank.fits B)).small i b

theorem positive (hl : g.n*g.n ≤ L) : 0 < L := g.cap.pos.trans_le (g.cap.advance hl)

theorem maps (hl : g.n*g.n ≤ L) : Maps (Bank.view L B) (Bank.view L D) (g.move L) := by
  have h := Bank.visible L B
  have hp := g.positive L hl
  have ha := Bank.loaded (B:=B) hp
  have h₁ := h.pass hp (f:=fun b => g.n*b.c) (ha.base g.n (g.cap.advance hl))
  have h₂ := h.pass hp (f:=fun b => g.n*b.c+1) (g.cap.unit hl ha)
  have h₃ (i : D.shape.slot) := h.pass hp (f:=fun b => g.n*b.c+D.store (f b.state) i)
    ((g.cap.present hl ha i).congr fun u => by simp only [g.eq])
  exact Bank.maps (u:=g.move L) (h.advance hp) h₁ h₂ h₃

theorem read (hl : g.n*g.n ≤ L) (i : D.shape.slot) :
    Present L ((Bank.view L B).pull (Subtype.val : Live L (Bank.pair (B:=B)) → Bank B))
      (fun u => u.val.pair.next L) (fun u => D.store (f u.val.state) i) := by
  exact (g.cap.read hl (Bank.loaded (g.positive L hl)) i).congr fun u => by simp only [g.eq]

end Gate

def view (L : ℕ) := Encoding.mkPair (fun i (p : Pair) => (p.item L i:ℝ))
  (J:=Empty) Empty.elim

theorem visible (L : ℕ) : Visible L (view L) id := fun i => Datum.input i

theorem Visible.maps {p : X → Pair} (h : Visible L A p) : Maps A (view L) p :=
  Maps.tuple h (fun i => i.elim)

def beginAt (L : ℕ) (s : U) (hz : ∀ i, B.store s i = 0) (p : Pair) : Bank B where
  pair := p.next L
  c := 64
  state := s
  large := le_rfl
  small := fun i => by rw [hz]; decide

theorem begin_maps (s : U) (hz : ∀ i, B.store s i = 0) (hl : 65 ≤ L) :
    Maps (view L) (Bank.view L B) (beginAt L s hz) := by
  have h := visible L
  have hp : 0 < L := by omega
  let u : Live L (id : Pair → Pair) → Pair := Subtype.val
  have ht := h.pull (Maps.pull (view L) u)
  have hs := ht.present.expand ht (fun _ => Nat.one_pos) hp (fun x => x.property)
  have take (k : ℕ) (hk : k ≤ L) :=
    h.pass hp (f:=fun _ => k) ((hs k hk).congr fun _ => Nat.mul_one _)
  refine Bank.maps (h.advance hp) (take 64 (by omega)) (take 65 hl) ?_
  intro i
  exact (take 64 (by omega)).congr fun _ => by simp [beginAt,hz]

end ShortGCD.Acceleration.Packet
