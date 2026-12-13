module

public import ShortGCD.Acceleration.Packet.Renew

@[expose] public section

/-! # A synchronized transition on positive pairs

Every scaled copy uses the same two rows. The row choice is a
function of a fixed finite list of tests on the unscaled copy.
-/

noncomputable section

namespace ShortGCD.Acceleration.Packet

open Deterministic
open scoped Classical

structure Pair where
  x : ℕ
  y : ℕ
  lt : y < x

abbrev Index (L : ℕ) := Option (Fin (size L))

def baseIndex (L : ℕ) : Index L := some ⟨0,pow_pos (positive L) _⟩

namespace Pair

variable (p : Pair) (L : ℕ)

def gcd := Nat.gcd p.x p.y
theorem pos : 0 < p.x := Nat.zero_lt_of_lt p.lt

def item : Index L → ℕ
  | none => tag L*p.x+p.y
  | some i => (i.val+1)*p.x

@[simp] theorem item_base : p.item L (baseIndex L) = p.x := by simp [item,baseIndex]

theorem item_pos (i : Index L) : 0 < p.item L i := by
  have := p.pos
  have ht : 0 < tag L := Nat.zero_lt_of_lt (tag_large _)
  cases i <;> simp only [item] <;> positivity

def choose (b : Choice L → Prop) : Choice L :=
  if h : ∃ i, b i then h.choose else (Choice.exists_good L (by decide : 0 < 1)).choose

def selected := choose L (fun c => c.good p.x p.y)

theorem good : (p.selected L).good p.x p.y := by
  unfold selected choose
  rw [dite_eq_left (Choice.exists_good L p.lt)]
  exact (Choice.exists_good L p.lt).choose_spec

def first := (p.selected L).first p.x p.y
def second := (p.selected L).second p.x p.y
def next : Pair :=
  if h : 0 < p.first L then ⟨p.first L,p.second L%p.first L,Nat.mod_lt _ h⟩ else p

theorem first_le : p.first L ≤ p.x :=
  (Nat.le_mul_of_pos_left _ (cut_pos L)).trans (p.good L)

theorem finish (h : p.first L = 0) : p.second L = p.gcd := by
  have he : Nat.gcd (p.first L) (p.second L) = p.gcd := (p.selected L).preserve _ _
  rwa [h,Nat.gcd_zero_left] at he

theorem next_gcd : (p.next L).gcd = p.gcd := by
  unfold next
  split
  · exact (p.selected L).frame.reduce p.x p.y
  · rfl

theorem next_le : (p.next L).x ≤ p.x := by
  unfold next
  split
  · exact p.first_le L
  · exact le_rfl

end Pair

variable {X Y : Type} {L : ℕ} {A : Encoding X} {p : X → Pair} {a : X → ℕ}

def Present (L : ℕ) (A : Encoding X) (p : X → Pair) (a : X → ℕ) :=
  ∀ i : Index L, Natural A (fun u => a u*(p u).item L i)

def Expanded (L : ℕ) (A : Encoding X) (p : X → Pair) (a : X → ℕ) :=
  ∀ k ≤ L, Present L A p (fun u => k*a u)

def Visible (L : ℕ) (A : Encoding X) (p : X → Pair) :=
  ∀ i : Index L, Natural A (fun u => (p u).item L i)

theorem Present.input (h : Present L A p a) (ha : ∀ u, 0 < a u) :
    Input L A (fun u => a u*(p u).x) (fun u => a u*(p u).y) := by
  refine ⟨⟨fun u => Nat.mul_pos (ha u) (p u).pos,?_⟩,
    fun u => Nat.mul_lt_mul_of_pos_left (p u).lt (ha u),?_⟩
  · intro i hi
    cases i with
    | zero => simpa using Natural.zero A
    | succ i =>
      exact (h (some ⟨i,hi⟩)).congr fun u => by
        dsimp [Pair.item]
        rw [mul_left_comm (a u)]
  · exact (h none).congr fun u => by
      dsimp [Pair.item]
      rw [mul_add,mul_left_comm (a u)]

theorem Present.pull {B : Encoding Y} {f : Y → X} (h : Present L A p a) (hf : Maps B A f) :
    Present L B (fun u => p (f u)) (fun u => a (f u)) := fun i => (h i).comp hf

theorem Visible.present (h : Visible L A p) : Present L A p (fun _ => 1) :=
  fun i => (h i).congr fun u => by simp

theorem Visible.input (h : Visible L A p) :
    Input L A (fun u => (p u).x) (fun u => (p u).y) := by
  simpa only [one_mul] using h.present.input (fun _ => Nat.one_pos)

theorem Visible.chosen (h : Visible L A p) (c : Choice L) :
    Test A (fun u => (p u).selected L = c) :=
  determined (p:=fun u i => i.good (p u).x (p u).y) h.input.test
    (fun b => Pair.choose L b = c)

theorem Visible.rows (h : Visible L A p) :
    Natural A (fun u => (p u).first L) ∧ Natural A (fun u => (p u).second L) := by
  have h₁ (a b : ℕ) (ha : a ≤ cut L+1) (hb : b ≤ cut L+1) :=
    (h.input.row ha hb).raw h.input.1 (by decide)
  constructor
  · apply natural_cover h.chosen (fun u => ⟨_,rfl⟩)
    intro c
    exact ((h₁ _ _ c.hp c.hq).restrict _).congr fun u => by
      simp only [Pair.first,u.property,Choice.first]
  · apply natural_cover h.chosen (fun u => ⟨_,rfl⟩)
    intro c
    exact ((h₁ _ _ c.hr c.hs).restrict _).congr fun u => by
      simp only [Pair.second,u.property,Choice.second]

theorem Visible.pull {B : Encoding Y} {f : Y → X} (h : Visible L A p) (hf : Maps B A f) :
    Visible L B (fun u => p (f u)) := fun i => (h i).comp hf

theorem Visible.done (h : Visible L A p) : Test A (fun u => (p u).first L = 0) :=
  Natural.eq_zero h.rows.1

theorem Visible.answer (h : Visible L A p) (hd : ∀ u, (p u).first L = 0) :
    Natural A (fun u => (p u).gcd) :=
  h.rows.2.congr fun u => congrArg Nat.cast (Pair.finish _ _ (hd u))


theorem Present.expand (h : Present L A p a) (e : Visible L A p) (ha : ∀ u, 0 < a u)
    (hp : 0 < L) (hr : ∀ u, 0 < (p u).first L) :
    Expanded L A (fun u => (p u).next L) a := by
  intro k hk i
  apply natural_cover e.chosen (fun u => ⟨_,rfl⟩)
  intro c
  let U := {u : X // (p u).selected L = c}
  let f : U → X := Subtype.val
  have hs := (h.pull (Maps.pull A f)).input (fun u => ha (f u))
  have hc (u : U) : c.good (p (f u)).x (p (f u)).y := by
    rw [← u.property]
    exact (p (f u)).good _
  have d := hs.reduce c (fun u => c.good_mul (hc u) _)
  have h₁ (u : U) : c.first (a (f u)*(p (f u)).x) (a (f u)*(p (f u)).y) =
      a (f u)*(p (f u)).first L := by
    rw [Pair.first,show (p (f u)).selected L = c from u.property]
    exact row_mul ..
  have h₂ (u : U) : c.second (a (f u)*(p (f u)).x) (a (f u)*(p (f u)).y) =
      a (f u)*(p (f u)).second L := by
    rw [Pair.second,show (p (f u)).selected L = c from u.property]
    exact row_mul ..
  cases i with
  | none =>
    refine (d.tag_raw hk hp (fun u => by rw [h₁]; exact Nat.mul_pos (ha _) (hr _))).congr ?_
    intro u
    change U at u
    simp only [h₁,h₂,Pair.next,dite_eq_left (hr _),Pair.item,Nat.mul_mod_mul_left]
    congr 1
    ring
  | some i =>
    refine (d.raw (Nat.mul_le_mul hk (show i.val+1 ≤ size L from i.isLt))).congr ?_
    intro u
    change U at u
    simp only [h₁,Pair.next,dite_eq_left (hr _),Pair.item]
    congr 1
    ring
end ShortGCD.Acceleration.Packet
