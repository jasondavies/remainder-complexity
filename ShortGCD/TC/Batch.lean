module

public import ShortGCD.TC.Circuit

@[expose] public section

/-! # Bounded depth and polynomial width for all requested output bits
-/

noncomputable section

namespace ShortGCD.TC

open Finset Parallel
open scoped Classical

variable {X α : Type} {A : Context X} {B d e k n m t w : ℕ}
  {f g : X → Prop} {u : α → X → Prop}

variable {v : X → Row w} {z : X → ℕ}

@[irreducible] def growth (B d : ℕ) := (B+32)^(2^d)

theorem first_size (B : ℕ) : growth B 0 = B+32 := by rw [growth]; simp

theorem next_size (B d : ℕ) : growth B (d+1) = growth B d * growth B d := by
  unfold growth
  rw [pow_succ 2,pow_mul,sq]

/-- The physical circuit exposes the bits of the current row as inputs. -/
def bus (v : X → Row w) (B : ℕ) : Context X where
  input f := holds v f ∧ ∀ x, f x ≤ 1
  bit _ h := h.2
  cap := growth B
  large := by rw [first_size]; omega
  grow := next_size B

def wired (n : ℕ) (v : X → Row w) (z : X → ℕ) :=
  ∀ i : Fin n, holds v (fun x => digit 2 (z x) i)

theorem wired.word (hv : wired n v z) (hn : n ≤ B) (h : ∀ x, z x < 2^n) :
    Word (bus v B) 0 z := by
  have he : n ≤ (bus v B).cap 0 :=
    hn.trans ((Nat.le_add_right B 32).trans_eq (first_size B).symm)
  refine ⟨fun x => (h x).trans_le (Nat.pow_le_pow_right (by decide) he),fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · have h₁ : (bus v B).input (fun x => digit 2 (z x) i) :=
      ⟨hv ⟨i,hi⟩,fun _ => bit_le ..⟩
    exact Tiny.leaf 0 h₁ id
  simp only [digit_high (h _) hi]
  exact Tiny.const ..

def width (B d : ℕ) := (growth B d + 1)^(3*d+2)

theorem width_eq (B d : ℕ) :
    width B d = ((B+32)^(2^d) + 1)^(3*d+2) := by rw [width,growth]

theorem width_ge (B d : ℕ) : B+32 ≤ width B d := by
  rw [width_eq]
  calc
    _ ≤ (B+32)^(2^d) := Nat.le_self_pow (by positivity) _
    _ ≤ (B+32)^(2^d)+1 := Nat.le_succ _
    _ ≤ _ := Nat.le_self_pow (by omega) _

/-- One bounded computation for each output bit. The index of a given
bit is common to all inputs. -/
theorem block [Fintype α] {U : α → X → ℕ} (hw : width B d ≤ w)
    (hc : Fintype.card α*n ≤ growth B d+1)
    (hu : ∀ i, Word (bus v B) d (U i)) :
    ∃ L : List (Level w), L.length = 3*d+1 ∧
      ∀ i, wired n (fun x => operate L (v x)) (U i) := by
  let F := fun p : α × Fin n => fun x => digit 2 (U p.1 x) p.2 = 1
  let G := growth B d + 1
  have hq (p : α × Fin n) : Formula (bus v B) G (3*d+1) (F p) :=
    ((hu p.1).bits p.2).formula le_rfl (· = 1)
  have hB : G ≤ w :=
    (Nat.le_self_pow (by omega : 3*d+2 ≠ 0) G).trans hw
  have hi : Fintype.card (α × Fin n)*G^(3*d+1) ≤ w := by
    rw [Fintype.card_prod,Fintype.card_fin]
    apply (Nat.mul_le_mul_right _ hc).trans
    rw [← pow_succ']
    exact hw
  obtain ⟨L,hL,h⟩ := compile (A:=bus v B) (v:=v) (fun _ hh => hh.1)
    hB hi (by unfold G; omega) hq
  refine ⟨L,hL,fun i j => ?_⟩
  obtain ⟨p,hp⟩ := h (i,j)
  exact ⟨p,fun x => (hp x).trans (flag_one (bit_le _ _))⟩

theorem batch [Fintype α] {U : α → X → ℕ} (hd : 0 < d)
    (hw : width B d ≤ w) (hc : Fintype.card α ≤ B) (hn : n ≤ B)
    (hu : ∀ i, Word (bus v B) d (U i)) :
    ∃ L : List (Level w), L.length = 3*d+1 ∧
      ∀ i, wired n (fun x => operate L (v x)) (U i) := by
  refine block hw ((Nat.mul_le_mul hc hn).trans ?_) hu
  have h : growth B 1 ≤ growth B d := (bus v B).mono hd
  rw [next_size,first_size] at h
  nlinarith

end ShortGCD.TC
