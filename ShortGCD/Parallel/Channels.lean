module

public import ShortGCD.Parallel.Packing

@[expose] public section

/-! # Weighted sums give parallel updates of all residue registers
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

abbrev State := ℕ → ℕ
abbrev Table := ℕ → ℕ → ℕ
abbrev Layer := ℕ → ℕ → ℕ → ℕ

/-- Each source sends a function of its own residue to every destination. -/
def move (s : Finset ℕ) (W : Layer) (u : State) : State :=
  fun q => (∑ p ∈ s, W p q (u p)) % q

def run (s : Finset ℕ) (net : List Layer) (u : State) : State :=
  net.foldl (fun v W => move s W v) u

def input (x : ℕ) : State := fun p => x % p

def read (s : Finset ℕ) (w : Table) (u : State) := ∑ p ∈ s, w p (u p)

def Encodes (s : Finset ℕ) (x : ℕ) (u : State) : Prop := ∀ p ∈ s, x%p = u p

variable {s : Finset ℕ} {P p e r x y a b k t U V : ℕ} {w : ℕ → ℕ → ℕ}

variable {u : State}

theorem input_encodes (s : Finset ℕ) (x : ℕ) : Encodes s x (input x) := fun _ _ => rfl

theorem Encodes.read_eq (hu : Encodes s x u) (w : Table) : total s w x = read s w u :=
  sum_congr rfl (fun p hp => congrArg _ (hu p hp))

def vector (h : Pool P s) (v : State) : ℕ :=
  (Nat.chineseRemainderOfFinset v id s (fun p hp => (h.prime p hp).ne_zero)
    (fun p hp q hq => (Nat.coprime_primes (h.prime p hp) (h.prime q hq)).mpr)).val

theorem vector_bound (h : Pool P s) (v : State) : vector h v < modulus s :=
  Nat.chineseRemainderOfFinset_lt_prod v id _ _

theorem vector_mod (h : Pool P s) (v : State) (hp : p ∈ s) :
    vector h v ≡ v p [MOD p] :=
  (Nat.chineseRemainderOfFinset v id s (fun q hq => (h.prime q hq).ne_zero)
    (fun q hq r hr => (Nat.coprime_primes (h.prime q hq) (h.prime r hr)).mpr)).property p hp

def send (h : Pool P s) (W : Layer) : Table :=
  fun p r => vector h (fun q => W p q r)

theorem send_fits (h : Pool P s) (W : Layer) : Fits P s (send h W) :=
  fun _ _ _ _ => (vector_bound h _).le.trans h.bound

theorem Encodes.move (hu : Encodes s x u) (h : Pool P s) (W : Layer) :
    Encodes s (total s (send h W) x) (move s W u) := by
  intro q hq
  rw [hu.read_eq]
  exact Nat.ModEq.sum fun p _ => vector_mod h (fun t => W p t (u p)) hq

structure Network where
  steps : List Layer
  numerator : Table
  denominator : Table

def Network.out (A : Network) (s : Finset ℕ) (w : Table) (x : ℕ) :=
  read s w (run s A.steps (input x))

/-- A pair of outputs for dyadic rational approximation. -/
structure Close (m x a b : ℕ) : Prop where
  num : a ≤ 2^m
  den : b ≤ 2^m
  pos : 0 < b
  error : Nat.dist (b*x) (a*2^(2*m)) ≤ 2^m

structure Solves (P : ℕ) (s : Finset ℕ) (A : Network) (m : ℕ) : Prop where
  num : Fits P s A.numerator
  den : Fits P s A.denominator
  close : ∀ x < 2^(2*m), Close m x (A.out s A.numerator x) (A.out s A.denominator x)

def program (h : Pool P s) (net : List Layer) : Finset ℕ :=
  net.toFinset.biUnion fun W => advice P s (send h W)

def Network.menu (A : Network) (h : Pool P s) (m : ℕ) : Finset ℕ :=
  insert (2^(2*m)) (program h A.steps ∪ advice P s A.numerator ∪ advice P s A.denominator)

theorem program_size (h : Pool P s) (net : List Layer) :
    #(program h net) ≤ net.length*4 := by
  unfold program
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun W (_ : W ∈ net.toFinset) => advice_count P s (send h W))).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (List.toFinset_card_le net)

theorem menu_size (A : Network) (h : Pool P s) (m : ℕ) :
    #(A.menu h m) ≤ A.steps.length * 4 + 9 := by
  have h₁ := (card_union_le ..).trans
    (Nat.add_le_add (program_size h A.steps) (advice_count P s A.numerator))
  have h₂ := (card_union_le ..).trans
    (Nat.add_le_add h₁ (advice_count P s A.denominator))
  exact (card_insert_le ..).trans (Nat.succ_le_succ h₂)

variable {m : ℕ}

theorem input_fit (hm : m ≤ P) : 2^(2*m) ≤ span P := by
  rw [span,limit,← pow_mul]
  have hsq := Nat.le_self_pow (by decide : 2 ≠ 0) P
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {A : Network}

theorem menu_fit (hp : 1024 ≤ P) (h : Pool P s) (hm : m ≤ P)
    (hx : x ∈ A.menu h m) : x ≤ space P := by
  rcases mem_insert.mp hx with rfl|hx
  · exact (input_fit hm).trans (advice_fit (w:=A.numerator) hp h (by simp [advice]))
  rcases mem_union.mp hx with hx|hx
  · rcases mem_union.mp hx with hx|hx
    · obtain ⟨W,_,hw⟩ := mem_biUnion.mp hx
      exact advice_fit hp h hw
    · exact advice_fit hp h hx
  · exact advice_fit hp h hx

end ShortGCD.Parallel
