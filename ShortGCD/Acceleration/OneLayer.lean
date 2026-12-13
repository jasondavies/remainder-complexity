module

public import ShortGCD.Deterministic.Gates
public import ShortGCD.Deterministic.Computed

@[expose] public section

/-! # Simultaneous arithmetic at arbitrary clock indices
-/

noncomputable section

namespace ShortGCD.Acceleration.Formal

open Finset Deterministic
open scoped Classical


open Deterministic.Words FixedRegister.Pulses

/-- The displayed size conditions for a table also bound its stride
and offset. A single-entry table needs its own stride argument. -/
theorem table_storage {a : Archive} {N : ℕ} {f : ℕ → ℕ} (hN : 0 < N)
    (hr : ∃ k : ℕ, a.r = 2^k) (hP : a.P = N.factorial) (hT : 0 < a.T)
    (ha : ∀ j < N, 64*(a.c + a.P*j) ≤ a.den)
    (hs : ∀ j < N, 16*(f j+2)^2 ≤ a.r)
    (ht : ∀ j < N, 65536*f j ≤ a.den)
    (hc : ∀ j < N, a.T % a.modulus j = 8*a.r+f j) : a.Stores N f := by
  obtain ⟨k,hk⟩ := hr
  have hp : 0 < a.r := by rw [hk]; positivity
  have h : 0 < a.den := Nat.mul_pos (by decide) hp
  refine ⟨hp,⟨4+k,by rw [Archive.den,hk,pow_add]; rfl⟩,?_,?_,hT,ha,hs,ht,hc⟩
  · rcases eq_or_lt_of_le (show 1 ≤ N from hN) with hn|hn
    · rw [hP,← hn]
      exact h
    · have h₁ := ha 1 hn
      rw [mul_one] at h₁
      omega
  · have h₀ := ha 0 hN
    rw [mul_zero] at h₀
    omega

/-- The initial index of a single layer is arbitrary. No congruence
condition on it is needed. -/
theorem site_at {N B i : ℕ} {Z : ℝ} {f : ℕ → ℕ} {a : Archive}
    (ha : a.Stores N f) (hb : a.Sized B)
    (hB : 2^128 ≤ B) (hZ : 0 < Z) (hi : 65 ≤ i) :
    ∃ s : Site, s.M = ⟨B,Z,{1},N,f⟩ ∧ s.A = a ∧ 1 ≤ s.ticks ∧
      s.idx = i ∧ (s.step 1).idx = i-64 := by
  let M : Device := ⟨B,Z,{1},N,f⟩
  have h : Config M a := by
    refine ⟨ha,hb,hB,hZ,?_,mem_singleton_self _⟩
    intro n hn
    obtain rfl := (mem_singleton.mp hn : n = 1)
    change |((1:ℕ):ℝ)| ≤ (B:ℝ)^2
    rw [Nat.abs_cast]
    exact_mod_cast (show 1 ≤ B^2 from pow_pos hb.pos _)
  refine ⟨⟨M,a,h,1,i-65⟩,rfl,rfl,le_rfl,?_,?_⟩ <;>
    dsimp [Site.idx,Site.step] <;> omega


variable {X I J : Type} {A : Encoding X} {p : X → Site}

/-- Legal one-layer requests use only old operands. -/
inductive RawRequest (A : Encoding X) (p : X → Site) : (X → ℝ) → Prop
  | keep {f} (h : Raw A p f) : RawRequest A p f
  | add {f g} (h : Raw A p f) (k : Raw A p g) :
      RawRequest A p (fun x => f x + g x)
  | sub {f g} (h : Raw A p f) (k : Raw A p g) :
      RawRequest A p (fun x => f x - g x)
  | mul {n : X → ℕ} {f} (h : Word A p (fun x => n x)) (k : Raw A p f)
      (small : ∀ x, 2*((p x).B:ℝ)^16*|f x| ≤ (p x).Z) :
      RawRequest A p (fun x => (n x:ℝ)*f x)
  | timesB {f} (h : Raw A p f) :
      RawRequest A p (fun x => (p x).B*f x)

inductive WordRequest (A : Encoding X) (p : X → Site) : (X → ℝ) → Prop
  | keep {f} (h : Word A p f) : WordRequest A p f
  | add {f g} (h : Word A p f) (k : Word A p g) :
      WordRequest A p (fun x => f x + g x)
  | sub {f g} (h : Word A p f) (k : Word A p g) :
      WordRequest A p (fun x => f x - g x)
  | mul {n : X → ℕ} {f} (h : Word A p (fun x => n x)) (k : Word A p f) :
      WordRequest A p (fun x => (n x:ℝ)*f x)
  | floor {f} (h : Word A p f) (nn : ∀ x, 0 ≤ f x) (b : Bool) :
      WordRequest A p (fun x => (⌊f x/scale (p x) b⌋₊:ℕ))
  | table {n : X → ℕ} (h : Word A p (fun x => n x)) (addr : ∀ x, n x < (p x).M.cap) :
      WordRequest A p (fun x => (p x).M.table (n x))

theorem RawRequest.output {f} (h : RawRequest A p f) (L : Layer A p)
    (hs : ∀ x, |f x| ≤ (p x).Z) : Raw A (Words.drop p 1) f := by
  cases h with
  | keep h => exact h.copy L.bank L.left
  | add h k => exact h.add k L hs
  | sub h k => exact h.sub k L hs
  | mul h k ht => exact h.mulR k L ht hs
  | timesB h => exact h.times L hs

theorem WordRequest.output {f} (h : WordRequest A p f) (L : Layer A p)
    (hB : Word A p (fun x => (p x).B))
    (hs : ∀ x, |f x| ≤ ((p x).B:ℝ)^2) : Word A (Words.drop p 1) f := by
  cases h with
  | keep h => exact h.copy L.bank L.left
  | add h k => exact h.add k L hs
  | sub h k => exact h.sub k L hs
  | mul h k => exact h.mul k L hs
  | floor h nn b =>
    apply h.floor L nn b
    cases b
    · exact L.one.congr fun x => by simp [scale]
    · exact hB
  | table h addr =>
    refine h.lookup L addr fun x => ?_
    have he := hs x
    rw [Nat.abs_cast] at he
    exact_mod_cast he

variable [Finite I] [Finite J] (r : I → X → ℝ) (w : J → X → ℝ)

/-- The clock and the two constants are automatically retained.
Neither the site nor the size of its table affects the register types. -/
def registers (p : X → Site) :=
  (clockStore p).pair ((wordStore p (fun _ => 1)).pair
    ((wordStore p (fun x => (p x).B)).pair
      ((Encoding.vector fun i => rawStore p (r i)).pair
        (Encoding.vector fun j => wordStore p (w j)))))

theorem one_layer (L : Layer A p) (hB : Word A p (fun x => (p x).B))
    (hr : ∀ i, RawRequest A p (r i)) (hw : ∀ j, WordRequest A p (w j))
    (sr : ∀ i x, |r i x| ≤ (p x).Z)
    (sw : ∀ j x, |w j x| ≤ ((p x).B:ℝ)^2) :
    ∃ c : Circuit A.shape (registers r w (Words.drop p 1)).shape,
      ∀ x, c.eval (A.store x) = (registers r w (Words.drop p 1)).store x := by
  suffices h : Maps A (registers r w (Words.drop p 1)) id by exact h.circuit
  unfold registers
  exact Maps.both (Bank.maps (L.bank.advance 1 L.left)) <|
    Maps.both (Word.maps (L.one.copy L.bank L.left)) <|
    Maps.both (Word.maps (hB.copy L.bank L.left)) <|
    Maps.both (Maps.vector (fun i => Raw.maps ((hr i).output L (sr i))))
      (Maps.vector (fun j => Word.maps ((hw j).output L hB (sw j))))

end ShortGCD.Acceleration.Formal
