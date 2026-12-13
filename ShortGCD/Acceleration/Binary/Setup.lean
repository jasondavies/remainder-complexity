module

public import ShortGCD.Acceleration.Binary.Archive
public import ShortGCD.Acceleration.Binary.Metadata

@[expose] public section

/-! # Uniform preparation at a given speed

The program constructs its integer table from the speed alone.
The three extra outputs will attach the second input to a large
multiple of the first using just remainders.
-/

noncomputable section

namespace ShortGCD.Acceleration.Binary

open Deterministic.Words FixedRegister.Pulses
open scoped Classical

open Packed

def speed : Domain ℕ := ⟨.num id,id,Read.input _⟩

def extent (D : ℕ) := Deterministic.Table.cap D
def capValue (D : ℕ) := D^12+1
def archive (D : ℕ) := table (extent D) (capValue D) (GridData.entry D)
def exponent (D : ℕ) := 4+power (extent D) (capValue D)
def specs (C d : ℕ) : Specs :=
  ⟨d,8+exponent (2^d)+2^(C*(d+1)),archive (2^d)⟩

theorem valid {C d : ℕ} (hd : 2^60 ≤ d)
    (ht : (archive (2^d)).T ≤ 2^(2^(C*(d+1)))) : (specs C d).Valid := by
  let D := 2^d
  have hh : 16 ≤ D := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ d)
  have hf := GridData.check hh
  have hA : (archive D).Stores (extent D) (GridData.entry D) :=
    stores (by unfold extent Deterministic.Table.cap; positivity) (fun j _ => GridData.size ..)
  let s := specs C d
  have he (j : ℕ) (hj : j < Deterministic.Table.cap D) : s.entry j = GridData.entry D j := by
    change (archive D).T % (archive D).modulus j - 8*(archive D).r = _
    rw [hA.crt _ hj,Nat.add_sub_cancel_left]
  have hr : (archive D).den = 2^exponent D := by
    simp [archive,table,Archive.den,exponent,radius,pow_add]
  refine ⟨hd,(Nat.le_add_right ..).trans (Nat.le_add_right ..),hA.pos,
    ⟨exponent D,(Nat.le_add_left ..).trans (Nat.le_add_right ..),hr⟩,
    hA.stride,hA.offset,hA.dividend,ht.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_left ..)),?_,?_⟩
  · change ∀ j < Deterministic.Table.cap D, _
    intro j hj
    change 64*(s.A.c+s.A.P*j) ≤ s.A.den ∧ 16*(s.entry j+2)^2 ≤ s.A.r ∧
      65536*s.entry j ≤ s.A.den ∧ s.A.T % s.A.modulus j = 8*s.A.r+s.entry j
    rw [he j hj]
    exact ⟨hA.address j hj,hA.small j hj,hA.tiny j hj,hA.crt j hj⟩
  · change Deterministic.Table.Check D s.entry
    intro a ha b hb hl hu hv
    have hi (i : ℕ) (h : i < 5) :
        Deterministic.Table.cell D a b+i < Deterministic.Table.cap D := by
      have h₁ := Nat.mul_le_mul_right (D^12) ha
      rw [Nat.succ_mul,← pow_add] at h₁
      change _ ≤ D^24 at h₁
      unfold Deterministic.Table.cap Deterministic.Table.cell
      omega
    dsimp only
    rw [he _ (by simpa using hi 0 (by decide)),he _ (hi 1 (by decide)),
      he _ (hi 2 (by decide)),he _ (hi 3 (by decide)),he _ (hi 4 (by decide))]
    exact hf a ha b hb hl hu hv

theorem setup : ∃ s : ℕ → Specs, Metadata speed s ∧
    ∀ d, (s d).d = d ∧ (2^60 ≤ d → (s d).Valid) := by
  have hd : Short speed (fun d => 2^d) := Short.two_pow speed
  have hn : Short speed (fun d => extent (2^d)) := (hd.powC 24).times 5
  have hv : Short speed (fun d => capValue (2^d)) := (hd.powC 12).plus 1
  have he : Short speed (fun d => exponent (2^d)) :=
    (Short.const speed 4).add (power_short hn hv)
  have ht : Word speed (fun d => (archive (2^d)).T) := by
    apply data_word (f:=fun d => GridData.entry (2^d)) hn hv
    intro Y G u i hu hi _
    exact GridData.entry_word (hd.pull hu) hi.word
  obtain ⟨C,hC⟩ := ht.wide.limit
  refine ⟨specs C,⟨.level speed,((Short.const speed 8).add he).add (.scale speed C),
    radius_word hn hv,hn.factorial,offset_word hn hv,ht⟩,fun d => ⟨rfl,fun h => valid h (hC d).le⟩⟩

abbrev Port := SlotName ⊕ Fin 3

def centerSlot : SlotName := .inr (.inr true)

def target (s : Specs) : Port → ℕ
  | .inl i => s.initial i
  | .inr i =>
    let M := s.initial centerSlot
    ![M+1,12*M,11*M+16] i

def outputs (s : ℕ → Specs) := Encoding.tuple (fun i d => target (s d) i)

theorem Metadata.target_word {s : ℕ → Specs} (h : Metadata speed s) (i : Port) :
    Word speed (fun d => target (s d) i) := by
  rcases i with i|i
  · exact h.initial i
  have h₁ := h.initial centerSlot
  fin_cases i
  · exact h₁.plus 1
  · exact h₁.times 12
  · exact (h₁.times 11).plus 16

/-- The input is one integer. Both the length parameter and the
number of steps of this one program have singly exponential bounds. -/
theorem machine : ∃ (s : ℕ → Specs) (m : Routine speed.input.shape (outputs s).shape) (C : ℕ),
    ∀ d, (s d).d = d ∧ (2^60 ≤ d → (s d).Valid) ∧ (s d).n ≤ 2^(C*(d+1)) ∧
      m.Runs (speed.input.store d) (2^(C*(d+1))) ((outputs s).store d) := by
  obtain ⟨s,hs,he⟩ := setup
  have ho : Fast speed (outputs s) :=
    Fast.tuple (f:=fun i d => target (s d) i) fun i => (hs.target_word i).runs
  obtain ⟨m,t,ht,hm⟩ := ho
  obtain ⟨C,hC⟩ := ht.add hs.n.bound
  refine ⟨s,m,C,fun d => ⟨(he d).1,(he d).2,?_,(hm d).mono ?_⟩⟩
  · exact (Nat.le_add_left ..).trans (hC d)
  · exact (Nat.le_add_right ..).trans (hC d)

end ShortGCD.Acceleration.Binary
