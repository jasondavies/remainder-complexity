module

public import ShortGCD.Deterministic.Metadata

@[expose] public section

/-! # Bounds on valid packages

The length bound for the CRT table is elementary in the speed.
Evaluating all opening coefficients also has elementary overhead.
The latter follows from the relative computation proof itself by
supplying the six parameters in unary.
-/

noncomputable section

namespace ShortGCD.Deterministic

open FixedRegister.Pulses Words Finset
open scoped Classical

variable {d : ℕ → ℕ} {s : ℕ → Specs}

lemma Elementary.factorial (hd : Elementary d) :
    Elementary (fun j => (d j).factorial) :=
  (hd.pow hd).of_le fun _ => Nat.factorial_le_pow _

lemma length_elementary : Elementary Specs.lengthBound := by
  let D (j : ℕ) := 2^j
  let n (j : ℕ) := Table.cap (D j)
  let v (j : ℕ) := D j ^ 12 + 1
  have hd : Elementary D := (Elementary.const 2).pow .identity
  have hn : Elementary n := (Elementary.const 5).mul (hd.pow (.const 24))
  have hv : Elementary v := (hd.pow (.const 12)).add (.const 1)
  have hp := hn.factorial
  have h₁ := (Elementary.const 64).mul ((hp.add (.const 1)).add (hp.mul hn))
  have h₂ := ((Elementary.const 16).mul ((hv.add (.const 2)).pow (.const 2))).add
    ((Elementary.const 65536).mul hv)
  have ht : Elementary (fun j => Archive.bits (n j) (v j)) :=
    (Elementary.const 4).add (h₁.add h₂)
  exact ((Elementary.const 8).add ht).add
    (((Elementary.const 2).mul ((Elementary.const 2).pow ht)).pow hn)

namespace Words.Specs

def magnitude (s : Specs) := s.d+s.n+s.A.r+s.A.P+s.A.c+s.A.T

def param (s : Specs) : Fin 6 → ℕ :=
  ![s.d,s.n,s.A.r,s.A.P,s.A.c,s.A.T]

def parameters : Domain Specs :=
  ⟨.vector (fun i => .unary (fun s => s.param i)),magnitude⟩

lemma read_param (i : Fin 6) : Number parameters (fun s => s.param i) := by
  have h := Maps.component (fun j : Fin 6 => Encoding.unary (fun s : Specs => s.param j)) i
  refine .get ((Count.unary (fun s : Specs => s.param i)).comp h) ⟨id,.identity,?_⟩
  intro s
  change s.param i ≤ s.magnitude
  fin_cases i <;> simp [param,magnitude] <;> omega

lemma metadata : Metadata parameters id :=
  ⟨read_param 0,read_param 1,read_param 2,read_param 3,read_param 4,read_param 5⟩

lemma simultaneous {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ)
    (h : ∀ i, LinearHeight (u i)) :
    ∃ K, LinearHeight K ∧ ∀ j i, u i j ≤ K j :=
  ⟨_,LinearHeight.sup univ h,fun j i =>
    Finset.le_sup (f:=fun t => u t j) (mem_univ i)⟩

lemma opening_height (h : LinearHeight (fun j => (s j).magnitude)) :
    ∃ K, LinearHeight K ∧ ∀ j i, (s j).initial i ≤ K j := by
  apply simultaneous (fun i j => (s j).initial i)
  intro i
  obtain ⟨T,he,hT⟩ := (metadata.initial i).limit
  exact (h.comp he).of_le fun j => hT (s j)

lemma magnitude_bound (s : Specs) (h : s.Valid) :
    s.magnitude ≤ s.d+s.n+4*2^s.n := by
  obtain ⟨_,_,_,⟨i,hi,he⟩,hP,hc,_,hT,_⟩ := h
  have h₁ := he.le.trans (Nat.pow_le_pow_right (by decide) hi)
  unfold magnitude
  unfold Archive.den at *
  omega

lemma choose_speed (hd : LinearHeight d) :
    ∃ s : ℕ → Specs, LinearHeight (fun j => (s j).magnitude) ∧
      ∀ j, d j ≤ (s j).d ∧ (s j).Valid := by
  let v (j : ℕ) := 2^60 + d j
  have hv : LinearHeight v := (LinearHeight.const _).add hd
  choose s he hn hs using fun j => valid_bounded (v j) (Nat.le_add_right ..)
  have h₁ : LinearHeight (fun j => (s j).d) := hv.of_le (fun j => (he j).le)
  have h₂ : LinearHeight (fun j => (s j).n) := (hv.comp length_elementary).of_le hn
  have h₃ := (h₁.add h₂).add
    ((LinearHeight.const 4).mul ((LinearHeight.const 2).pow h₂))
  refine ⟨s,h₃.of_le (fun j => magnitude_bound _ (hs j)),fun j => ⟨?_,hs j⟩⟩
  rw [he]
  exact Nat.le_add_left ..

end Words.Specs
end ShortGCD.Deterministic
