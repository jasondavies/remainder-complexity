module

public import ShortGCD.TC.Families
public import ShortGCD.Bezout.Evidence

@[expose] public section

/-! # Evaluating a cancelled remainder in a fixed number of stages
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

open State TC

variable {X : Type} {A : Context X} {n m k d B w t s : ℕ}
  {x u v : X → Row m} {a f g : X → ℕ} {z : X → State m}
  {table : X → Fin k → Row m} {p : Setting n}

/-- The product is taken over the whole fixed prime set. -/
theorem extract (hf : Word A d f) (hp : 2*n ≤ A.cap d) (p : Setting n) :
    Word A (d+26) (fun r => Nat.gcd p.T (f r)) := by
  let s := p.primes
  let u (i : s) (r : X) := if i.val ∣ f r then i.val else 1
  have he (r) : Nat.gcd p.T (f r) = ∏ i : s, u i r := by
    rw [p.product,p.factors.gcd_prod,prod_filter]
    exact prod_subtype s (fun _ => Iff.rfl) (fun i => if i ∣ f r then i else 1)
  have hu (i : s) : Word A (d+1) (u i) := by
    have hi := (p.factors.top _ i.2).trans hp
    have hv : Tiny A (d+1) (u i) := by
      have ht := hf.residue (p.factors.prime _ i.2).pos hi
      unfold u
      simp_rw [Nat.dvd_iff_mod_eq_zero]
      exact ht.map (fun v => if v = 0 then i.val else 1)
    apply hv.word
    intro r
    apply lt_of_le_of_lt _ Nat.lt_two_pow_self
    unfold u
    split
    · exact hi.trans (A.mono (by omega))
    exact A.pos _
  simp_rw [he]
  exact Word.product hu (by
    simpa [s] using (p.factors.size.trans hp).trans (A.mono (show d ≤ d+1 by omega)))

theorem one_word (A : Context X) (d : ℕ) : Word A d (fun _ => 1) :=
  Word.const (one_lt_pow₀ (by decide) (A.pos _).ne')

theorem coefficient (hf : Word A d f) (hg : Word A d g) (hp : 2*n ≤ A.cap d)
    (p : Setting n) (b : Bool) :
    Word A (d+271) (fun r => coeff (factorOf p.T b) (f r) (g r)) := by
  cases b with
  | false =>
    simp only [factorOf,Bool.false_eq_true,ite_false,coeff,Nat.gcd_one_left,Nat.div_one]
    exact one_word ..
  | true =>
    have hn : n < A.cap d := by have := A.pos d; omega
    have ht : Word A d (fun _ => p.T) :=
      Word.const (p.short.trans_lt (Nat.pow_lt_pow_right (by decide) hn))
    have he := extract ((ht.mul hg).div (hf.up 13)) (hp.trans (A.mono (by omega))) p
    exact (ht.up 155).div he

def Available (A : Context X) (d : ℕ) (x : X → Row m) :=
  ∀ i, Word A d (fun r => x r i)

theorem dot (hx : Available A d x) (hv : Available A d v) (hm : m ≤ A.cap d) :
    Word A (d+23) (fun r => form (x r) (v r)) := by
  exact Word.sum (fun i => (hx i).mul (hv i))
    (by rw [Fintype.card_fin]; exact hm.trans (A.mono (by omega)))

structure Visible (A : Context X) (d : ℕ) (z : X → State m) : Prop where
  value : Word A d (fun r => (z r).w)
  coeffs : Available A d (fun r => (z r).u)

lemma Visible.up (h : Visible A d z) (c : ℕ) : Visible A (d+c) z :=
  ⟨h.value.up c,fun i => (h.coeffs i).up c⟩

theorem trial (hx : Available A d x) (hv : Available A d v) (hz : Visible A d z)
    (ha : Word A d a) (hm : m ≤ A.cap d) (hp : 2*n ≤ A.cap d)
    (p : Setting n) (b : Bool) :
    Visible A (d+830) (fun r => tryRow (factorOf p.T b) (a r) (x r) (v r) (z r)) := by
  have hU := dot hx hv hm
  have hq := coefficient (hz.value.up 23) hU (hp.trans (A.mono (by omega))) p b
  have hV := hq.mul (hU.up 271)
  have hj := hV.div (hz.value.up 307)
  refine ⟨(hV.mod (hz.value.up 307)).up 352,fun i => ?_⟩
  have hb := (hj.mul ((hz.coeffs i).up 423)).mod (ha.up 436)
  have hs := (ha.up 607).sub hb
  exact (((hq.mul ((hv i).up 294)).up 342).add hs).mod (ha.up 659)

end ShortGCD.Bezout
