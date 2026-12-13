module

public import ShortGCD.Acceleration.Binary.Sums

@[expose] public section

/-! # Packing an arithmetic progression of moduli

The common step is divisible by every nonzero index difference.
Each modulus is one more than a multiple of the step. Squaring
that multiple gives a simultaneous formula for the inverses.
-/

noncomputable section

namespace ShortGCD.Acceleration.Binary

open Finset
open scoped Classical

namespace Packing

def distance (i j : ℕ) := (j-i)+(i-j)

def inverse (P m i j : ℕ) :=
  let c := (m-1)^2 / (P*distance i j)
  if i < j then c else c*(m-1)

def term (P : ℕ) (m : ℕ → ℕ) (i j : ℕ) :=
  if i = j then 1 else inverse P (m i) i j * m j

def encode (n P : ℕ) (m z : ℕ → ℕ) :=
  ∑ i ∈ range n, z i * ∏ j ∈ range n, term P m i j

variable {P b n i j : ℕ} {m : ℕ → ℕ}

theorem inverse_spec (hi : 0 < m i) (hp : P ∣ m i-1)
    (hd : distance i j ∣ P) (hne : i ≠ j)
    (hm : ∀ k, m k = b + P*k) : (term P m i j : ZMod (m i)) = 1 := by
  let t := P*distance i j
  let c := (m i-1)^2 / t
  have hdiv : t ∣ (m i-1)^2 := by
    rw [pow_two]
    exact Nat.mul_dvd_mul hp (hd.trans hp)
  have hm1 : ((m i-1 : ℕ) : ZMod (m i)) = -1 := by
    rw [Nat.cast_sub hi,Nat.cast_one,ZMod.natCast_self,zero_sub]
  have he : (c : ZMod (m i)) * t = 1 := by
    rw [← Nat.cast_mul,show c*t = (m i-1)^2 from Nat.div_mul_cancel hdiv,
      Nat.cast_pow,hm1]
    simp
  rw [term,ite_eq_right hne,inverse]
  split
  · have eq : m j = m i+t := by
      unfold t distance
      rw [hm j,hm i,Nat.sub_eq_zero_of_le (show i ≤ j by omega),add_zero,add_assoc,
        ← mul_add,Nat.add_sub_of_le (by omega)]
    rw [Nat.cast_mul,show (m j : ZMod (m i)) = t by
      rw [eq,Nat.cast_add,ZMod.natCast_self,zero_add]]
    exact he
  · have eq : m i = m j+t := by
      unfold t distance
      rw [hm j,hm i,Nat.sub_eq_zero_of_le (show j ≤ i by omega),zero_add,add_assoc,
        ← mul_add,Nat.add_sub_of_le (by omega)]
    have hmj : (m j : ZMod (m i)) = -t := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add,← eq,ZMod.natCast_self]
    rw [Nat.cast_mul,Nat.cast_mul,hm1,hmj,mul_neg_one,neg_mul_neg]
    exact he

theorem residue (hn : i < n) (hP : P = n.factorial) (hm : ∀ k, m k = b+P*k)
    (hi : 0 < m i) (hp : P ∣ m i-1) (z : ℕ → ℕ) (hz : z i < m i) :
    encode n P m z % m i = z i := by
  have h : (encode n P m z : ZMod (m i)) = z i := by
    rw [encode,Nat.cast_sum,sum_eq_single_of_mem i (mem_range.mpr hn)]
    · rw [Nat.cast_mul,Nat.cast_prod]
      suffices (∏ j ∈ range n, (term P m i j : ZMod (m i))) = 1 by rw [this,mul_one]
      refine prod_eq_one fun j hj => ?_
      by_cases he : i = j
      · simp [term,he]
      apply inverse_spec hi hp _ he hm
      rw [hP]
      have := mem_range.mp hj
      unfold distance
      apply Nat.dvd_factorial <;> omega
    · intro j _ hne
      rw [Nat.cast_mul,Nat.cast_prod]
      have he : (term P m j i : ZMod (m i)) = 0 := by
        rw [term,ite_eq_right hne,Nat.cast_mul,ZMod.natCast_self,mul_zero]
      rw [prod_eq_zero (mem_range.mpr hn) he,mul_zero]
  exact ((ZMod.natCast_eq_natCast_iff' ..).mp h).trans (Nat.mod_eq_of_lt hz)


variable {X : Type} {F : Domain X} {stride value row col count : X → ℕ}

theorem inverse_word (hP : Word F stride) (hm : Word F value)
    (hi : Word F row) (hj : Word F col) :
    Word F (fun x => inverse (stride x) (value x) (row x) (col x)) := by
  have hd := (hj.sub hi).add (hi.sub hj)
  have ha := hm.sub (.const F 1)
  have hc := (ha.powC 2).div (hP.mul hd)
  exact Word.choose (hi.lt hj) hc (hc.mul ha)

theorem encode_word {m z : X → ℕ → ℕ} (hn : Short F count) (hP : Word F stride)
    (hm : Listed F count m) (hz : Listed F count z) :
    Word F (fun x => encode (count x) (stride x) (m x) (z x)) := by
  refine Word.sum (a:=fun x i => z x i * ∏ j ∈ range (count x), term (stride x) (m x) i j) hn ?_
  intro Y G u i hu hi hli
  refine (hz hu hi hli).mul (Word.prod (a:=fun y j => term (stride (u y)) (m (u y)) (i y) j)
    (hn.pull hu) ?_)
  intro Z R v j hv hj hlj
  have hrow := (hi.pull hv).word
  have hcol := hj.word
  exact Word.choose (hrow.eq hcol) (.const R 1)
    ((inverse_word (hP.pull (hu.comp hv)) ((hm hu hi hli).pull hv) hrow hcol).mul
      (hm (hu.comp hv) hj hlj))

end Packing

end ShortGCD.Acceleration.Binary
