module

public import ShortGCD.Packed.Density
public import ShortGCD.Pivot.Shears

@[expose] public section

/-! # The positive reduced remainder and its two scale identities
-/

noncomputable section

namespace ShortGCD.Bezout

open Finset Packed
open scoped Classical

variable {T w g v i F d : ℕ}

def coeff (T w v : ℕ) := T / Nat.gcd T (T*v/w)

def cut (T w v : ℕ) := coeff T w v * v % w

lemma ordinary (v w : ℕ) : cut 1 w v = v%w := by simp [cut,coeff]

lemma closed_form (ht : 0 < T) (hw : 0 < w) (v : ℕ) :
    Nat.gcd T (T*v/w) * cut T w v = T*v % w := by
  obtain ⟨_,_,hr,hg⟩ := Pivot.reduced (v:=v) ht hw
  unfold cut coeff
  rw [hr]
  exact hg

lemma scaling (hg : 0 < g) (T w v : ℕ) :
    cut T (g*w) (g*v) = g*cut T w v := by
  unfold cut coeff
  rw [mul_left_comm T, Nat.mul_div_mul_left _ _ hg,mul_left_comm,Nat.mul_mod_mul_left]

lemma cyclic (hw : 0 < w) (T v : ℕ) :
    cut T w v = cut T w (v%w) := by
  have he : T*v/w = T*(v%w)/w + T*(v/w) := by
    conv => lhs; rw [← Nat.mod_add_div v w,mul_add,mul_left_comm T w,
      Nat.add_mul_div_left _ _ hw]
  unfold cut coeff
  rw [he,mul_comm T (v/w),Nat.gcd_add_mul_right_right,Nat.mul_mod_mod]

def targets (T w d : ℕ) :=
  (range w).filter fun v => 0 < cut T w v ∧ 2^d * cut T w v ≤ w

lemma targets_small (hw : 2 ≤ w) : w ≤ 4*#(targets 1 w 1) := by
  have h : Icc 1 (w/2) ⊆ targets 1 w 1 := by
    intro v hv
    obtain ⟨ha,hb⟩ := mem_Icc.mp hv
    have hh : v < w := by omega
    refine mem_filter.mpr ⟨mem_range.mpr hh,?_⟩
    rw [ordinary,Nat.mod_eq_of_lt hh,pow_one]
    omega
  have hd := card_le_card h
  rw [Nat.card_Icc] at hd
  omega

def window (T w i : ℕ) := Ioc (w*i/T) (w*i/T + w/(2*T))

lemma interior (ht : 0 < T) (hi : i < T) (hv : v ∈ window T w i) :
    v < w ∧ T*v/w = i ∧ 0 < T*v % w := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hv
  have ha : w*i < T*v :=
    (Nat.lt_mul_div_succ (w*i) ht).trans_le (Nat.mul_le_mul_left _ hl)
  have hb : T*v < w*(i+1) := by
    have h₀ := Nat.mul_le_mul_left T hu
    nlinarith [Nat.mul_div_le (w*i) T,Nat.mul_div_le w (2*T)]
  have hq : T*v/w = i :=
    Nat.div_eq_of_lt_le (by rw [mul_comm]; exact ha.le) (by rwa [mul_comm (i+1)])
  refine ⟨Nat.lt_of_mul_lt_mul_left (a:=T)
    (hb.trans_le ((Nat.mul_le_mul_left w hi).trans_eq (mul_comm ..))),hq,?_⟩
  rw [Nat.mod_eq_sub_mul_div,hq]
  omega

/-- When the normalized modulus is at least twice the product of primes,
the one-dimensional test succeeds with probability at least 1/(4D). -/
theorem targets_large {D : ℕ} (ht : 0 < T) (hw : 2*T ≤ w)
    (hd : T ≤ D*#(goodResidues T (2^d))) : w ≤ 4*D*#(targets T w d) := by
  let E := goodResidues T (2^d)
  have hw' : 0 < w := by omega
  have hi (i) (h : i ∈ E) : i < T ∧ 2^d ≤ T.gcd i :=
    ⟨mem_range.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hs : E.biUnion (window T w) ⊆ targets T w d := by
    intro v hv
    obtain ⟨i,h,hv⟩ := mem_biUnion.mp hv
    obtain ⟨hl,hq,hp⟩ := interior ht (hi i h).1 hv
    have he := closed_form ht hw' v
    rw [hq] at he
    refine mem_filter.mpr ⟨mem_range.mpr hl,Nat.pos_of_ne_zero
      (fun e => by rw [e,mul_zero] at he; omega),?_⟩
    exact (Nat.mul_le_mul_right _ (hi i h).2).trans (he.le.trans (Nat.mod_lt _ hw').le)
  have hj : (E : Set ℕ).PairwiseDisjoint (window T w) := by
    intro i hi' j hj h
    apply disjoint_left.mpr
    intro v hv hv'
    exact h ((interior ht (hi i hi').1 hv).2.1.symm.trans
      (interior ht (hi j hj).1 hv').2.1)
  have hc := card_le_card hs
  rw [card_biUnion hj] at hc
  simp only [window,Nat.card_Ioc,Nat.add_sub_cancel_left,sum_const,nsmul_eq_mul,
    Nat.cast_id] at hc
  have hm : 1 ≤ w/(2*T) := Nat.div_pos hw (by omega)
  calc
    _ ≤ 4*T*(w/(2*T)) := by
      nlinarith [Nat.lt_mul_div_succ w (by omega : 0 < 2*T)]
    _ ≤ 4*(D*#E)*(w/(2*T)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
    _ = 4*D*(#E*(w/(2*T))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hc

end ShortGCD.Bezout
