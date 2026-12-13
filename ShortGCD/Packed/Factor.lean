module

public import ShortGCD.Packed.Logarithm
public import ShortGCD.Packed.Exponential
public import ShortGCD.Packed.Polynomial

@[expose] public section

/-! # Constant-length arithmetic for gcd with a fixed prime product

All the integers have a common polynomial bit bound. Two evaluations,
one reduction and one rounding division suffice. The supplied constants
depend only on P and the chosen set of primes.
-/

noncomputable section

namespace ShortGCD.Packed

open Finset Polynomial

variable {P x : ℕ} {s : Finset ℕ}

def degreeBound (P : ℕ) := 16*P^5
def bits (P : ℕ) := 512*P^8
def space (P : ℕ) := 2^(P^20)
def ringSize (P : ℕ) (s : Finset ℕ) := (modulus s)^precision P
def polyLog (P : ℕ) (s : Finset ℕ) := logs s (scale P) (precision P)
def polyExp (P : ℕ) (s : Finset ℕ) := series (scale P) (ringSize P s) (steps (P^2))
def denom (P : ℕ) (s : Finset ℕ) := denominator (ringSize P s) (steps (P^2))
def base (P : ℕ) := radix (degreeBound P) (bits P)

theorem Pool.ring_pos (h : Pool P s) : 0 < ringSize P s := pow_pos h.pos _

theorem Pool.ring_le (h : Pool P s) : ringSize P s ≤ 2^(4*P^4) := by
  apply (Nat.pow_le_pow_left h.bound _).trans
  rw [←pow_mul,precision]
  exact le_of_eq (congrArg ((2:ℕ)^·) (by ring))

theorem Pool.small_log (h : Pool P s) (hp : 2 ≤ P) :
    Small (polyLog P s) (degreeBound P) (bits P) := by
  let e := precision P
  let m := e+(e+e*e)*e
  have hp' : 0 < P := by omega
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro p hs
    refine (natDegree_C_mul_le ..).trans ((degree_test ..).trans ?_)
    have he : precision P * (precision P * P) = degreeBound P := by
      unfold precision degreeBound
      ring
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h.top p hs))).trans_eq he
  · rw [polyLog, logs, eval_finsetSum]
    have he (p : ℕ) (hs : p ∈ s) :
        (weighted (modulus s) e p (weight (scale P) e p)).eval 1 ≤
          2^(4*P^4) * (2^P)^m := by
      have hc : p ≤ scale P := (h.top _ hs).trans (by unfold scale; nlinarith)
      rw [weighted,eval_mul,eval_C]
      have hm : (modulus s/p)^e * weight (scale P) e p ≤ ringSize P s := by
        apply (Nat.mul_le_mul_left _ (weight_le (h.prime p hs) hc e)).trans
        rw [← mul_pow,Nat.div_mul_cancel (h.dvd hs)]
        exact le_rfl
      exact Nat.mul_le_mul (hm.trans h.ring_le)
        ((bound_test (h.prime p hs).pos e).trans
          (Nat.pow_le_pow_left ((h.top p hs).trans Nat.lt_two_pow_self.le) _))
    refine (sum_le_sum (g:=fun _ => 2^(4*P^4) * (2^P)^m) he).trans ?_
    rw [sum_const,smul_eq_mul]
    apply (Nat.mul_le_mul_right _ (h.size.trans Nat.lt_two_pow_self.le)).trans
    rw [←pow_mul,←pow_add,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold m e precision bits
    have hl (i : ℕ) (hi : i ≤ 8) := Nat.pow_le_pow_right hp' hi
    linarith only [hl 1 (by decide),hl 4 (by decide),hl 3 (by decide),hl 5 (by decide),
      hl 7 (by decide), Nat.zero_le (P^8)]

theorem Pool.denom_pos (h : Pool P s) : 0 < denom P s :=
  Nat.mul_pos (Nat.factorial_pos _) (pow_pos h.ring_pos _)

theorem Pool.denom_le (h : Pool P s) : denom P s ≤ 2^(96*P^8) := by
  let n := steps (P^2)
  have he : n = 8*P^4 := by unfold n steps; ring
  have hb : n.factorial ≤ (2^n)^n :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  apply (Nat.mul_le_mul hb (Nat.pow_le_pow_left h.ring_le n)).trans
  rw [←pow_mul,←pow_mul,←pow_add,he]
  exact le_of_eq (congrArg ((2:ℕ)^·) (by ring))

theorem Pool.small_exp (h : Pool P s) (hp : 2 ≤ P) :
    Small (polyExp P s) (degreeBound P) (bits P) := by
  have hp' : 0 < P := by omega
  let n := steps (P^2)
  have he : n = 8*P^4 := by unfold n steps; ring
  constructor
  · refine degree_series.trans ?_
    change n ≤ _
    rw [he,degreeBound]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hp' (by decide))
  · have hc : 1 ≤ scale P := by unfold scale; nlinarith
    refine (bound_series (n:=n) hc h.ring_pos).trans ?_
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.lt_two_pow_self.le) h.denom_le)
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)).trans
    rw [←pow_mul,←pow_add,←pow_add,he,scale,bits]
    apply Nat.pow_le_pow_right (by decide)
    linarith only [Nat.pow_le_pow_right hp' (by decide : 4 ≤ 8),
      Nat.pow_le_pow_right hp' (by decide : 6 ≤ 8),Nat.zero_le (P^8)]

def packedSpace (P : ℕ) := 2^((bits P+2)*(degreeBound P+1)^2)

/-- Leave room for the additions in the rounding step. -/
theorem pack_room (hp : 1024 ≤ P) : 3 * packedSpace P < space P := by
  have hp' : 0 < P := by omega
  have ha : 3 * packedSpace P < 2^2 * packedSpace P :=
    Nat.mul_lt_mul_of_pos_right (by decide) (by unfold packedSpace; positivity)
  refine ha.trans_le ?_
  rw [packedSpace,← pow_add,space]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have h₁ : bits P + 2 ≤ 514*P^8 := by
    unfold bits
    linarith [pow_pos hp' 8]
  have h₂ : degreeBound P + 1 ≤ 17*P^5 := by
    unfold degreeBound
    linarith [pow_pos hp' 5]
  apply (Nat.add_le_add_left (Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₂ 2)) 2).trans
  calc
    _ = 2 + (514*17^2)*P^18 := by ring
    _ ≤ (2+514*17^2)*P^18 := by rw [add_mul]; gcongr; exact Nat.le_mul_of_pos_right _ (by positivity)
    _ ≤ P^2*P^18 := Nat.mul_le_mul_right _ (le_trans (by decide) (Nat.pow_le_pow_left hp _))
    _ = P^20 := by ring

theorem pack_size (hp : 1024 ≤ P) : packedSpace P ≤ space P :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans (pack_room hp).le

theorem input_size (hp : 2 ≤ P) (h : Pool P s) :
    modulus s * 2^(P^4) ≤ 2^(bits P) := by
  apply (Nat.mul_le_mul_right _ h.bound).trans
  rw [←pow_add,bits]
  apply Nat.pow_le_pow_right (by decide)
  have hp' : 0 < P := by omega
  linarith only [Nat.pow_le_pow_right hp' (by decide : 2 ≤ 8),
    Nat.pow_le_pow_right hp' (by decide : 4 ≤ 8),Nat.zero_le (P^8)]

/-- Five fixed constants in addition to the modulus T. D is the radix,
A and B are the packed evaluations, S removes the surplus prime-power
terms, and E is the Taylor denominator. -/
structure Constants where
  D : ℕ
  A : ℕ
  B : ℕ
  S : ℕ
  E : ℕ

namespace Constants

def frac (q : Constants) (x : ℕ) := q.A % (q.D-x) % q.S

def numerator (q : Constants) (x : ℕ) := q.B % (q.D-q.frac x)

def recover (q : Constants) (x : ℕ) := (2*q.numerator x + q.E)/(2*q.E)

def entries (q : Constants) : Finset ℕ := {q.D,q.A,q.B,q.S,q.E}

structure Valid (q : Constants) (T L U : ℕ) : Prop where
  pos : 0 < q.S
  denom : 0 < q.E
  fit : ∀ a ∈ q.entries, a ≤ U
  large : T*L < q.D
  multiple : q.S ≤ q.D
  exact : ∀ x ≤ T*L, q.recover x = T.gcd x

end Constants

theorem Pool.packed_constants (h : Pool P s) (hp : 1024 ≤ P) :
    ∃ q : Constants, q.Valid (modulus s) (2^(P^4)) (packedSpace P) := by
  have hp' : 2 ≤ P := by omega
  have hp₀ : 0 < P := by omega
  have hl := h.small_log hp'
  have he := h.small_exp hp'
  let D := base P
  let A := (polyLog P s).eval D
  let B := (polyExp P s).eval D
  let S := ringSize P s
  let E := denom P s
  have hD : D ≤ packedSpace P := hl.constants.1
  have hA : A ≤ packedSpace P := hl.constants.2
  have hB : B ≤ packedSpace P := he.constants.2
  have hS : S ≤ 2^(bits P) := by
    apply h.ring_le.trans
    apply Nat.pow_le_pow_right (by decide)
    unfold bits
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hp₀ (by decide))
  have hE : E ≤ 2^(bits P) := h.denom_le.trans (Nat.pow_le_pow_right
    (by decide) (Nat.mul_le_mul_right _ (by decide : 96 ≤ 512)))
  have hb : 2^(bits P) < D :=
    (Nat.le_add_left ..).trans_lt (hl.radix_gt (le_refl _))
  have hS' := (hS.trans hb.le).trans hD
  have hE' := (hE.trans hb.le).trans hD
  have hi := input_size hp' h
  let q : Constants := ⟨D,A,B,S,E⟩
  refine ⟨q,h.ring_pos,h.denom_pos,?_,hi.trans_lt hb,hS.trans hb.le,?_⟩
  · intro a ha
    simp only [q, Constants.entries,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> assumption
  intro x hx
  have hu : q.frac x = code s (scale P) (precision P) x := by
    change (polyLog P s).eval D % (D-x) % S = _
    rw [show (polyLog P s).eval D % (D-x) = _ from hl.decode (hx.trans hi)]
    exact h.unwrap hp' x
  have hv : q.frac x ≤ 2^(bits P) := (Nat.mod_lt _ h.ring_pos).le.trans hS
  have hw : q.numerator x = (polyExp P s).eval (code s (scale P) (precision P) x) :=
    (he.decode hv).trans (congrArg (fun a => (polyExp P s).eval a) hu)
  obtain ⟨hl',hu'⟩ := h.precise hp' x
  rw [Constants.recover,hw]
  exact exact_product (Nat.gcd_pos_of_pos_left x h.pos) (by nlinarith : 1 ≤ P^2)
    h.ring_pos hl' (h.log_bound x) hu'

theorem Pool.constants (h : Pool P s) (hp : 1024 ≤ P) :
    ∃ q : Constants, q.Valid (modulus s) (2^(P^4)) (space P) := by
  obtain ⟨q,hq⟩ := h.packed_constants hp
  exact ⟨q,hq.pos,hq.denom,fun a ha => (hq.fit a ha).trans (pack_size hp),
    hq.large,hq.multiple,hq.exact⟩

end ShortGCD.Packed
