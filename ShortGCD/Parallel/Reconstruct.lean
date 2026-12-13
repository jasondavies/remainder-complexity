module

public import ShortGCD.Parallel.Channels

@[expose] public section

/-! # Recovering a binary input from a small set of residues
-/

noncomputable section

namespace ShortGCD.Parallel

open Finset Packed
open scoped Classical

variable {n t x k b p q A D : ℕ} {s : Finset ℕ} {P : ℕ}

/-- Enough residues to lift a word with two guard bits. -/
structure Source (P n : ℕ) (s : Finset ℕ) : Prop extends Pool P s where
  card : #s = n+2

def fragment (h : Source P n s) (p : s) (r : ℕ) : ℕ :=
  vector h.toPool fun q => if q = p.val then r else 0

def lifted (h : Source P n s) (x : ℕ) :=
  ∑ p : s, fragment h p (x%p.val)

theorem Source.large (h : Source P n s) : 4*2^n ≤ modulus s := by
  have ht := (modulus_bounds (s:=s) (A:=2) (P:=P)
    (fun p hp => ⟨(h.prime p hp).two_le,h.top p hp⟩)).1
  rw [h.card,pow_add,mul_comm] at ht
  exact ht

theorem Source.lift_mod (h : Source P n s) {p : s} (x : ℕ) :
    lifted h x ≡ x [MOD p.val] := by
  let f (q : s) := if p.val = q.val then x%q.val else 0
  have hf : (∑ q : s, f q) = x % p.val := by simp [f]
  have hm : lifted h x ≡ ∑ q : s, f q [MOD p.val] :=
    Nat.ModEq.sum fun q _ => vector_mod h.toPool (fun i => if i = q.val then x%q.val else 0)
      p.property
  rw [hf] at hm
  exact hm.trans (Nat.mod_mod ..)

theorem Source.restore (h : Source P n s) (hx : x < 2^n) : lifted h x % modulus s = x := by
  have hpair : s.toList.Pairwise Nat.Coprime := s.nodup_toList.pairwise_of_forall_ne
    (fun p hp q hq => (Nat.coprime_primes (h.prime _ (mem_toList.mp hp))
      (h.prime _ (mem_toList.mp hq))).mpr)
  have hc : lifted h x ≡ x [MOD modulus s] := by
    rw [modulus, ← prod_toList,Nat.modEq_list_prod_iff hpair]
    intro i
    exact h.lift_mod (p:=⟨_,mem_toList.mp (List.get_mem s.toList i)⟩) x
  exact Eq.trans hc (Nat.mod_eq_of_lt (hx.trans_le (by have := h.large; omega)))

def quotient (h : Source P n s) (x : ℕ) := lifted h x / modulus s

theorem Source.upper (h : Source P n s) (x : ℕ) : quotient h x ≤ n+2 := by
  apply Nat.div_le_of_le_mul
  have ht := sum_le_sum (s:=univ) (fun p : s => fun _ => show fragment h p (x%p.val) ≤ modulus s
    from (vector_bound h.toPool _).le)
  simpa only [lifted,sum_const,smul_eq_mul,card_univ,Fintype.card_coe,h.card,mul_comm] using ht

def part (h : Source P n s) (p : s) (r : ℕ) :=
  4*(n+2)*fragment h p r / modulus s

def estimate (h : Source P n s) (x : ℕ) := ∑ p : s, part h p (x%p.val)

theorem Source.estimate_le (h : Source P n s) (x : ℕ) : estimate h x ≤ (n+2)*(4*(n+2)) := by
  apply (sum_le_sum (s:=univ) (g:=fun _ => 4*(n+2)) ?_).trans
  · rw [sum_const,smul_eq_mul,card_univ,Fintype.card_coe,h.card]
  intro p _
  apply Nat.div_le_of_le_mul
  simpa [mul_comm] using Nat.mul_le_mul_left (4*(n+2))
    (show fragment h p (x%p.val) ≤ modulus s from (vector_bound h.toPool _).le)

theorem Source.error (h : Source P n s) (x : ℕ) :
    modulus s * estimate h x ≤ 4*(n+2)*lifted h x ∧
    4*(n+2)*lifted h x ≤ modulus s * (estimate h x + (n+2)) := by
  have hh (p : s) : 4*(n+2)*fragment h p (x%p.val) ≤
      modulus s * (part h p (x%p.val) + 1) :=
    (Nat.lt_mul_div_succ _ h.toPool.pos).le
  constructor
  · rw [estimate,lifted,mul_sum,mul_sum]
    exact sum_le_sum (fun _ _ => Nat.mul_div_le ..)
  · have ht := sum_le_sum (s:=univ) (fun p _ => hh p)
    rw [← mul_sum,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_coe,
      h.card,smul_eq_mul,mul_one] at ht
    exact ht

theorem Source.recover (h : Source P n s) (hx : x < 2^n) :
    (estimate h x + (n+2)) / (4*(n+2)) = quotient h x := by
  have he : x + modulus s * quotient h x = lifted h x := by
    simpa only [quotient,h.restore hx] using Nat.mod_add_div (lifted h x) (modulus s)
  obtain ⟨h₁,h₂⟩ := h.error x
  have ht : 4*(n+2)*x ≤ modulus s*(n+2) := by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by have := h.large; omega)
  have hu : estimate h x ≤ n+2 + 4*(n+2)*quotient h x := by
    apply Nat.le_of_mul_le_mul_left _ h.toPool.pos
    rw [← he, mul_add,mul_left_comm _ (modulus s)] at h₁
    rw [mul_add]
    exact h₁.trans (Nat.add_le_add_right ht _)
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_left _ h.toPool.pos
    rw [mul_comm (quotient h x),mul_left_comm]
    exact (Nat.mul_le_mul_left _ (he ▸ Nat.le_add_left ..)).trans h₂
  · rw [Nat.succ_mul,mul_comm (quotient h x)]
    omega

def correction (n T k : ℕ) := T*(n+2-k) + (2^n - (T*(n+2)) % 2^n)

def pieces (h : Source P n s) (x : ℕ) : Option s → ℕ
  | some p => fragment h p (x%p.val)
  | none => correction n (modulus s) (quotient h x)

theorem repair (h : x = A % D) (hb : 0 < b) (ht : A / D ≤ k) :
    (A + (D*(k-A/D) + (b-(D*k)%b))) % b = x % b := by
  have he := Nat.mod_add_div A D
  have hf : A + D*(k-A/D) = x+D*k := by
    rw [h,Nat.mul_sub]
    have := Nat.mul_le_mul_left D ht
    omega
  rw [← add_assoc,hf,add_assoc]
  have heq : D*k + (b-(D*k)%b) = ((D*k)/b+1)*b := by
    rw [Nat.succ_mul, mul_comm (_/_)]
    have := Nat.mod_add_div (D*k) b
    have := Nat.mod_lt (D*k) hb
    omega
  rw [heq,Nat.add_mul_mod_self_right]

theorem pieces_mod (h : Source P n s) (hx : x < 2^n) :
    (∑ p, pieces h x p) % 2^n = x := by
  rw [Fintype.sum_option,add_comm]
  change (lifted h x + correction n (modulus s) (quotient h x)) % 2^n = x
  rw [correction,quotient,repair (h.restore hx).symm (by positivity) (h.upper x),
    Nat.mod_eq_of_lt hx]

end ShortGCD.Parallel
