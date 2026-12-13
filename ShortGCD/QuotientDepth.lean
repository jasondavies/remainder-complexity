module

public import ShortGCD.Continuants
public import ShortGCD.OptimalPaths

@[expose] public section

/-! # A depth lower bound from the largest partial quotient

The estimate applies to every positive value in the parallel closure,
with unbounded storage and arbitrary choice of operands at each step.
-/

namespace ShortGCD.Continuants

open OptimalPaths (rounds rounds_succ)

variable {a b x y z H Q d : ℕ}

def Small (a b H x : ℕ) :=
  x ≤ a ∧ ∃ u v : ℤ, (x:ℤ) = u*a+v*b ∧ |v| ≤ H

lemma Small.mono (h : Small a b H x) {K : ℕ} (hk : H ≤ K) : Small a b K x := by
  obtain ⟨h,u,v,he,hv⟩ := h
  exact ⟨h,u,v,he,hv.trans (by exact_mod_cast hk)⟩

lemma Small.mod (hd : Digits Q a b) (hh : 0 < H) (hx : Small a b H x)
    (hy : Small a b H y) (hp : 0 < y) : Small a b ((Q+3)*H^2) (x%y) := by
  obtain ⟨hx,u,v,he,hv⟩ := hx
  obtain ⟨_,r,s,hf,hs⟩ := hy
  have hq : x/y ≤ (Q+2)*H :=
    Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self x y).trans
      (hx.trans (hd.separation hp hf hh hs))) hp
  refine ⟨(Nat.mod_le ..).trans hx,u-(x/y:ℕ)*r,v-(x/y:ℕ)*s,?_,?_⟩
  · have h : (x:ℤ) = (x%y:ℕ) + (x/y:ℕ)*(y:ℤ) := by
      exact_mod_cast (show x = x%y+x/y*y by rw [mul_comm,Nat.mod_add_div])
    rw [he,hf] at h
    linear_combination -h
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    apply (add_le_add hv (mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg _))).trans
    have he' : H + x/y*H ≤ (Q+3)*H^2 := by
      calc
        _ ≤ H*H + ((Q+2)*H)*H :=
          Nat.add_le_add (Nat.le_mul_of_pos_left _ hh) (Nat.mul_le_mul_right _ hq)
        _ = _ := by ring
    exact_mod_cast he'

lemma Digits.small (hd : Digits Q a b) (d : ℕ) :
    ∃ H : ℕ, 0 < H ∧ (Q+3)*H ≤ (Q+3)^(2^d) ∧ ∀ x ∈ rounds d {a,b}, Small a b H x := by
  induction d with
  | zero =>
    have h : b ≤ a := by cases hd with
      | stop => omega
      | step _ h _ _ => exact h
    refine ⟨1,by decide,by simp,?_⟩
    simp only [rounds,Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro _ (rfl|rfl)
    · exact ⟨le_rfl,1,0,by simp,by simp⟩
    · exact ⟨h,0,1,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨H,hh,hk,hs⟩ := ih
    refine ⟨(Q+3)*H^2,by positivity,?_,?_⟩
    · rw [← Nat.mul_assoc,← pow_two,← mul_pow,pow_succ 2 d,pow_mul]
      exact Nat.pow_le_pow_left hk _
    · rw [rounds_succ]
      rintro _ (hx|⟨x,hx,y,hy,hp,rfl⟩)
      · exact (hs _ hx).mono (by
          rw [pow_two]
          exact (Nat.le_mul_of_pos_left _ hh).trans (Nat.le_mul_of_pos_left _ (by omega)))
      · exact Small.mod hd hh (hs x hx) (hs y hy) hp

/-- In particular, a pair with all Euclidean quotients at most Q and
larger reduced input A requires at least log₂(log_{Q+3} A) parallel
rounds to produce its gcd. -/
theorem parallel_bound (hd : Digits Q a b) (hx : x ∈ rounds d {a,b}) (hp : 0 < x) :
    a ≤ (Q+3)^(2^d)*x := by
  obtain ⟨H,hh,hk,hs⟩ := hd.small d
  obtain ⟨_,u,v,he,hv⟩ := hs x hx
  exact (hd.separation hp he hh hv).trans (Nat.mul_le_mul_right _
    ((Nat.mul_le_mul_right H (by omega : Q+2 ≤ Q+3)).trans hk))

end ShortGCD.Continuants
