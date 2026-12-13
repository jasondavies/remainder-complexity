module

public import ShortGCD.Lucas.Numbers

@[expose] public section

/-! # Reflection and translation of Lucas indices modulo U c m
-/

namespace ShortGCD.Lucas

variable {c g i j k m n r s t x y z : ℕ}

/-- Reflection at m relates indices m+k and m-k, with alternating sign. -/
theorem reflect (c : ℕ) (hk : k ≤ m) :
    (U c (m+k) : ZMod (U c m)) = (-1)^(k+1) * (U c (m-k) : ZMod (U c m)) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    obtain _ | m := m
    · omega
    rw [step, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]
    simp
  | more k ih ih' =>
    have eq : U c (m-k) = c * U c (m-(k+1)) + U c (m-(k+2)) := by
      simpa only [show m-(k+2)+2 = m-k by omega, show m-(k+2)+1 = m-(k+1) by omega]
        using step c (m-(k+2))
    rw [← add_assoc,step, Nat.cast_add, Nat.cast_mul,add_assoc m k,
      ih' (by omega),ih (by omega),eq,Nat.cast_add,Nat.cast_mul]
    rw [pow_succ _ (k+1+1),pow_succ _ (k+1)]
    ring

theorem translate (c i : ℕ) (hm : 0 < m) :
    (U c (2*m+i) : ZMod (U c m)) = (-1)^m * (U c i : ZMod (U c m)) := by
  have h : (U c (2*m) : ZMod (U c m)) = 0 := by
    rw [two_mul,reflect c le_rfl]
    simp
  induction i using Nat.twoStepInduction with
  | zero => simp [h]
  | one =>
    have he : U c (2*m+1) = c * U c (2*m) + U c (m+(m-1)) := by
      simpa only [show m+(m-1)+2 = 2*m+1 by omega,show m+(m-1)+1 = 2*m by omega]
        using step c (m+(m-1))
    rw [he,Nat.cast_add,Nat.cast_mul,h,reflect c (Nat.sub_le m 1)]
    rw [show m-(m-1) = 1 by omega, show m-1+1 = m by omega,mul_zero,zero_add]
  | more i ih ih' =>
    rw [← add_assoc,step,Nat.cast_add,Nat.cast_mul,add_assoc (2*m) i,ih',ih,step]
    push_cast
    ring

theorem periodic (c i q : ℕ) (hm : 0 < m) :
    (U c (2*m*q+i) : ZMod (U c m)) =
      (-1)^(m*q) * (U c i : ZMod (U c m)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*m*q),add_assoc,translate c _ hm,ih,
      Nat.mul_succ m,add_comm (m*q),pow_add,mul_assoc]

theorem reverse (c : ℕ) (hl : i ≤ m) :
    (U c (2*m-i) : ZMod (U c m)) =
      (-1)^(m-i+1) * (U c i : ZMod (U c m)) := by
  rw [show 2*m-i = m+(m-i) by omega,reflect c (Nat.sub_le ..),
    show m-(m-i) = i by omega]

lemma sign (m i : ℕ) : (-1 : ZMod m)^i = 1 ∨ (-1 : ZMod m)^i = -1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    rcases ih with h|h <;> simp [h]

lemma mod_pos (he : (x : ZMod m) = y) (hy : y < m) : x%m = y := by
  rw [← ZMod.val_natCast,he,ZMod.val_natCast_of_lt hy]

lemma mod_neg (he : (x : ZMod m) = - (y:ZMod m)) (hy : 0 < y) (hl : y ≤ m) :
    x%m = m-y := by
  apply mod_pos _ (by omega)
  rw [Nat.cast_sub hl,ZMod.natCast_self,zero_sub,he]

lemma mod_zero (he : (x : ZMod m) = 0) : x%m = 0 :=
  Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp he)

end ShortGCD.Lucas
