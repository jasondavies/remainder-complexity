module

public import ShortGCD.Lucas.Reflection

@[expose] public section

/-! # Extracting a Lucas number from two adjacent residues

A residue may be a sequence entry or its complement. Comparing
the two residues tells us which operation to use. The tie and
zero cases also cover the equal initial Fibonacci numbers.
-/

namespace ShortGCD.Lucas

variable {c g i j k m n r s t x y z : ℕ}

def back (z y : ℕ) := if z%y = 0 then y else z%y

def choose (z x y : ℕ) :=
  if y = 0 then (if x = 0 then z else back z x)
  else if y < x then y else back z y

def project (z a b : ℕ) := choose z (a%z) (b%z)

def Entry (c b x : ℕ) := ∃ i, 0 < i ∧ i ≤ b ∧ x = U c i

variable {a b : ℕ}

lemma Entry.le (h : Entry c i a) (hi : i ≤ j) : Entry c j a := by
  obtain ⟨t,ht,ht',he⟩ := h
  exact ⟨t,ht,ht'.trans hi,he⟩

lemma Entry.self (c : ℕ) (hi : 0 < i) : Entry c i (U c i) := ⟨i,hi,le_rfl,rfl⟩

lemma Entry.one (c : ℕ) (hi : 0 < i) : Entry c i 1 := ⟨1,by decide,hi,by simp⟩

lemma smaller (hc : 0 < c) (hm : 1 < U c m) (hi : i < m) : U c i < U c m := by
  rcases lt_or_ge i 2 with hi'|hi'
  · exact (mono hc (show i ≤ 1 by omega)).trans_lt (by simpa)
  exact strict hc (by omega) hi

lemma back_half (hp : 0 < y) (hy : 2*y ≤ z) : back z (z-y) = y := by
  rcases hy.lt_or_eq with hl|he
  · have h : z % (z-y) = y := by
      conv_lhs => lhs; rw [show z = y + (z-y) by omega]
      rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    simp [back,h,hp.ne']
  · have h : z % (z-y) = 0 := by
      rw [show z-y = y by omega,← he,Nat.mul_mod_left]
    rw [back,ite_eq_left h]
    omega

lemma back_adj (hc : 0 < c) (hi : 0 < i) : Entry c i (back (U c (i+1)) (U c i)) := by
  obtain _|i := i
  · omega
  rw [back,step, Nat.mul_comm c, Nat.mul_add_mod]
  split
  · exact .self _ hi
  next h =>
    have hh : U c i < U c (i+1) := (mono hc (Nat.le_succ _)).lt_of_ne (by
      intro e
      rw [e,Nat.mod_self] at h
      contradiction)
    rw [Nat.mod_eq_of_lt hh] at h ⊢
    exact ⟨i,Nat.pos_of_ne_zero (fun e => h (by simp [e])),Nat.le_succ _,rfl⟩

lemma back_compl (hc : 0 < c) (hm : 1 < U c m) (hi : 0 < i) (hl : i < m) :
    Entry c i (back (U c m) (U c m-U c i)) := by
  by_cases hy : 2*U c i ≤ U c m
  · rw [back_half (pos hc hi) hy]
    exact .self _ hi
  have hi' : 2 ≤ i := by
    by_contra! hs
    rw [show i = 1 by omega,one] at hy
    omega
  have he : m = i+1 := by
    by_contra hs
    exact hy ((twice hc hi').le.trans (mono hc (by omega)))
  subst m
  obtain _|j := i
  · omega
  have h₁ : c = 1 := by
    by_contra hh
    rw [step] at hy
    exact hy ((Nat.mul_le_mul_right _ (show 2 ≤ c by omega)).trans (Nat.le_add_right ..))
  subst c
  rw [step, one_mul, Nat.add_sub_cancel_left]
  have eq : back (U 1 (j+1) + U 1 j) (U 1 j) = back (U 1 (j+1)) (U 1 j) := by
    simp only [back,Nat.add_mod_right]
  rw [eq]
  exact (back_adj (by decide : 0 < 1) (by omega : 0 < j)).le (Nat.le_succ _)

lemma back_end (hc : 0 < c) (hi : 0 < i) (hs : i = 1 ∨ i+1 = m) :
    Entry c i (back (U c m) (U c i)) := by
  rcases hs with rfl|rfl
  · simpa [back,Nat.mod_one] using Entry.one c (by decide : 0 < 1)
  exact back_adj hc hi

lemma select_zero (hc : 0 < c) (hm : 1 < U c m)
    (hi : 0 < i) (hl : i < m) (hs : i = 1 ∨ i+1 = m)
    (he : (x : ZMod (U c m)) = (U c i : ZMod (U c m)) ∨
          (x : ZMod (U c m)) = -(U c i : ZMod (U c m))) :
    Entry c i (choose (U c m) (x % U c m) 0) := by
  have hv := pos hc hi
  have hu := smaller hc hm hl
  rw [choose,ite_eq_left rfl]
  rcases he with he|he
  · rw [mod_pos he hu,ite_eq_right hv.ne']
    exact back_end hc hi hs
  rw [mod_neg he hv hu.le,ite_eq_right (by omega)]
  exact back_compl hc hm hi hl

lemma select_pos (hc : 0 < c) (hi : 0 < i) (hl : i < m)
    (hbig : 2 ≤ i → i+1 < m → U c i < x) :
    Entry c i (choose (U c m) x (U c i)) := by
  rw [choose,ite_eq_right (pos hc hi).ne']
  split
  · exact .self _ hi
  next h =>
    apply back_end hc hi
    by_contra! hn
    exact h (hbig (by omega) (by omega))

lemma select_neg (hc : 0 < c) (hm : 1 < U c m)
    (hi : 0 < i) (hl : i < m) (h : x + U c i ≤ U c m) :
    Entry c i (choose (U c m) x (U c m-U c i)) := by
  have := smaller hc hm hl
  rw [choose,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact back_compl hc hm hi hl

/-- On the first half of a period both signs agree. -/
lemma forward (hc : 0 < c) (hm : 1 < U c m) (hi : i < m)
    {a : ZMod (U c m)} (ha : a = 1 ∨ a = -1)
    (hx : (x : ZMod (U c m)) = a * U c (i+1))
    (hy : (y : ZMod (U c m)) = a * U c i) :
    Entry c (max 1 i) (project (U c m) x y) := by
  unfold project
  by_cases h₀ : i = 0
  · subst i
    rw [mod_zero (by simpa using hy : (y : ZMod (U c m)) = 0),max_eq_left (by decide)]
    have h₁ : 1 < m := by
      by_contra! h
      have := mono hc h
      simp at this
      omega
    apply select_zero hc hm (by decide) h₁ (.inl rfl)
    rcases ha with rfl|rfl
    · exact .inl (by simpa using hx)
    · exact .inr (by simpa using hx)
  have hp := Nat.pos_of_ne_zero h₀
  have hl := smaller hc hm hi
  rw [max_eq_right hp]
  rcases ha with rfl|rfl
  · rw [one_mul] at hx hy
    rw [mod_pos hy hl]
    apply select_pos hc hp hi
    intro h₁ h₂
    rw [mod_pos hx (smaller hc hm h₂)]
    exact lt_next hc h₁
  rw [neg_one_mul] at hx hy
  rw [mod_neg hy (pos hc hp) hl.le,mod_neg hx (pos hc (Nat.succ_pos _)) (mono hc hi)]
  apply select_neg hc hm hp hi
  have : U c i ≤ U c (i+1) := mono hc (Nat.le_succ i)
  omega

/-- On the other half the two signs differ. -/
lemma backward (hc : 0 < c) (hm : 1 < U c m) (hi : 0 < i) (hl : i ≤ m)
    {a : ZMod (U c m)} (ha : a = 1 ∨ a = -1)
    (hx : (x : ZMod (U c m)) = -a * U c (i-1))
    (hy : (y : ZMod (U c m)) = a * U c i) :
    Entry c (max 1 i) (project (U c m) x y) := by
  unfold project
  rw [max_eq_right hi]
  obtain _|i := i
  · omega
  rw [Nat.add_sub_cancel] at hx
  rcases hl.eq_or_lt with rfl|hl
  · rw [mod_zero (by simpa using hy : (y : ZMod (U c (i+1))) = 0)]
    have h₁ : 0 < i := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hm
    apply Entry.le (i:=i) _ (Nat.le_succ _)
    apply select_zero hc hm h₁ (Nat.lt_succ_self _) (.inr rfl)
    rcases ha with rfl|rfl
    · exact .inr (by simpa using hx)
    · exact .inl (by simpa using hx)
  have hv := smaller hc hm hl
  have hs := (sum_le hc i).trans (mono hc hl)
  rcases ha with rfl|rfl
  · rw [one_mul] at hy
    rw [neg_one_mul] at hx
    rw [mod_pos hy hv]
    apply select_pos hc hi hl
    intro h₁ h₂
    rw [mod_neg hx (pos hc (by omega)) (mono hc (by omega))]
    have := (sum_le hc i).trans_lt (strict hc (by omega) h₂)
    omega
  rw [neg_one_mul] at hy
  rw [neg_neg,one_mul] at hx
  rw [mod_neg hy (pos hc hi) hv.le,mod_pos hx (smaller hc hm (by omega))]
  exact select_neg hc hm hi hl (by omega)

end ShortGCD.Lucas
