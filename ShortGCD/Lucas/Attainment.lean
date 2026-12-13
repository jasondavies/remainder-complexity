module

public import ShortGCD.Lucas.Frontier
public import ShortGCD.Lucas.Reflection
public import ShortGCD.Normalization

@[expose] public section

/-! # The alternating chain attains the parallel minimum

No branching is needed to obtain the smallest positive value at
depth d on the stated range. The two original dividends alternate
and the most recent value is the next modulus. If the value already
equals one, it may simply be retained.
-/

namespace ShortGCD.Lucas

open OptimalPaths (rounds rounds_succ generated)

variable {c g i j k m n r s t x y z : ℕ}

variable {d a b : ℕ}

lemma reflect_step {S : Finset ℕ} (hc : 0 < c) (hk : Odd k) (hm : k < m)
    (ha : U c (m+k) ∈ S) (h : Generates S d (U c m)) :
    Generates S (d+1) (U c (m-k)) := by
  rcases (mono hc (Nat.sub_le m k)).eq_or_lt with he|hl
  · rw [he]
    exact h.mono_cost (Nat.le_succ d)
  have ht := reflect c hm.le
  rw [pow_succ,hk.neg_one_pow,neg_mul_neg,one_mul,one_mul] at ht
  rw [← mod_pos ht hl]
  obtain ⟨t,T,ht,hd,hv⟩ := h
  refine ⟨t+1,_,Nat.succ_le_succ ht,hd.step (hd.subset ha) hv ?_,Finset.mem_insert_self ..⟩
  exact pos hc (by omega)

theorem attain (hc : 0 < c) (hn : shift d < n) :
    Generates {U c n,U c (n-1)} d (U c (n-shift d)) := by
  induction d with
  | zero => exact .available (by rw [shift]; simp)
  | succ d ih =>
    let i := shift d
    have hi : 0 < i := shift_pos _
    have hs : i < n := (shift_lt d).trans hn
    have hh := ih hs
    rw [shift] at hn ⊢
    change farther i < n at hn
    change Generates _ _ (U c (n-farther i))
    by_cases he : Even i
    · rw [farther,ite_eq_left he] at hn ⊢
      have ho : Odd (i-1) := by rw [Nat.odd_iff]; rw [Nat.even_iff] at he; omega
      rw [show n-(2*i-1) = n-i-(i-1) by omega]
      apply reflect_step hc ho (by omega) _ hh
      rw [show n-i+(i-1) = n-1 by omega]
      simp
    · rw [farther,ite_eq_right he] at hn ⊢
      rw [show n-2*i = n-i-i by omega]
      apply reflect_step hc (Nat.not_even_iff_odd.mp he) (by omega) _ hh
      rw [Nat.sub_add_cancel hs.le]
      simp

lemma unscale (h : x ∈ rounds d {g*a,g*b}) :
    ∃ z, z ∈ rounds d {a,b} ∧ x = g*z := by
  induction d generalizing x with
  | zero =>
    simp only [rounds,Set.mem_insert_iff,Set.mem_singleton_iff] at h ⊢
    rcases h with rfl|rfl
    · exact ⟨a,.inl rfl,rfl⟩
    · exact ⟨b,.inr rfl,rfl⟩
  | succ d ih =>
    rw [rounds_succ] at h ⊢
    rcases h with hx|⟨u,hu,v,hv,hp,rfl⟩
    · obtain ⟨z,hz,rfl⟩ := ih hx
      exact ⟨z,.inl hz,rfl⟩
    obtain ⟨y,hy,rfl⟩ := ih hu
    obtain ⟨z,hz,rfl⟩ := ih hv
    exact ⟨y%z,.inr ⟨y,hy,z,hz,Nat.pos_of_mul_pos_left hp,rfl⟩,Nat.mul_mod_mul_left ..⟩

/-- Exact minimum simultaneously for parallel rounds and for
sequential derivations with at most d calls. -/
theorem frontier (hc : 0 < c) (hg : 0 < g) (hn : shift d < n) :
    Generates {g*U c n,g*U c (n-1)} d (g*U c (n-shift d)) ∧
    IsLeast {x | x ∈ rounds d {g*U c n,g*U c (n-1)} ∧ 0 < x} (g*U c (n-shift d)) := by
  have ht : Generates {g*U c n,g*U c (n-1)} d (g*U c (n-shift d)) := by
    simpa using (attain hc hn).scale hg
  refine ⟨ht,⟨generated ht (by simp),Nat.mul_pos hg (pos hc (by omega))⟩,?_⟩
  rintro x ⟨hx,hp⟩
  obtain ⟨z,hz,rfl⟩ := unscale hx
  exact Nat.mul_le_mul_left _ (frontier_lower hc hn hz (Nat.pos_of_mul_pos_left hp))

/-- The final index that still represents one. -/
def unitIndex (c : ℕ) := if c = 1 then 2 else 1

lemma unit_pos (c : ℕ) : 0 < unitIndex c := by unfold unitIndex; split <;> decide

lemma unit_value (c : ℕ) : U c (unitIndex c) = 1 := by
  unfold unitIndex
  split
  · next h => rw [two,h]
  · rw [one]

lemma unit_bound (hc : 0 < c) (h : U c i ≤ 1) : i ≤ unitIndex c := by
  have h₂ : i ≤ 2 := by
    by_contra! he
    have hh := strict hc he (show 2 < i from he)
    rw [two] at hh
    omega
  unfold unitIndex
  split
  · exact h₂
  · by_contra! he
    rw [show i = 2 by omega,two] at h
    omega

theorem index_bound (hc : 0 < c) (hg : 0 < g)
    (h : g ∈ rounds d {g*U c n,g*U c (n-1)}) : n ≤ shift d + unitIndex c := by
  by_cases hn : shift d < n
  · have hx := (frontier hc hg hn).2.2 (show g ∈ {x | x ∈ rounds d
        {g*U c n,g*U c (n-1)} ∧ 0 < x} from ⟨h,hg⟩)
    have := unit_bound hc (Nat.le_of_mul_le_mul_left (hx.trans_eq (Nat.mul_one g).symm) hg)
    omega
  omega


lemma common (c g : ℕ) (hn : 0 < n) :
    Nat.gcd (g*U c n) (g*U c (n-1)) = g := by
  obtain _|n := n
  · omega
  rw [Nat.gcd_mul_left,Nat.add_sub_cancel,gcd,mul_one]

theorem cost_bound (hc : 0 < c) (hg : 0 < g) (hn : 0 < n) :
    n ≤ shift (G (g*U c n) (g*U c (n-1))) + unitIndex c := by
  have h := generates_G (g*U c n) (g*U c (n-1))
  rw [common c g hn] at h
  exact index_bound hc hg (generated h (by simp))

/-- For every d, c and g, the last index allowed by the lower bound
attains it. Both the minimum parallel depth and the minimum number
of sequential calls for value generation are exactly d. -/
theorem sharp (hc : 0 < c) (hg : 0 < g) (d : ℕ) :
    let n := shift d + unitIndex c
    G (g*U c n) (g*U c (n-1)) = d ∧
      ∀ k, g ∈ rounds k {g*U c n,g*U c (n-1)} ↔ d ≤ k := by
  let n := shift d + unitIndex c
  have hn : shift d < n := Nat.lt_add_of_pos_right (unit_pos _)
  have ht := (frontier hc hg hn).1
  rw [show n-shift d = unitIndex c by unfold n; omega,unit_value,mul_one] at ht
  have hx := generated (S:={g*U c n,g*U c (n-1)}) ht (by simp)
  have hl (k : ℕ) (h : g ∈ rounds k {g*U c n,g*U c (n-1)}) : d ≤ k :=
    shift_mono.le_iff_le.mp (Nat.le_of_add_le_add_right (index_bound hc hg h))
  have hp : 0 < n := (shift_pos d).trans hn
  constructor
  · apply le_antisymm
    · apply G_le
      rw [common _ _ hp]
      exact ht
    · exact shift_mono.le_iff_le.mp (Nat.le_of_add_le_add_right (cost_bound hc hg hp))
  · exact fun k => ⟨hl k,fun h => OptimalPaths.rounds_mono h hx⟩

end ShortGCD.Lucas
