module

public import ShortGCD.Lucas.Attainment

@[expose] public section

/-! # Filling the gaps between extremal shifts

After the first two divisions keep the first four sequence entries.
For a pivot of shift i they give either 2i and 2i-2 or 2i-1 and
2i-3. These cover the integers of the required parity.
-/

namespace ShortGCD.Lucas

open OptimalPaths (rounds generated)

variable {c g i j k m n r s t x y z : ℕ}

variable {d : ℕ} {S : Finset ℕ}

lemma setup (hc : 0 < c) (hn : 4 ≤ n) :
    ∃ k S, k ≤ 2 ∧ Derives {U c n,U c (n-1)} k S ∧ ∀ j ≤ 3, U c (n-j) ∈ S := by
  let T : Finset ℕ := insert (U c (n-2)) {U c n,U c (n-1)}
  have he := mod_step hc (show 2 ≤ n-2 by omega)
  rw [Nat.sub_add_cancel (by omega),show n-2+1 = n-1 by omega] at he
  have ht : Derives {U c n,U c (n-1)} 1 T := by
    unfold T
    rw [← he]
    exact .step (.refl _) (by simp) (by simp) (pos hc (by omega))
  have hu : Generates T 1 (U c (n-3)) := by
    rw [show n-3 = n-2-1 by omega]
    apply reflect_step hc (by decide : Odd 1) (by omega) _ (Generates.available (by simp [T]))
    rw [show n-2+1 = n-1 by omega]
    simp [T]
  obtain ⟨k,S,hk,hs,hv⟩ := hu
  refine ⟨1+k,S,by omega,ht.trans hs,?_⟩
  intro j hj
  interval_cases j
  · exact hs.subset (by simp [T])
  · exact hs.subset (by simp [T])
  · exact hs.subset (by simp [T])
  · exact hv

lemma parent (ht : 4 ≤ t) (hl : t ≤ farther i) (hi : 0 < i)
    (he : Even t ↔ Even (farther i)) :
    ∃ j, 3 ≤ j ∧ j ≤ i ∧ j < t ∧ t ≤ 2*j ∧ 2*j-t ≤ 3 ∧
      Odd (t-j) ∧ (Even j ↔ Even i) := by
  rw [farther_flip hi] at he
  simp only [Nat.even_iff] at he
  have hu := hl.trans (farther_range hi).2
  let j := (t+1)/2
  by_cases h : j%2 = i%2
  · refine ⟨j,?_⟩
    rw [Nat.odd_iff,Nat.even_iff,Nat.even_iff]
    unfold j at *
    omega
  · refine ⟨j+1,?_⟩
    rw [Nat.odd_iff,Nat.even_iff,Nat.even_iff]
    unfold j at *
    omega

lemma cover (hc : 0 < c) (hS : ∀ j ≤ 3, U c (n-j) ∈ S)
    (ht : 3 ≤ t) (hn : t < n) (hl : t ≤ shift (d+2))
    (he : Even t ↔ Even (shift (d+2))) : Generates S d (U c (n-t)) := by
  induction d generalizing t with
  | zero =>
    have h : t = 3 := by change t ≤ 3 at hl; omega
    exact Generates.available (hS _ h.le)
  | succ d ih =>
    by_cases h : t = 3
    · exact Generates.available (hS _ h.le)
    rw [show d+1+2 = d+2+1 by omega,shift] at hl he
    obtain ⟨i,hi,hh,hi',hu,hj,ho,hk⟩ := parent (by omega) hl (shift_pos _) he
    have hp := ih hi (by omega) hh hk
    rw [show n-t = n-i-(t-i) by omega]
    apply reflect_step hc ho (by omega) _ hp
    rw [show n-i+(t-i) = n-(2*i-t) by omega]
    exact hS _ hj

/-- In d calls every target up to the extremal shift and with
its parity can be reached, starting from shift 3. -/
theorem reach_parity (hc : 0 < c) (ht : 3 ≤ t) (hn : t < n)
    (hl : t ≤ shift d) (he : Even t ↔ Even (shift d)) :
    Generates {U c n,U c (n-1)} d (U c (n-t)) := by
  have hd : 2 ≤ d := shift_mono.le_iff_le.mp (show shift 2 ≤ shift d from ht.trans hl)
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [add_comm 2] at *
  obtain ⟨k,S,hk,hs,hv⟩ := setup hc (show 4 ≤ n by omega)
  exact (hs.then_generate (cover hc hv ht hn hl he)).mono_cost (by omega)


/-- At least one of the last two positive indices is available. -/
lemma reach_end (hc : 0 < c) (hn : 0 < n) (hl : n ≤ shift d+2) :
    Generates {U c n,U c (n-1)} d 1 ∨ Generates {U c n,U c (n-1)} d c := by
  by_cases h : n ≤ 3
  · interval_cases n
    · exact .inl (.available (by simp))
    · exact .inl (.available (by simp))
    · exact .inr (.available (by simp))
  by_cases h₄ : n = 4
  · have hd : 1 ≤ d := shift_mono.le_iff_le.mp (show shift 1 ≤ shift d by
      change 2 ≤ shift d; omega)
    have ht := attain hc (show shift 1 < n by change 2 < n; omega)
    rw [show n-shift 1 = 2 by rw [h₄]; decide,two] at ht
    exact .inr (ht.mono_cost hd)
  by_cases he : Even (n-2) ↔ Even (shift d)
  · have ht := reach_parity hc (show 3 ≤ n-2 by omega) (by omega : n-2 < n) (by omega : n-2 ≤ shift d) he
    rw [show n-(n-2) = 2 by omega,two] at ht
    exact .inr ht
  simp only [Nat.even_iff] at he
  have h₁ : Even (n-1) ↔ Even (shift d) := by simp only [Nat.even_iff]; omega
  have ht := reach_parity hc (show 3 ≤ n-1 by omega) (by omega : n-1 < n) (by omega : n-1 ≤ shift d) h₁
  rw [show n-(n-1) = 1 by omega,one] at ht
  exact .inl ht

lemma odd_mod (hc : 1 < c) (ho : Odd n) : U c n % c = 1 := by
  obtain ⟨k,rfl⟩ := ho
  induction k with
  | zero => simpa using Nat.mod_eq_of_lt hc
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega,step,Nat.mul_add_mod,ih]

theorem near (hc : 0 < c) (hg : 0 < g) (hn : 0 < n) (hl : n ≤ shift d + unitIndex c) :
    G (g*U c n) (g*U c (n-1)) ≤ d + if c = 1 then 0 else 1 := by
  rw [G_scale _ _ hg]
  apply G_le
  have he : Nat.gcd (U c n) (U c (n-1)) = 1 := by
    obtain _|n := n
    · omega
    exact gcd c n
  rw [he]
  have h₀ : unitIndex c ≤ 2 := by unfold unitIndex; split <;> decide
  rcases reach_end hc hn (by omega : n ≤ shift d+2) with h|h
  · exact h.mono_cost (Nat.le_add_right ..)
  split
  next h₁ => subst c; exact h
  next h₁ =>
    have h₂ : 1 < c := by omega
    obtain ⟨t,S,ht,hs,hv⟩ := h
    have hp : ∃ y ∈ S, y%c = 1 := by
      by_cases ho : Odd n
      · exact ⟨U c n,hs.subset (by simp),odd_mod h₂ ho⟩
      have ho' : Odd (n-1) := by rw [Nat.odd_iff] at *; omega
      exact ⟨U c (n-1),hs.subset (by simp),odd_mod h₂ ho'⟩
    obtain ⟨y,hy,hq⟩ := hp
    exact ⟨t+1,_,by omega,hs.step hy hv hc,by rw [hq]; exact Finset.mem_insert_self ..⟩

/-- For Fibonacci inputs the entire cost function is explicit.
Unlimited parallelism gives the same threshold as the serial chain. -/
theorem fibonacci_exact (hg : 0 < g) (hn : 0 < n) (d : ℕ) :
    (G (g*Nat.fib n) (g*Nat.fib (n-1)) ≤ d ↔ n ≤ (2^(d+1)+2)/3+2) ∧
    (g ∈ rounds d {g*Nat.fib n,g*Nat.fib (n-1)} ↔ n ≤ (2^(d+1)+2)/3+2) := by
  rw [← fibonacci,← fibonacci,← shift_formula]
  have h₁ : G (g*U 1 n) (g*U 1 (n-1)) ≤ d → g ∈ rounds d {g*U 1 n,g*U 1 (n-1)} := by
    intro he
    have h := (generates_G (g*U 1 n) (g*U 1 (n-1))).mono_cost he
    rw [common 1 g hn] at h
    exact generated h (by simp)
  have h₂ : g ∈ rounds d {g*U 1 n,g*U 1 (n-1)} → n ≤ shift d+2 :=
    index_bound (by decide : 0 < 1) hg
  have h₃ : n ≤ shift d+2 → G (g*U 1 n) (g*U 1 (n-1)) ≤ d :=
    fun h => near (d:=d) (by decide : 0 < 1) hg hn h
  exact ⟨⟨h₂ ∘ h₁,h₃⟩,⟨h₂,h₁ ∘ h₃⟩⟩

end ShortGCD.Lucas
