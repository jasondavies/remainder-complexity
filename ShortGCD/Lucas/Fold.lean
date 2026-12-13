module

public import ShortGCD.Lucas.Projection

@[expose] public section

/-! # Folding a gap in one round

Project two pairs whose indices differ by d onto a single modulus.
At modulus index m one projection has radius at most the
larger of d/2 and m-d/2. This also covers d larger than m.
-/

namespace ShortGCD.Lucas

variable {c g i j k m n r s t x y z : ℕ}

/-- Distance of j to the nearest multiple of 2m. -/
def radius (m j : ℕ) : ℕ :=
  let i := j % (2*m)
  min i (2*m-i)

theorem project_spec (hc : 0 < c) (hm : 0 < m) (j : ℕ) :
    Entry c (max 1 (radius m j)) (project (U c m) (U c (j+1)) (U c j)) := by
  rcases lt_or_ge 1 (U c m) with h|h
  case inr =>
    have he : U c m = 1 := by have := pos hc hm; omega
    simpa [he,project,choose,Nat.mod_one] using
      Entry.one c (show 0 < max 1 (radius m j) by omega)
  let i := j % (2*m)
  let q := j / (2*m)
  have hj : j = 2*m*q+i := (Nat.div_add_mod _ _).symm
  have hi : i < 2*m := Nat.mod_lt _ (by omega)
  have hv : radius m j = min i (2*m-i) := rfl
  rw [hv,hj,add_assoc]
  rcases lt_or_ge i m with hl|hl
  · rw [min_eq_left (by omega : i ≤ 2*m-i)]
    exact forward hc h hl (sign _ (m*q)) (periodic _ _ _ hm) (periodic _ _ _ hm)
  let r := 2*m-i
  have hp : 0 < r := by unfold r; omega
  have hr : r ≤ m := by unfold r; omega
  rw [min_eq_right (by omega : 2*m-i ≤ i)]
  apply backward hc h hp hr (sign _ (m*q+(m-r+1)))
  · rw [periodic _ _ _ hm,show i+1 = 2*m-(r-1) by unfold r; omega,
      reverse c (show r-1 ≤ m by omega),show m-(r-1)+1 = m-r+1+1 by omega,
      pow_succ _ (m-r+1),pow_add]
    ring
  · rw [periodic _ _ _ hm,show i = 2*m-r by unfold r; omega,reverse c hr,pow_add _ (m*q),mul_assoc]

lemma radius_le (m i : ℕ) : radius m i ≤ m := by
  dsimp [radius]
  omega

lemma spread (hm : 0 < m) (i k : ℕ) :
    2 * min (radius m i) (radius m (i+k)) ≤ max k (2*m-k) := by
  by_cases hd : 2*m ≤ k
  · have := radius_le m i; omega
  have hi := Nat.mod_lt i (show 0 < 2*m by omega)
  unfold radius
  have he : (i+k)%(2*m) = (i%(2*m)+k)%(2*m) := (Nat.mod_add_mod ..).symm
  dsimp
  rw [he]
  by_cases hp : i%(2*m)+k < 2*m
  · rw [Nat.mod_eq_of_lt hp]
    omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt hp),Nat.mod_eq_of_lt (by omega :
    i%(2*m)+k-2*m < 2*m)]
  omega

lemma Entry.min (hc : 0 < c) (h : Entry c i x) (g : Entry c j y) :
    Entry c (min i j) (min x y) := by
  obtain ⟨s,hs,hs',rfl⟩ := h
  obtain ⟨t,ht,ht',rfl⟩ := g
  exact ⟨min s t,by omega,by omega,((mono hc).map_min ..).symm⟩

/-- A fixed reduction on the current modulus z, using two pairs. -/
def shrink (a b x y z : ℕ) := min (project z a b) (project z x y)

def pairStep (c i j : ℕ) :=
  shrink (U c (i+1)) (U c i) (U c (j+1)) (U c j)

theorem shrink_spec (hc : 0 < c) (i k : ℕ) (h : Entry c s x) :
    Entry c (max 1 (max k (2*s-k)/2)) (pairStep c (i+k) i x) := by
  obtain ⟨m,hm,hs,rfl⟩ := h
  obtain ⟨t,ht,hl,he⟩ := Entry.min hc (project_spec hc hm (i+k)) (project_spec hc hm i)
  have := spread hm i k
  exact ⟨t,ht,by omega,he⟩

end ShortGCD.Lucas
