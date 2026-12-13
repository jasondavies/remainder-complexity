module

public import ShortGCD.WordGrid

@[expose] public section

/-! # Long division with a fixed number of signals

A digit selected by the table updates the remainder and an accumulator.
For the short-form construction we need the quotient times an unscaled
input, so no register has to hold the whole quotient. For decoding a
digit in the reading stage we can accumulate the quotient itself.
-/

noncomputable section

namespace ShortGCD.FixedRegister.Pulses

open Finset Item

variable {M : Device} {D d k : ℕ} {S : Finset Item}
variable {x y u v L : ℝ} {tag : ℝ → Item}

/-- The running sum can be carried in either representation. -/
def Accumulator (M : Device) (tag : ℝ → Item) (L : ℝ) : Prop :=
  (tag = raw ∧ 2*(M.B:ℝ)^16*L ≤ M.Z) ∨ (tag = word ∧ L ≤ (M.B:ℝ)^2)

namespace Accumulator

variable (H : Accumulator M tag L)
include H

theorem mul (hp : 0 < M.B) {a : ℕ} (ha : M.Reach S d (word a))
    (hx : M.Reach S d (tag x)) (h₁ : 0 ≤ x) (h₂ : x ≤ L) (h₃ : (a:ℝ)*x ≤ L) :
    M.Reach S (d+1) (tag (a*x)) := by
  rcases H with ⟨rfl,h⟩|⟨rfl,h⟩
  · have hB : (1:ℝ) ≤ M.B := by exact_mod_cast hp
    have hz := le_mul_of_one_le_left (h₁.trans h₂)
      (show (1:ℝ) ≤ 2*(M.B:ℝ)^16 by linarith [one_le_pow₀ (n:=16) hB])
    exact ha.mulR hx (by rw [abs_of_nonneg h₁]; exact
      (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans h)
      (by rw [abs_of_nonneg (by positivity)]; exact h₃.trans (hz.trans h))
  · exact ha.mulW hx (by rw [abs_of_nonneg (by positivity)]; exact h₃.trans h)

theorem add (hp : 0 < M.B) (hx : M.Reach S d (tag x)) (hy : M.Reach S d (tag y))
    (h₁ : 0 ≤ x+y) (h₂ : x+y ≤ L) :
    M.Reach S (d+1) (tag (x+y)) := by
  rcases H with ⟨rfl,h⟩|⟨rfl,h⟩
  · have hB : (1:ℝ) ≤ M.B := by exact_mod_cast hp
    have hz := le_mul_of_one_le_left (h₁.trans h₂)
      (show (1:ℝ) ≤ 2*(M.B:ℝ)^16 by linarith [one_le_pow₀ (n:=16) hB])
    exact hx.addR hy (by rw [abs_of_nonneg h₁]; exact h₂.trans (hz.trans h))
  · exact hx.addW hy (by rw [abs_of_nonneg h₁]; exact h₂.trans h)

end Accumulator

/-- One digit. The argument x is the divisor. -/
theorem digit_step (F : Fast M D) (hk : k = 1 ∨ k = M.B)
    (hx : M.Reach S d (word x)) (hy : M.Reach S d (word y))
    (hg : Grid.Quot D (x/k) (y/k)) :
    ∃ (q : ℕ) (r : ℝ), y = q*x + r ∧ 0 ≤ r ∧ r < x ∧
      M.Reach S (d+8) (word q) ∧ M.Reach S (d+10) (word r) := by
  have hp := F.B_pos
  have hk' : (0:ℝ) < k := by rcases hk with rfl|rfl <;> positivity
  have hkp : (k:ℝ) ≤ M.B := by exact_mod_cast (show k ≤ M.B by omega)
  have h1 : (k:ℝ) ≤ x := by simpa using (le_div_iff₀ hk').mp hg.1
  have h2 : 0 ≤ y := by simpa using (le_div_iff₀ hk').mp hg.2.2.1
  have h3 : y ≤ (M.B:ℝ)^2 := calc
    _ ≤ (D:ℝ)^2*k := (div_le_iff₀ hk').mp hg.2.2.2
    _ ≤ (M.B:ℝ)*M.B := mul_le_mul (F.powerR (by decide)) hkp hk'.le (by positivity)
    _ = _ := (sq _).symm
  have hxp := hk'.trans_le h1
  let q := ⌊y/x⌋₊
  have hq : (q:ℝ)*x ≤ y := (le_div_iff₀ hxp).mp (Nat.floor_le (by positivity))
  have hq' : y < ((q:ℝ)+1)*x := (div_lt_iff₀ hxp).mp (Nat.lt_floor_add_one _)
  have hd := F.quotient hk hx hy hg
  have he := hd.mulW (hx.depth (by omega)) (by rw [abs_of_nonneg (by positivity)]; exact hq.trans h3)
  refine ⟨q,y-q*x,by ring,sub_nonneg.mpr hq,by linarith,hd,?_⟩
  exact (hy.depth (by omega)).subW he
    (by rw [abs_of_nonneg (sub_nonneg.mpr hq)]; linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hxp.le])


private def outputs (tag : ℝ → Item) (x r v u : ℝ) : Finset Item :=
  {word x,word r,tag v,tag u}

theorem card_four (a b c d : Item) : #({a,b,c,d} : Finset Item) ≤ 4 := by
  have h1 := card_insert_le c ({d} : Finset Item)
  have h2 := card_insert_le b ({c,d} : Finset Item)
  have h3 := card_insert_le a ({b,c,d} : Finset Item)
  rw [card_singleton] at h1
  omega

theorem card_three (a b c : Item) : #({a,b,c} : Finset Item) ≤ 3 := by
  have h1 := card_insert_le b ({c} : Finset Item)
  have h2 := card_insert_le a ({b,c} : Finset Item)
  rw [card_singleton] at h1
  omega

private theorem emit {r : ℝ}
    (hx : word x ∈ S) (hv : tag v ∈ S)
    (hr : M.Reach S 12 (word r)) (hu : M.Reach S 12 (tag u)) :
    M.Flow 16384 S 12 (outputs tag x r v u) := by
  refine Device.bulk ((Nat.mul_le_mul_right _ (card_four ..)).trans (by decide)) ?_
  intro z hz
  simp only [outputs,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact .mem hx
  · exact hr
  · exact .mem hv
  · exact hu

private theorem next_num (F : Fast M D) (hk : k = 1 ∨ k = M.B)
    (hg : Grid.Quot D (x/k) (y/k)) (hr : 0 ≤ u) (hu : u < x) :
    Grid.Quot D (x/k) (D*u/k) ∧ |(D:ℝ)*u| ≤ (M.B:ℝ)^2 := by
  have hp := F.B_pos
  have hk' : (0:ℝ) < k := by rcases hk with rfl|rfl <;> positivity
  have hkp : (k:ℝ) ≤ M.B := by exact_mod_cast (show k ≤ M.B by omega)
  have h : (D:ℝ)*u/k ≤ (D:ℝ)^2 := by
    rw [mul_div_assoc,sq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (div_le_div_of_nonneg_right hu.le hk'.le).trans hg.2.1
  refine ⟨⟨hg.1,hg.2.1,by positivity,h⟩,?_⟩
  rw [abs_of_nonneg (by positivity),sq]
  exact ((div_le_iff₀ hk').mp h).trans
    (mul_le_mul (F.powerR (by decide)) hkp hk'.le (by positivity))


private theorem quotient_le {n : ℕ} (hx : 0 < x) (hv : 0 ≤ v)
    (h : (D:ℝ)^n*y*v ≤ x*L) (q : ℕ) (r : ℝ)
    (he : (D:ℝ)^n*y = q*x+r) (hr : 0 ≤ r) : (q:ℝ)*v ≤ L := by
  apply le_of_mul_le_mul_left _ hx
  rw [he] at h
  linarith [mul_nonneg hr hv]

private theorem long_aux (F : Fast M D) (hk : k = 1 ∨ k = M.B)
    (hg : Grid.Quot D (x/k) (y/k)) (hv : 0 ≤ v) (hvl : v ≤ L)
    (hacc : Accumulator M tag L) (n : ℕ) (h : (D:ℝ)^n*y*v ≤ x*L) :
    ∃ (q : ℕ) (r : ℝ), (D:ℝ)^n*y = q*x+r ∧ 0 ≤ r ∧ r < x ∧
      M.Flow 16384 {word x,word y,tag v} (12*(n+1)) (outputs tag x r v (q*v)) := by
  have hp := F.B_pos
  have hk' : (0:ℝ) < k := by rcases hk with rfl|rfl <;> positivity
  have hx : 0 < x := hk'.trans_le (by simpa using (le_div_iff₀ hk').mp hg.1)
  have hy : 0 ≤ y := by simpa using (le_div_iff₀ hk').mp hg.2.2.1
  induction n with
  | zero =>
    obtain ⟨q,r,he,hr,hrx,hq,hr'⟩ := digit_step F hk (d:=0)
      (S:={word x,word y,tag v}) (.mem (by simp)) (.mem (by simp)) hg
    have he' : (D:ℝ)^0*y = q*x+r := by simpa using he
    have hqv := quotient_le hx hv h q r he' hr
    have hv' := hacc.mul hp hq (.mem (by simp)) hv hvl hqv
    exact ⟨q,r,he',hr,hrx,emit (by simp) (by simp)
      (hr'.depth (by decide)) (hv'.depth (by decide))⟩
  | succ n ih =>
    have hD : (1:ℝ) ≤ D := by exact_mod_cast F.D_pos
    have hin : (D:ℝ)^n*y*v ≤ x*L := by
      apply le_trans _ h
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hD (by omega : n ≤ n+1)) hy) hv
    obtain ⟨q,r,he,hr,hrx,hf⟩ := ih hin
    let T := outputs tag x r v (q*v)
    have hxT : word x ∈ T := by simp [T,outputs]
    have hvT : tag v ∈ T := by simp [T,outputs]
    obtain ⟨hg',hsize⟩ := next_num F hk hg hr hrx
    have hd : M.Reach T 0 (word D) := F.load (by simp [constants])
    have hnum := hd.mulW (.mem (by simp [T,outputs])) hsize
    obtain ⟨a,s,ha,hs,hsx,ha',hs'⟩ := digit_step F hk (.mem hxT) hnum hg'
    have hnew : (D:ℝ)^(n+1)*y = ↑(D*q+a)*x+s := by
      rw [pow_succ',mul_assoc,he]
      push_cast
      linarith
    have hqv := quotient_le hx hv hin q r he hr
    have hbig := quotient_le hx hv h (D*q+a) s hnew hs
    rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc] at hbig
    have ha0 : 0 ≤ (a:ℝ)*v := by positivity
    have hq0 : 0 ≤ (q:ℝ)*v := by positivity
    have hq1 : 0 ≤ (D:ℝ)*(q*v) := by positivity
    have hp₁ := hacc.mul hp hd (.mem (by simp [T,outputs])) hq0 hqv (by linarith)
    have hp₂ := hacc.mul hp ha' (.mem hvT) hv hvl (by linarith)
    have hprod := hacc.add hp (hp₁.depth (by decide)) hp₂ (by positivity) hbig
    refine ⟨D*q+a,s,hnew,hs,hsx,?_⟩
    rw [Nat.mul_succ,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]
    exact hf.trans (emit hxT hvT (hs'.depth (by decide)) (hprod.depth (by decide)))


/-- D^n times the dividend, divided by x. The cost is proportional to the
number of base-D digits, including all corrections. -/
theorem long_division (F : Fast M D) (hk : k = 1 ∨ k = M.B)
    (hg : Grid.Quot D (x/k) (y/k)) (hv : 0 ≤ v) (hvl : v ≤ L)
    (hacc : Accumulator M tag L) (n : ℕ) (h : (D:ℝ)^n*y*v ≤ x*L) :
    ∃ (q : ℕ) (r : ℝ), (D:ℝ)^n*y = q*x+r ∧ 0 ≤ r ∧ r < x ∧
      M.Flow 16384 {word x,word y,tag v} (12*(n+1)) {word x,word r,tag v,tag (q*v)} :=
  long_aux F hk hg hv hvl hacc n h

/-- The reading stage needs one reciprocal digit. Its exact computation
uses only words of size at most B². -/
theorem reciprocal (F : Fast M D) {n a : ℕ} (hb : D^n = M.B)
    (ha : M.B ≤ a) (ha' : a ≤ 5*M.B) :
    M.Flow 16384 {word a} (12*(n+1)) {word ⌊(M.B:ℝ)^2/a⌋₊} := by
  have hp := F.B_pos
  have hB : (1:ℝ) ≤ M.B := by exact_mod_cast hp
  have hc : (M.B:ℝ) ≤ a := by exact_mod_cast ha
  have hc' : (a:ℝ) ≤ 5*M.B := by exact_mod_cast ha'
  have hD : (16:ℝ) ≤ D := by exact_mod_cast F.large
  have hg : Grid.Quot D ((a:ℝ)/M.B) ((M.B:ℝ)/M.B) := by
    have h := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α:=ℝ) M.B)
    rw [div_self (by positivity : (M.B:ℝ) ≠ 0)]
    exact ⟨(one_le_div (by positivity)).mpr hc,
      (div_le_iff₀ (by positivity)).mpr (by linarith),zero_le_one,by nlinarith⟩
  have hn : (D:ℝ)^n = M.B := by exact_mod_cast hb
  have hacc : Accumulator M word M.B := .inr ⟨rfl,by nlinarith⟩
  obtain ⟨q,r,he,hr,hr',hf⟩ := long_division F (k:=M.B) (.inr rfl) hg
    zero_le_one hB hacc n (by rw [hn,mul_one]; gcongr)
  rw [hn,← sq] at he
  have hpos : (0:ℝ) < a := by linarith
  have hq : ⌊(M.B:ℝ)^2/a⌋₊ = q :=
    (Nat.floor_eq_iff (by positivity)).mpr
      ⟨(le_div_iff₀ hpos).mpr (by linarith),(div_lt_iff₀ hpos).mpr (by linarith)⟩
  rw [hq]
  have hpre : M.Flow 16384 {word a} 0 {word a,word M.B,word 1} := by
    refine .drop ?_
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact .inl (by simp)
    · exact .inr ⟨M.B,F.consts (by simp [constants]),rfl⟩
    · exact .inr ⟨1,F.consts (by simp [constants]),by simp⟩
  have hpath := hpre.trans hf
  rw [zero_add,mul_one] at hpath
  exact hpath.finish (by simp)

end ShortGCD.FixedRegister.Pulses
