module

public import ShortGCD.TwoSlots.Congruence
public import ShortGCD.Packed.Pairs

@[expose] public section

/-! # Linear cost without reloads, four calls after one reload

Both inputs have exactly the prescribed bit length. A finite arithmetic
progression supplies many pairs, with the same cost profile for all register
capacities and the same distinction between the two reload conventions.
-/

namespace ShortGCD.TwoSlots

open Finset

open Solo Packed.Graph
open scoped Classical

variable {M n j l c r : ℕ}

lemma room (n : ℕ) : 4*(O n*E n) ≤ 2^(6*(n+1)) := by
  have hl := E_le_pow n
  have heu : E (n+1) ≤ 2^(3*(n+1)) := by rw [pow_mul]; exact hl
  have hh : E n < O n := (hard_properties n).2.1
  calc
    _ = (2*O n)*(2*E n) := by ring
    _ ≤ E (n+1)*E (n+1) :=
      Nat.mul_le_mul (by rw [E_succ]; omega) (by rw [E_succ]; omega)
    _ ≤ 2^(3*(n+1))*2^(3*(n+1)) := Nat.mul_le_mul heu heu
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- Find a whole progression in the dyadic interval, with room to add
the input difference `c` to every member. -/
lemma place (hp : 0 < r) (hc : r < c) (hcop : c.Coprime r)
    (hs : 2^l * (4*(c*r)) ≤ 2^M) :
    ∃ B, ∀ i < 2^l, ∀ b : ℕ, b = B+i*(c*r) →
      c < b ∧ 2^M ≤ b ∧ b+c < 2^(M+1) ∧ b ≡ r [MOD c] ∧ b ≡ 2 [MOD r] := by
  let P := c*r
  have hP : 0 < P := Nat.mul_pos (hp.trans hc) hp
  have hPc : c ≤ P := Nat.le_mul_of_pos_right _ hp
  let z := Nat.chineseRemainder hcop r 2
  have hz : z.val < P := Nat.chineseRemainder_lt_mul hcop _ _ (hp.trans hc).ne' hp.ne'
  let T := 2^M
  let B := z.val + (T/P+1)*P
  have hlow : T < B := by
    unfold B
    rw [Nat.add_mul,one_mul]
    have he := Nat.mod_add_div T P
    rw [mul_comm P] at he
    have hr := Nat.mod_lt T hP
    omega
  have hhigh : B < T+2*P := by
    unfold B
    rw [Nat.add_mul,one_mul]
    have he := Nat.div_mul_le_self T P
    omega
  have h₁ : 0 < 2^l := by positivity
  have h₀ : (2^l+2)*P ≤ T := by
    have h : 2^l+2 ≤ 2^l*4 := by omega
    apply (Nat.mul_le_mul_right P h).trans
    rw [mul_assoc]
    exact hs
  refine ⟨B,fun i hi b hb => ?_⟩
  have hmod : b ≡ z.val [MOD P] := by
    change b = B+i*P at hb
    rw [hb]
    simp [Nat.ModEq,B]
  have ht : (i+1)*P ≤ 2^l*P := Nat.mul_le_mul_right _ hi
  have he : b = B+i*P := hb
  rw [add_mul] at ht h₀
  rw [one_mul] at ht
  change c < b ∧ T ≤ b ∧ b+c < 2^(M+1) ∧ _
  rw [pow_succ]
  change c < b ∧ T ≤ b ∧ b+c < T*2 ∧ _
  exact ⟨by omega,by omega,by omega,(hmod.of_dvd (dvd_mul_right c r)).trans z.property.1,
    (hmod.of_dvd (dvd_mul_left r c)).trans z.property.2⟩

theorem progression (hn : n = 20*j+5) (hM : l+6*(n+1) ≤ M) :
    ∃ B : ℕ, ∀ i < 2^l, let b := B+i*(O n*E n)
      (b+O n,b) ∈ pairs (M+1) ∧ Profile (b+O n) b (2*n+3) := by
  have hs : 2^l * (4*(O n*E n)) ≤ 2^M := by
    apply (Nat.mul_le_mul_left _ (room n)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hM
  obtain ⟨hr,hc,_,_,hcop⟩ := hard_properties n
  obtain ⟨B,hB⟩ := place (by omega : 0 < E n) hc hcop.symm hs
  obtain ⟨he,ho⟩ : 19 ∣ E n ∧ 19 ∣ 2+O n := hn.symm ▸ residue j
  refine ⟨B,fun i hi => ?_⟩
  obtain ⟨hb,hl,hu,h₁,h₂⟩ := hB i hi _ rfl
  have sh := shortcut (by omega) he ho hb h₁ h₂
  exact ⟨mem_pairs.mpr ⟨hl,sh.levels.2.1,hu,sh.cop⟩,profile sh⟩

/-- Exponentially many pairs of every large exact width. The exceptional
cost `L` of two registers without reloads is at least `(M-161)/6`.
A single reload, or a single extra register, attains the unrestricted
minimum of four. -/
theorem many (hM : 72 ≤ M) :
    ∃ L, M ≤ 6*L+161 ∧
      2^(M/2-36) ≤ #((pairs (M+1)).filter fun p => Profile p.1 p.2 L) := by
  let j := M/240
  let n := 20*j+5
  let l := M/2-36
  have hs : l+6*(n+1) ≤ M := by unfold n j l; omega
  obtain ⟨B,hB⟩ := progression (j:=j) rfl hs
  refine ⟨2*n+3,by unfold n j; omega,?_⟩
  let P := O n*E n
  let f (i : ℕ) := (B+i*P+O n,B+i*P)
  have hp : 0 < P := by
    have h := hard_properties n
    exact Nat.mul_pos (by omega) (by omega)
  rw [← card_range (2^(M/2-36))]
  apply card_le_card_of_injOn f
  · exact fun i hi => mem_filter.mpr (hB i (mem_range.mp hi))
  · intro i _ k _ he
    have h : B+i*P = B+k*P := congrArg Prod.snd he
    exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel h)

end ShortGCD.TwoSlots
