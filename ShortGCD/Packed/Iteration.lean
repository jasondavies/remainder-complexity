module

public import ShortGCD.Packed.Pass

@[expose] public section

/-! # Iterating the block and paying for each cleanup -/

noncomputable section

namespace ShortGCD.Packed

open Finset FixedRegister FixedRegister.Pulses FixedRegister.Pulses.Item

variable {M : Device} {A : Archive} {L : Menu} {p : Schedule}
    {x y i w l m : ℕ}

def blockCost (p : Schedule) (L : Menu) := passCost p L 0+1+4*(4*p.H)

private lemma cost_rewrite (p : Schedule) (L : Menu) (m : ℕ) :
    passCost p L (blockCost p L*m)+1+4*(4*p.H) = blockCost p L*(m+1) := by
  have he (a b c d e : ℕ) :
      a+(b+(c+d))+1+e = d+(a+(b+(c+0))+1+e) := by omega
  rw [Nat.mul_succ]
  exact he _ _ _ _ _

lemma initial_first (M : Device) (A : Archive) (L : Menu) (i x y : ℕ) :
    (x:ℝ) ∈ initial M A L i x y :=
  mem_union_left _ (mem_insert_of_mem (mem_insert_self ..))

namespace Setup

variable (P : Setup M A L p)
include P

theorem repeat_blocks (hx : 0 < x) (hy' : y < x) (hu : x ≤ 2^p.N)
    (hz : M.Z = p.k*(x:ℝ)) (h : x ≤ M.B^m*x.gcd y) :
    Route (initial M A L p.total x y) (blockCost p L*m) {↑(x.gcd y)} := by
  induction m generalizing M x y with
  | zero =>
    rw [pow_zero,one_mul] at h
    have he := le_antisymm (Nat.gcd_le_left y hx) h
    rw [he,mul_zero]
    exact .drop (singleton_subset_iff.mpr (initial_first ..))
  | succ m ih =>
    rcases Nat.eq_zero_or_pos y with rfl|hy
    · rw [Nat.gcd_zero_right]
      exact (Route.drop (singleton_subset_iff.mpr (initial_first ..))).cost (Nat.zero_le _)
    have hc : shorter M A L p x (x.gcd y) (blockCost p L*m) := by
      intro w b hw hb hl hd
      have hb₁ : M.B ≤ M.B^64 := by
        simpa using Nat.pow_le_pow_right P.read.pos (show 1 ≤ 64 by decide)
      have hb₂ := (Nat.mul_le_mul_right _ hb₁).trans hl.le
      have hw' := (Nat.le_mul_of_pos_left w P.read.pos).trans hb₂
      have hsmall : w ≤ M.B^m*w.gcd b := by
        have hh := hb₂.trans h
        rw [pow_succ',mul_assoc] at hh
        exact (Nat.le_of_mul_le_mul_left hh P.read.pos).trans
          (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hw) hd))
      have hk := P.kit.main.pos
      have Q := P.atScale (by positivity : 0 < (p.k:ℝ)*w)
      exact ih Q hw hb (hw'.trans hu) rfl hsmall
    obtain ⟨z,⟨hp,hd,hl⟩,h₁⟩ := P.pass hx hy hy' hu hz hc
    have O : Opening M A p.k (index p.total) (index p.n) x y :=
      ⟨P.kit,hz,by positivity,by positivity,by exact_mod_cast hy',P.space⟩
    have h₂ := (unload (L:=L) (n:=p.total) P.kit.cfg O.start_valid
      (show raw y ∈ pairValues x y by simp [pairValues])
      (by positivity)).start (initial_mem P.timed)
    have h₃ := h₂.retain (singleton_subset_iff.mpr (initial_first ..))
    rw [←cost_rewrite]
    refine (h₁.pair h₃).trans ?_
    exact recover_gcd (a:=x) (b:=y) (by simp) (by simp) (by simp) hp hd hl

end Setup

end ShortGCD.Packed
