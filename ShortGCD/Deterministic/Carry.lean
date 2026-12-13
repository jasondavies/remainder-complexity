module

public import ShortGCD.Deterministic.Residue

@[expose] public section

/-! # Carries in the backward recurrence

A long interval with no carry gives both geometric growth and growth
by the product of the intervening digits. Combining these controls
the last carry before a safe site.
-/

noncomputable section

namespace ShortGCD.Deterministic.Initialization

open Finset GreedyProbe
open scoped Classical

variable {e : ℕ → ℕ} {g i j n k h t N : ℕ}

local notation "U" => front e h 2
local notation "r" => residue e h
local notation "d" => past e h
local notation "q" => fun i => digit e (h-1-i)

def Clear (e : ℕ → ℕ) (h i : ℕ) : Prop :=
  residue e h (i+2) = digit e (h-1-i) * residue e h (i+1) + residue e h i

def Quiet (e : ℕ → ℕ) (h t g : ℕ) : Prop :=
  ∀ j, t ≤ j → j ≤ g → Clear e h j

namespace Slice

variable (s : Slice e N k h)
include s

lemma past_pos (hi : i < width k) : 0 < (q) i :=
  digit_pos s.seg (by have := s.after; omega)

lemma backwards (hi : i < width k) :
    r (i+2) = ((q) i * r (i+1) + r i) % U := by
  have ha := s.before
  have hb := s.after
  have he := equation s.seg (i:=h-1-i) (by omega)
  have ht : back e h (i+2) = (q) i * back e h (i+1) + back e h i := by
    unfold back
    rw [show h+1-(i+2) = h-1-i by omega,
      show h+1-(i+1) = h-1-i+1 by omega,show h+1-i = h-1-i+2 by omega]
    exact he
  rw [residue,ht,residue,residue,Nat.add_mod_mod]
  symm
  rw [← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]

lemma carry (hi : i < width k) (hc : ¬Clear e h i) :
    U ≤ (q) i * r (i+1) + r i := by
  by_contra! hf
  exact hc ((s.backwards hi).trans (Nat.mod_eq_of_lt hf))

lemma quiet_step (hg : g < width k) (H : Quiet e h t g) (ht : t ≤ j) (hj : j ≤ g) :
    r j + r (j+1) ≤ r (j+2) := by
  have he : r (j+2) = (q) j * r (j+1) + r j := H j ht hj
  have := Nat.le_mul_of_pos_left (r (j+1)) (s.past_pos (lt_of_le_of_lt hj hg))
  omega

lemma quiet_grows (hg : g < width k) (H : Quiet e h t g) (hn : t+2*n ≤ g) :
    2^n * r t ≤ r (t+2*n+2) := by
  induction n with
  | zero =>
    have := s.quiet_step hg H (j:=t) le_rfl (by omega)
    simpa using (Nat.le_add_right _ _).trans this
  | succ n ih =>
    have ht := ih (by omega)
    rw [Nat.mul_succ,← add_assoc,pow_succ',mul_assoc]
    have h₁ := s.quiet_step hg H (j:=t+2*n+1) (by omega) (by omega)
    have h₂ := s.quiet_step hg H (j:=t+2*n+2) (by omega) (by omega)
    rw [show t+2*n+1+1 = t+2*n+2 by omega,
      show t+2*n+1+2 = t+2*n+2+1 by omega] at h₁
    omega

lemma quiet_short (hg : g < width k) (H : Quiet e h t g) (hn : U ≤ 2^n * r t) :
    g < t+2*n := by
  by_contra! hf
  exact (s.res_lt _).not_ge (hn.trans (s.quiet_grows hg H hf))

lemma quiet_product (hg : g < width k) (H : Quiet e h t g) (ht : t ≤ g) :
    2^mass d (g+1) * r t ≤ 2^(mass d (t+1)+(g-t)) * r (g+2) := by
  induction g, ht using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,add_zero]
    exact Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans
      (s.quiet_step hg H le_rfl le_rfl))
  | succ g h ih =>
    have ha := ih (by omega) (fun j h₁ h₂ => H j h₁ (by omega))
    have hb : 2^d (g+1) * r (g+2) ≤ 2 * r (g+1+2) := by
      have h₁ := Nat.mul_le_mul_right (r (g+2)) (bits_power _ _ (s.past_pos hg))
      have h₂ : r (g+1+2) = (q) (g+1)*r (g+2) + r (g+1) := H _ (by omega) le_rfl
      rw [mul_assoc] at h₁
      exact h₁.trans (Nat.mul_le_mul_left _ ((Nat.le_add_right ..).trans h₂.ge))
    rw [mass_succ _ (g+1),pow_add,mul_assoc,mul_left_comm,
      show mass d (t+1)+(g+1-t) = mass d (t+1)+(g-t)+1 by omega,pow_succ,mul_assoc]
    refine (Nat.mul_le_mul_left _ ha).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hb

lemma quiet_mass (hg : g < width k) (H : Quiet e h t g) (ht : t ≤ g)
    (hn : U ≤ 2^n * r t) :
    mass d (g+1) < mass d (t+1)+(g-t)+n := by
  have hl := s.quiet_product hg H ht
  have hu := (s.res_lt (g+2)).trans_le hn
  have hm := hl.trans_lt (Nat.mul_lt_mul_of_pos_left hu (by positivity))
  rw [← Nat.mul_assoc,← pow_add] at hm
  exact lt_exponent (Nat.lt_of_mul_lt_mul_right hm)


lemma last_carry (hg : Within k (g+1)) (hl : stride k ≤ g) :
    ∃ j ≤ g, ¬Clear e h j ∧ Quiet e h (j+1) g ∧ g ≤ stride k * (j+1) := by
  have hg' : g < width k := hg.le s.large
  have he : ∃ j ∈ range (g+1), ¬Clear e h j := by
    by_contra! hf
    have hm : Quiet e h 0 g := fun j _ hj => hf j (mem_range.mpr (Nat.lt_succ_of_le hj))
    have ht := s.quiet_short hg' hm (s.res_lower (hg.mono (Nat.zero_le _)))
    unfold precision at ht
    unfold stride at hl
    simp only [Nat.zero_add,Nat.mul_one] at ht
    omega
  let S := (range (g+1)).filter fun j => ¬Clear e h j
  have hs : S.Nonempty := by
    obtain ⟨i,hi,hi'⟩ := he
    exact ⟨i,mem_filter.mpr ⟨hi,hi'⟩⟩
  obtain ⟨j,hmem,hm⟩ := Finset.exists_max_image S id hs
  obtain ⟨hj',hc⟩ := mem_filter.mp hmem
  have hj : j ≤ g := Nat.le_of_lt_succ (mem_range.mp hj')
  have ht : Quiet e h (j+1) g := by
    intro i hi hi'
    by_contra hf
    exact (Nat.not_le_of_lt hi) (hm i (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi'),hf⟩))
  refine ⟨j,hj,hc,ht,?_⟩
  have hh := s.quiet_short hg' ht (s.res_lower (hg.mono (Nat.succ_le_succ hj)))
  have ha := Nat.le_mul_of_pos_left (j+1) (show 0 < k^2 from pow_pos s.pos _)
  have hb := Nat.le_mul_of_pos_right (k^2) (show 0 < j+1 by omega)
  rw [precision,mul_assoc 100,Nat.mul_succ (k^2) (j+1)] at hh
  rw [stride,mul_assoc]
  omega

lemma large_residue (hg : Within k (g+1)) (hl : stride k ≤ g)
    (hs : Safe d k (width k) g) :
    ∃ i, i ≤ g+1 ∧ g ≤ stride k * (i+1) ∧ U ≤ 2^(4*k) * r i := by
  have hg' : g < width k := hg.le s.large
  have hk := s.large
  obtain ⟨j,hj,hc,ht,hq⟩ := s.last_carry hg hl
  by_cases hr : U ≤ 2 * r j
  · refine ⟨j,by omega,hq,hr.trans (Nat.mul_le_mul_right _ ?_)⟩
    exact exp_le (a:=1) (by omega)
  have ha := s.carry (lt_of_le_of_lt hj hg') hc
  have hb : U ≤ 2^(d j+1) * r (j+1) := by
    have hv : (q) j ≤ 2^d j := (digit_lt ..).le
    rw [pow_succ',mul_assoc]
    have := Nat.mul_le_mul_right (r (j+1)) hv
    omega
  have hm : d j ≤ 2*k := by
    rcases hj.eq_or_lt with rfl|hj
    · exact hs.self hg'
    have h₁ := s.quiet_short hg' ht hb
    have h₂ := s.quiet_mass hg' ht hj hb
    have h₃ := hs j (by omega) j (g+1) hj.le (by omega) le_rfl (by omega) hg'
    have h₄ := hs (j+1) (by omega) j (g+1) hj.le (by omega) (by omega) (by omega) hg'
    rw [mass_succ _ (j+1),mass_succ _ j] at h₂
    omega
  exact ⟨j+1,by omega,hq.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)),
    hb.trans (Nat.mul_le_mul_right _ (exp_le (by omega)))⟩

end Slice

end ShortGCD.Deterministic.Initialization
